/* Regression checks for dependency bundling, including compilation outside Lake. */
const assert = require('node:assert/strict');
const fs = require('node:fs/promises');
const os = require('node:os');
const path = require('node:path');
const { spawnSync } = require('node:child_process');
const { buildModule, parseImports, resolveRepoPath } = require('../assets/lean-playground.js');

async function main() {
  assert.equal(resolveRepoPath('/demostraciones_matematicas/README', '#/demostraciones_matematicas/SumaImpares.lean'), 'demostraciones_matematicas/SumaImpares.lean');
  assert.equal(resolveRepoPath('/demostraciones_matematicas/README', 'SumaImpares.lean'), 'demostraciones_matematicas/SumaImpares.lean');
  assert.equal(resolveRepoPath('/docs/ruta_inicial', '../practica/E00_Fundamentos.lean'), 'practica/E00_Fundamentos.lean');
  const parsed = parseImports('/- import Fake\n /- nested -/ -/\nimport Lean -- core\nnamespace Test\ndef text := "import Fake"\nend Test');
  assert.deepEqual(parsed.imports, ['Lean']);
  assert.ok(parsed.body.includes('def text := "import Fake"'));
  assert.deepEqual(parseImports('module\npublic import Mathlib.Tactic.Ring').imports, ['Mathlib.Tactic.Ring']);

  const graph = {
    'Main.lean': 'import LeanTT.A LeanTT.B\ndef main := ()',
    'LeanTT/A.lean': 'import LeanTT.Shared\ndef a := shared',
    'LeanTT/B.lean': 'import LeanTT.Shared\ndef b := shared',
    'LeanTT/Shared.lean': 'import Lean\ndef shared := 1',
  };
  const bundled = await buildModule('Main.lean', async p => graph[p]);
  assert.equal((bundled.match(/def shared/g) || []).length, 1);
  assert.ok(bundled.indexOf('def shared') < bundled.indexOf('def a'));
  assert.equal(parseImports(bundled).imports.join(), 'Lean');
  await assert.rejects(buildModule('Main.lean', async () => 'import LeanTT.Cycle'), /circular/);
  await assert.rejects(buildModule('../outside.lean', async () => ''), /no válida/);
  await assert.rejects(buildModule('Main.lean', async () => 'import Mathlib'), /proyecto local/);
  await assert.rejects(buildModule('Main.lean', async () => { throw Error('missing'); }), /missing/);

  const root = path.resolve(__dirname, '..');
  const temp = await fs.mkdtemp(path.join(os.tmpdir(), 'lean-playground-'));
  const compiler = spawnSync('elan', ['which', 'lean'], { cwd: root, encoding: 'utf8' });
  assert.equal(compiler.status, 0, compiler.stderr);
  const env = { ...process.env };
  delete env.LEAN_PATH;
  try {
    // Main covers all core modules; M80 checks a separately opened transitive module.
    for (const entry of ['Main.lean', 'LeanTT/M80_VerifiedQuantumCircuitCompilerAndStabilizers.lean',
      'demostraciones_matematicas/SumaImpares.lean']) {
      const code = await buildModule(entry, p => fs.readFile(path.join(root, p), 'utf8'));
      assert.ok(parseImports(code).imports.every(name => !name.startsWith('LeanTT')));
      const file = path.join(temp, 'Bundle.lean');
      await fs.writeFile(file, code);
      const result = spawnSync(compiler.stdout.trim(), ['-DwarningAsError=true', file], {
        cwd: temp, env, encoding: 'utf8', timeout: 60000, maxBuffer: 8 * 1024 * 1024,
      });
      assert.equal(result.status, 0, `${entry}: ${result.stdout}\n${result.stderr}\n${result.error || ''}`);
      console.log(`✔ Playground independiente: ${entry}`);
    }
  } finally {
    await fs.rm(temp, { recursive: true, force: true });
  }
  console.log('✔ Dependencias transitivas, duplicados, comentarios y errores comprobados.');
}
main().catch(error => { console.error(error); process.exitCode = 1; });
