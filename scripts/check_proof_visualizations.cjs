const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const { squareModel } = require('../demostraciones_matematicas/visualizaciones/visualizador.js');
const { staticRepoUrl } = require('../assets/lean-playground.js');

assert.equal(staticRepoUrl('/demostraciones_matematicas/README', 'visualizaciones/index.html', 'https://example.org/Lean/index.html#/demostraciones_matematicas/README'), 'https://example.org/Lean/demostraciones_matematicas/visualizaciones/index.html');
assert.equal(staticRepoUrl('/docs/ruta_inicial', '/demostraciones_matematicas/visualizaciones/index.html', 'https://example.org/Lean/'), 'https://example.org/Lean/demostraciones_matematicas/visualizaciones/index.html');

// Exhaust the supported range, including the empty square and all layer toggles.
for (let n = 0; n <= 12; n++) {
  for (const includeNext of [false, true]) {
    const model = squareModel(n, includeNext);
    assert.equal(model.cells.length, model.side ** 2);
    assert.equal(model.cells.filter(cell => !cell.isNew).length, n ** 2);
    assert.equal(model.cells.filter(cell => cell.isNew).length, includeNext ? 2 * n + 1 : 0);
    assert.equal(new Set(model.cells.map(cell => `${cell.row},${cell.col}`)).size, model.cells.length);
    let sum = 0;
    for (let k = 0; k < model.side; k++) sum += 2 * k + 1;
    assert.equal(sum, model.total);
  }
}
assert.throws(() => squareModel(-1, true), RangeError);
assert.throws(() => squareModel(13, true), RangeError);
assert.throws(() => squareModel(1.5, true), RangeError);

const root = path.resolve(__dirname, '..');
const context = {};
vm.runInNewContext(fs.readFileSync(path.join(root, 'demostraciones_matematicas/visualizaciones/datos.js'), 'utf8'), context);
const data = context.LeanProofData;
assert.equal(data.steps.length, 7);
assert.equal(new Set(data.steps.map(step => step.id)).size, 7);
assert.ok(data.steps.find(step => step.id === 'hipotesis').state.includes('ih : sumaImpares k = k * k'));
assert.equal(data.steps.find(step => step.id === 'cierre').state, '');
assert.equal(data.source, fs.readFileSync(path.join(root, 'demostraciones_matematicas/SumaImpares.lean'), 'utf8'));
console.log('✔ Geometría: 26 configuraciones, capas impares, límites y suma vacía.');
console.log('✔ Lector: siete pasos, hipótesis inductiva y cierre sin metas.');
