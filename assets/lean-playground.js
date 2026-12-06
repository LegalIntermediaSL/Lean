/* Shared by the static viewer and its verification script. No browser dependencies. */
(function (root) {
  'use strict';

  // Keep positions and newlines so actual import declarations can be removed safely.
  function withoutComments(source) {
    var out = '', depth = 0, quoted = false;
    for (var i = 0; i < source.length; i++) {
      var c = source[i], pair = source.slice(i, i + 2);
      if (depth) {
        if (pair === '/-') { depth++; out += '  '; i++; }
        else if (pair === '-/') { depth--; out += '  '; i++; }
        else out += c === '\n' ? '\n' : ' ';
      } else if (quoted) {
        out += c;
        if (c === '\\' && i + 1 < source.length) out += source[++i];
        else if (c === '"') quoted = false;
      } else if (pair === '--') {
        while (i < source.length && source[i] !== '\n') { out += ' '; i++; }
        if (i < source.length) out += '\n';
      } else if (pair === '/-') { depth = 1; out += '  '; i++; }
      else { out += c; if (c === '"') quoted = true; }
    }
    return out;
  }

  function parseImports(source) {
    var imports = [], ranges = [];
    var re = /^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)/gm;
    for (var match of withoutComments(source).matchAll(re)) {
      imports.push(...match[1].trim().split(/\s+/).filter(Boolean));
      ranges.push([match.index, match.index + match[0].length]);
    }
    var body = source;
    ranges.reverse().forEach(function (range) {
      body = body.slice(0, range[0]) + body.slice(range[1]);
    });
    return { imports: imports, body: body };
  }

  function resolveRepoPath(currentRoutePath, href) {
      var isRouted = href.indexOf('#/') === 0;
      var raw = href.replace(/^#\/?/, '').split('#')[0].split('?')[0];
      if (isRouted || raw.charAt(0) === '/') {
        return raw.replace(/^\//, '');
      }
      var baseParts = (currentRoutePath || '/').split('/');
      baseParts.pop(); // Quitar el nombre del archivo actual para quedarnos con el directorio
      var relParts = raw.split('/');
      for (var i = 0; i < relParts.length; i++) {
        var seg = relParts[i];
        if (!seg || seg === '.') continue;
        if (seg === '..') {
          if (baseParts.length > 0) baseParts.pop();
        } else {
          baseParts.push(seg);
        }
      }
      return baseParts.filter(Boolean).join('/');
    }


  function staticRepoUrl(currentRoutePath, href, pageUrl) {
    return new URL(resolveRepoPath(currentRoutePath, href), new URL('.', pageUrl)).href;
  }

  function localModule(name) {
    return /^(LeanTT|demostraciones_matematicas)(\.|$)/.test(name);
  }

  async function buildModule(filePath, readFile) {
    if (!/^[A-Za-z0-9_/]+\.lean$/.test(filePath) || filePath.includes('//')) {
      throw new Error('Ruta de módulo no válida.');
    }
    var visited = new Set(), active = new Set(), external = new Set(), bodies = [];
    async function visit(path) {
      if (active.has(path)) throw new Error('Importación circular: ' + path);
      if (visited.has(path)) return;
      active.add(path);
      var parsed = parseImports(await readFile(path));
      for (var name of parsed.imports) {
        if (localModule(name)) await visit(name.replace(/\./g, '/') + '.lean');
        else {
          if (name !== 'Lean' && name !== 'Std' && name !== 'Init' &&
              !/^(Lean|Std|Init)\./.test(name)) {
            throw new Error('Este archivo requiere ' + name + '. Ábrelo en su proyecto local.');
          }
          external.add(name);
        }
      }
      bodies.push('-- Archivo: ' + path + '\n' + parsed.body);
      active.delete(path);
      visited.add(path);
    }
    await visit(filePath);
    return Array.from(external, function (name) { return 'import ' + name; }).join('\n') +
      '\n\n' + bodies.join('\n\n');
  }

  var api = { buildModule: buildModule, parseImports: parseImports, resolveRepoPath: resolveRepoPath, staticRepoUrl: staticRepoUrl };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.LeanPlayground = api;
})(typeof globalThis !== 'undefined' ? globalThis : this);
