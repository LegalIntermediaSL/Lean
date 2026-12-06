"""Generate (or check) static proof-reader data from actual Lean trace_state output."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent.parent
TRACE = ROOT / "demostraciones_matematicas/SumaImparesTraza.lean"
SOURCE = ROOT / "demostraciones_matematicas/SumaImpares.lean"
OUTPUT = ROOT / "demostraciones_matematicas/visualizaciones/datos.js"

STEPS = [
    ("enunciado", "Leer el enunciado", "induction n with", "Queremos una igualdad para cualquier natural n. La inducción divide la prueba en cero y sucesor.", "Identifica primero qué varía y qué afirmas sobre esa variable."),
    ("base", "Comprobar el caso cero", "rfl", "La suma vacía y 0 × 0 se reducen a cero. No hace falta una hipótesis ni comprobar muchos ejemplos.", "Pregunta si ambos lados coinciden al desarrollar sus definiciones."),
    ("hipotesis", "Leer la hipótesis inductiva", "calc", "Para un k arbitrario, ih nos da el resultado en k. La meta pide el resultado en k + 1: todavía hay que construir ese puente.", "Di en voz alta qué sabes para k y qué debes probar para k + 1."),
    ("definicion", "Desplegar la suma siguiente", "rfl", "La definición recursiva dice que el siguiente cuadrado se forma añadiendo el impar 2k + 1 a la suma anterior.", "Despliega solo la definición que conecta el dato nuevo con el anterior."),
    ("reescritura", "Usar lo que ya sabemos", "rw [ih]", "Reemplazamos sumaImpares k por k × k usando ih. Todo lo que rodea esa subexpresión se conserva.", "Localiza la subexpresión exacta antes de reescribir y predice el resultado."),
    ("lema", "Cerrar el paso algebraico", "exact paso_cuadrado k", "El lema paso_cuadrado k tiene exactamente la igualdad pendiente. El álgebra ya se demostró aparte.", "Consulta el tipo de un lema y comprueba que encaja con la meta."),
    ("cierre", "Reunir los dos casos", "-- Ambas ramas están demostradas", "Lean ha comprobado el caso cero y el paso de k a k + 1. No quedan metas pendientes en esta demostración.", "Una prueba por inducción cubre todos los naturales; el dibujo solo muestra instancias."),
]


def generate() -> str:
    result = subprocess.run(
        ["lake", "env", "lean", "--json", str(TRACE.relative_to(ROOT))],
        cwd=ROOT, capture_output=True, text=True, timeout=60,
    )
    messages = [json.loads(line) for line in result.stdout.splitlines() if line.startswith("{")]
    failures = [m for m in messages if m.get("severity") in ("error", "warning")]
    if result.returncode or failures:
        raise RuntimeError(result.stdout + result.stderr)
    markers = {i: match.group(1) for i, line in enumerate(TRACE.read_text().splitlines(), 1)
               if (match := re.search(r"trace_state\s+-- @paso (\w+)", line))}
    traces = {markers[m["pos"]["line"]]: m["data"] for m in messages
              if m.get("kind") == "trace" and m.get("pos", {}).get("line") in markers}
    if set(traces) != {step[0] for step in STEPS}:
        raise RuntimeError(f"Trazas incompletas: {sorted(traces)}")
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=ROOT, text=True).strip()
    payload = {
        "title": "La suma de impares forma un cuadrado",
        "compiler": version,
        "source": SOURCE.read_text(),
        "traceSource": TRACE.read_text(),
        "sourceHash": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "steps": [dict(id=key, title=title, code=code, explanation=explanation,
                       technique=technique, state=traces[key])
                  for key, title, code, explanation, technique in STEPS],
    }
    return "// Generado con scripts/update_proof_visualizations.py; no editar a mano.\n" + \
        "globalThis.LeanProofData = " + json.dumps(payload, ensure_ascii=False, indent=2) + ";\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if captured proof data is outdated")
    args = parser.parse_args()
    generated = generate()
    if args.check:
        # The platform/build metadata in --version can differ between Linux and macOS.
        stored = OUTPUT.read_text() if OUTPUT.exists() else ""
        def normalize(text: str) -> str:
            return re.sub(r'"compiler": "[^"]*"', '"compiler": "Lean"', text)
        if normalize(stored) != normalize(generated):
            raise SystemExit("Las trazas visuales están desactualizadas. Ejecuta python3 scripts/update_proof_visualizations.py")
        print("✔ Siete estados visuales reproducidos con Lean; fuentes y trazas sincronizadas.")
    else:
        OUTPUT.parent.mkdir(parents=True, exist_ok=True)
        OUTPUT.write_text(generated)
        print(f"✔ Estados de Lean guardados en {OUTPUT.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
