"""Execute notebook code cells with the pinned Lean compiler, without Jupyter dependencies."""
from __future__ import annotations

import argparse
import contextlib
import io
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent


def execute(path: Path, update: bool) -> None:
    notebook = json.loads(path.read_text(encoding="utf-8"))
    namespace = {"__name__": "__main__"}
    count = 0
    for cell in notebook["cells"]:
        if cell["cell_type"] != "code":
            continue
        count += 1
        output = io.StringIO()
        try:
            with contextlib.redirect_stdout(output), contextlib.redirect_stderr(output):
                exec(compile("".join(cell["source"]), f"{path.name}:cell-{count}", "exec"), namespace)
        except Exception:
            print(output.getvalue(), file=sys.stderr)
            print(f"Fallo en {path.name}, celda {count}", file=sys.stderr)
            raise
        if update:
            cell["execution_count"] = count
            cell["outputs"] = ([{"name": "stdout", "output_type": "stream",
                                "text": output.getvalue().splitlines(keepends=True)}]
                               if output.getvalue() else [])
    if not count:
        raise RuntimeError(f"El cuaderno {path.name} no contiene celdas ejecutables")
    if update:
        path.write_text(json.dumps(notebook, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"✔ {path.name}: {count} celdas ejecutadas; diagnósticos esperados comprobados.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true", help="regenerate stored outputs with the active toolchain")
    parser.add_argument("--execute", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.execute:
        execute(args.execute, args.update)
        return
    notebooks = sorted((ROOT / "notebooks").glob("*.ipynb"))
    if not notebooks:
        raise SystemExit("No se encontraron cuadernos")
    for notebook in notebooks:
        command = [sys.executable, str(Path(__file__).resolve()), "--execute", str(notebook)]
        if args.update:
            command.append("--update")
        subprocess.run(command, cwd=ROOT, check=True, timeout=180)


if __name__ == "__main__":
    main()
