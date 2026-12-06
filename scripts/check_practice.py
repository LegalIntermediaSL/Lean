"""Check that unfinished practice files contain only their expected hole warnings."""
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parent.parent
for template in sorted((root / "practica").glob("E*.lean")):
    result = subprocess.run(
        ["lake", "env", "lean", str(template)], cwd=root, text=True,
        capture_output=True, timeout=60,
    )
    output = result.stdout + result.stderr
    warnings = [line for line in output.splitlines() if "warning:" in line]
    unexpected = [line for line in warnings if "declaration uses 'sorry'" not in line.replace("`", "'")]
    if result.returncode or unexpected:
        raise SystemExit(f"Plantilla inválida: {template.name}\n{output}")
    holes = sum(line.strip() == "sorry" for line in template.read_text().splitlines())
    if len(warnings) != holes:
        raise SystemExit(f"Número inesperado de avisos en {template.name}: {output}")
    print(f"✔ {template.name}: {holes} huecos intencionales; sin otros errores ni avisos.")
