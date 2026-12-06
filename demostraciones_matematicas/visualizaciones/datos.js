// Generado con scripts/update_proof_visualizations.py; no editar a mano.
globalThis.LeanProofData = {
  "title": "La suma de impares forma un cuadrado",
  "compiler": "Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)",
  "source": "/-!\n# Suma de los primeros números impares\n\nPara todo natural n: 1 + 3 + ... + (2n - 1) = n².\nDefinimos la suma por recursión para evitar restas truncadas en los naturales.\nNo requiere Mathlib ni otros módulos del repositorio.\n-/\n\nnamespace DemostracionesMatematicas\n\n/-- Suma de los primeros `n` impares: el siguiente sumando es `2 * n + 1`. -/\ndef sumaImpares : Nat → Nat\n  | 0 => 0\n  | n + 1 => sumaImpares n + (2 * n + 1)\n\n/-- Paso algebraico: al cuadrado de `n` le añadimos el siguiente impar. -/\ntheorem paso_cuadrado (n : Nat) :\n    n * n + (2 * n + 1) = (n + 1) * (n + 1) := by\n  calc\n    n * n + (2 * n + 1) = n * n + n + n + 1 := by omega\n    _ = n * (n + 1) + (n + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega\n    _ = (n + 1) * (n + 1) := by rw [Nat.add_mul, Nat.one_mul]\n\n/-- Teorema principal: la suma de los primeros `n` impares es `n²`. -/\ntheorem sumaImpares_eq_cuadrado (n : Nat) : sumaImpares n = n * n := by\n  induction n with\n  | zero =>\n    -- Caso base: suma vacía = 0².\n    rfl\n  | succ k ih =>\n    -- ih : sumaImpares k = k * k\n    -- Sustituimos la suma anterior por k² y aplicamos el lema algebraico.\n    calc\n      sumaImpares (k + 1) = sumaImpares k + (2 * k + 1) := rfl\n      _ = k * k + (2 * k + 1) := by rw [ih]\n      _ = (k + 1) * (k + 1) := paso_cuadrado k\n\n-- Ejemplo computacional: 1 + 3 + 5 + 7 + 9 = 25.\n#eval sumaImpares 5\n\n-- Instancia del teorema general, comprobada por Lean.\nexample : sumaImpares 5 = 25 := sumaImpares_eq_cuadrado 5\n\nend DemostracionesMatematicas\n",
  "traceSource": "import demostraciones_matematicas.SumaImpares\n\n/-!\n# Recorrido verificable de la demostración\nLos marcadores `@paso` permiten extraer estados reales para el lector visual.\nEste archivo verifica de nuevo el mismo enunciado usando la definición y el lema originales.\n-/\n\nnamespace DemostracionesMatematicas.Visualizacion\n\nopen DemostracionesMatematicas\n\ntheorem sumaImpares_visual (n : Nat) : sumaImpares n = n * n := by\n  trace_state -- @paso enunciado\n  induction n with\n  | zero =>\n    trace_state -- @paso base\n    rfl\n  | succ k ih =>\n    trace_state -- @paso hipotesis\n    calc\n      sumaImpares (k + 1) = sumaImpares k + (2 * k + 1) := by\n        trace_state -- @paso definicion\n        rfl\n      _ = k * k + (2 * k + 1) := by\n        trace_state -- @paso reescritura\n        rw [ih]\n      _ = (k + 1) * (k + 1) := by\n        trace_state -- @paso lema\n        exact paso_cuadrado k\n  trace_state -- @paso cierre\n\nend DemostracionesMatematicas.Visualizacion\n",
  "sourceHash": "d4b05406959815ce532bb9af43ceee596c4018504f8e7a6a100b8d127ef2057b",
  "steps": [
    {
      "id": "enunciado",
      "title": "Leer el enunciado",
      "code": "induction n with",
      "explanation": "Queremos una igualdad para cualquier natural n. La inducción divide la prueba en cero y sucesor.",
      "technique": "Identifica primero qué varía y qué afirmas sobre esa variable.",
      "state": "n : Nat\n⊢ sumaImpares n = n * n"
    },
    {
      "id": "base",
      "title": "Comprobar el caso cero",
      "code": "rfl",
      "explanation": "La suma vacía y 0 × 0 se reducen a cero. No hace falta una hipótesis ni comprobar muchos ejemplos.",
      "technique": "Pregunta si ambos lados coinciden al desarrollar sus definiciones.",
      "state": "case zero\n⊢ sumaImpares 0 = 0 * 0"
    },
    {
      "id": "hipotesis",
      "title": "Leer la hipótesis inductiva",
      "code": "calc",
      "explanation": "Para un k arbitrario, ih nos da el resultado en k. La meta pide el resultado en k + 1: todavía hay que construir ese puente.",
      "technique": "Di en voz alta qué sabes para k y qué debes probar para k + 1.",
      "state": "case succ\nk : Nat\nih : sumaImpares k = k * k\n⊢ sumaImpares (k + 1) = (k + 1) * (k + 1)"
    },
    {
      "id": "definicion",
      "title": "Desplegar la suma siguiente",
      "code": "rfl",
      "explanation": "La definición recursiva dice que el siguiente cuadrado se forma añadiendo el impar 2k + 1 a la suma anterior.",
      "technique": "Despliega solo la definición que conecta el dato nuevo con el anterior.",
      "state": "k : Nat\nih : sumaImpares k = k * k\n⊢ sumaImpares (k + 1) = sumaImpares k + (2 * k + 1)"
    },
    {
      "id": "reescritura",
      "title": "Usar lo que ya sabemos",
      "code": "rw [ih]",
      "explanation": "Reemplazamos sumaImpares k por k × k usando ih. Todo lo que rodea esa subexpresión se conserva.",
      "technique": "Localiza la subexpresión exacta antes de reescribir y predice el resultado.",
      "state": "k : Nat\nih : sumaImpares k = k * k\n⊢ sumaImpares k + (2 * k + 1) = k * k + (2 * k + 1)"
    },
    {
      "id": "lema",
      "title": "Cerrar el paso algebraico",
      "code": "exact paso_cuadrado k",
      "explanation": "El lema paso_cuadrado k tiene exactamente la igualdad pendiente. El álgebra ya se demostró aparte.",
      "technique": "Consulta el tipo de un lema y comprueba que encaja con la meta.",
      "state": "k : Nat\nih : sumaImpares k = k * k\n⊢ k * k + (2 * k + 1) = (k + 1) * (k + 1)"
    },
    {
      "id": "cierre",
      "title": "Reunir los dos casos",
      "code": "-- Ambas ramas están demostradas",
      "explanation": "Lean ha comprobado el caso cero y el paso de k a k + 1. No quedan metas pendientes en esta demostración.",
      "technique": "Una prueba por inducción cubre todos los naturales; el dibujo solo muestra instancias.",
      "state": ""
    }
  ]
};
