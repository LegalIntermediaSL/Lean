# Qué está formalizado: alcance de los modelos didácticos

Lean comprueba que una prueba tiene el tipo declarado. La relación entre ese tipo y un problema matemático o físico depende de sus definiciones e hipótesis. Cada módulo avanzado debe leerse con esta distinción.

| Módulo | Resultado comprobado | Alcance y siguiente paso |
| :--- | :--- | :--- |
| [M18: ordenación](../LeanTT/M18_VerifiedSortingAlgorithms.lean) | `insertionSort_correct`: salida ordenada y permutación de la entrada, incluidos los valores repetidos. | Corrección funcional de listas de naturales. No afirma estabilidad ni una cota formal del tiempo de ejecución. |
| [M72: Lagrangiano discreto](../LeanTT/M72_LagrangianMechanicsAndEulerLagrange.lean) | Equivalencia algebraica entre la variación definida y `SatisfiesDEL`; conservación del momento bajo `IsTranslationSymmetric`. | `L`, `d1`, `d2` son datos independientes sobre enteros. No se demuestra que `d1` y `d2` sean derivadas de `L`, ni se formalizan límites, diferenciabilidad o el teorema general continuo de Noether. El siguiente paso sería ligar estos datos mediante una semántica de derivación. |
| [M80: circuitos](../LeanTT/M80_VerifiedQuantumCircuitCompilerAndStabilizers.lean) | Preservación de la semántica del optimizador de un qubit, identidad de síntesis de `CZ` escalada y corrección de un paso de conjugación de Pauli. | `gottesman_knill_step_sound` trata un qubit y los generadores `H`, `S`, `X`, `Z`. No implementa un simulador estabilizador general para `n` qubits ni prueba complejidad polinómica. |

## Tres preguntas para cada demostración

1. ¿Qué significa exactamente cada definición del enunciado?
2. ¿Qué propiedades se prueban y cuáles se reciben como hipótesis?
3. ¿La conclusión vale para un caso concreto, para el modelo completo o para una teoría matemática más general?

`#eval` calcula ejemplos. Un `theorem` demuestra un enunciado general cuando sus variables son generales. Un nombre evocador o la ausencia de `sorry` no amplía lo que afirma el enunciado.

Los módulos introductorios y las [demostraciones matemáticas](../demostraciones_matematicas/README.md) permiten practicar esta lectura antes de abordar modelos de criptografía o física.
