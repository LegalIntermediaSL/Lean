# Ruta inicial: aprender Lean mediante pruebas pequeñas

Esta ruta tiene ocho etapas. Avanza cuando puedas resolver la práctica sin copiar una solución y explicar el estado del Infoview. Los minicursos y las aplicaciones avanzadas quedan disponibles como ampliación.

## Preparación

Abre la carpeta raíz del repositorio en VS Code y sigue la [guía de instalación](00_vscode_ecosistema_y_tutoriales.md). Ejecuta:

```bash
lake build
```

Abre [E00_Fundamentos.lean](../practica/E00_Fundamentos.lean). Los `sorry` son huecos intencionales: sustituye cada uno por una demostración. Las [pistas progresivas](../practica/README.md) están separadas de las soluciones.

## Itinerario y criterios de dominio

| Etapa | Material | Práctica | Puedes avanzar cuando… |
| :--- | :--- | :--- | :--- |
| 1. Leer una meta | [M14: pruebas paso a paso](../LeanTT/M14_DidacticStepByStepProofs.lean) | E00: `identidad`, `constante`, `composicion` | Distingues hipótesis y conclusión y eliges entre `intro`, `exact` y `apply`. |
| 2. Lógica | [M04: Curry–Howard](../LeanTT/M04_CurryHoward.lean) | E00: conjunción, disyunción, contradicción y testigo | Construyes y descompones `∧`, `∨` y `∃` y explicas cada rama. |
| 3. Funciones | [M01: cálculo lambda](../LeanTT/M01_LambdaCalculus.lean) | [E01](../practica/E01_WorkoutLambdaAndLogic.lean): ejercicios 1–3 | Escribes una función con `fun` y explicas una igualdad cerrada con `rfl`. |
| 4. Igualdad | [M08: tácticas y cadenas de igualdades](../LeanTT/M08_TacticsAndCalculationalProofs.lean) | E00: `reescribir`, `suma_cero` | Usas `rw` y diferencias igualdad por cálculo de una igualdad que requiere un lema. |
| 5. Inducción | [M05: familias inductivas](../LeanTT/M05_InductiveFamilies.lean) | E00: `cero_mas`, `longitud_map` | Enuncias el caso base, el paso y la hipótesis inductiva antes de escribir las tácticas. |
| 6. Tipos dependientes | [M15: desde cero](../LeanTT/M15_DidacticDependentTypesFromZero.lean), después [M02](../LeanTT/M02_DependentTypes.lean) | [E02](../practica/E02_WorkoutInductiveFamiliesAndEquality.lean) y E01: ejercicio 4 | Explicas cómo el índice de un vector evita pedir la cabeza de una lista vacía. |
| 7. Una demostración completa | [Suma de impares](../demostraciones_matematicas/README.md) | Reconstruir el teorema sin consultar su cuerpo | Separas el lema algebraico de la inducción y distingues probar de evaluar ejemplos. |
| 8. Generalizar y reutilizar | [M81: anatomía de pruebas](../LeanTT/M81_ProofAnatomyAndAIScaffolding.lean), después [puente a Mathlib](../ejemplos_mathlib/README.md) | Reconstruir la prueba de `fastRev` y compilar el ejemplo de Mathlib | Detectas cuándo reforzar una hipótesis inductiva y encuentras un lema existente. |

Consulta la [guía de tácticas](16_arbol_decision_tacticas_cheatsheet.md) cuando te bloquees. Prueba primero una pista; abre el solucionario después de intentar escribir la prueba.

## Continuar según tus intereses

- Programación y verificación: M17–M20, después [taller E03](../practica/E03_WorkoutVerificationAndCryptography.lean).
- Fundamentos: minicursos de cálculo lambda y teoría de tipos.
- Aplicaciones: talleres E04–E06, después de estudiar los módulos que importa cada plantilla.

Antes de interpretar una aplicación, lee [qué está formalizado en los modelos](alcance_modelos.md). Que Lean acepte una prueba garantiza su enunciado formal; la elección de las definiciones determina qué problema describe.
