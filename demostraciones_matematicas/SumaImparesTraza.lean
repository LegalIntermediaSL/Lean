import demostraciones_matematicas.SumaImpares

/-!
# Recorrido verificable de la demostración
Los marcadores `@paso` permiten extraer estados reales para el lector visual.
Este archivo verifica de nuevo el mismo enunciado usando la definición y el lema originales.
-/

namespace DemostracionesMatematicas.Visualizacion

open DemostracionesMatematicas

theorem sumaImpares_visual (n : Nat) : sumaImpares n = n * n := by
  trace_state -- @paso enunciado
  induction n with
  | zero =>
    trace_state -- @paso base
    rfl
  | succ k ih =>
    trace_state -- @paso hipotesis
    calc
      sumaImpares (k + 1) = sumaImpares k + (2 * k + 1) := by
        trace_state -- @paso definicion
        rfl
      _ = k * k + (2 * k + 1) := by
        trace_state -- @paso reescritura
        rw [ih]
      _ = (k + 1) * (k + 1) := by
        trace_state -- @paso lema
        exact paso_cuadrado k
  trace_state -- @paso cierre

end DemostracionesMatematicas.Visualizacion
