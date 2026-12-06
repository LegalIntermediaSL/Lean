module

public import Mathlib.Tactic.Ring

public section

/-! # Reutilizar estructuras y tácticas de Mathlib
El mismo enunciado sirve para cualquier anillo conmutativo `R`.
`ring` normaliza polinomios; Lean comprueba el término de prueba producido.
-/
namespace PuenteMathlib

variable {R : Type*} [CommRing R]

-- Coloca el cursor aquí para consultar las firmas en el Infoview.
#check add_comm
#check pow_two

/-- Reutilización directa de un resultado de la biblioteca. -/
theorem intercambiar_suma (a b : R) : a + b = b + a := by
  exact add_comm a b

/-- Identidad polinómica sobre una estructura ya definida en Mathlib. -/
theorem cuadrado_suma (a b : R) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

/-- Reescritura con un lema general, sin rehacer una prueba de potencias. -/
theorem cuadrado_como_producto (a : R) : a ^ 2 = a * a := by
  rw [pow_two]

end PuenteMathlib
