/-! # Práctica independiente E00
Completa cada `sorry`. Consulta las pistas en README.md antes de abrir el solucionario.
Estos huecos son intencionales y no forman parte de la biblioteca verificada.
-/
namespace LeanTT.Practica.E00

variable {P Q R : Prop}

theorem identidad : P → P := by
  sorry

theorem constante : P → Q → P := by
  sorry

theorem composicion : (P → Q) → (Q → R) → P → R := by
  sorry

theorem intercambiar_conjuncion : P ∧ Q → Q ∧ P := by
  sorry

theorem introducir_disyuncion : P → P ∨ Q := by
  sorry

theorem eliminar_disyuncion : (P → R) → (Q → R) → P ∨ Q → R := by
  sorry

theorem contradiccion : P → ¬P → False := by
  sorry

theorem testigo : ∃ n : Nat, n = 3 := by
  sorry

theorem reescribir (a b : Nat) (h : a = b) : a + 1 = b + 1 := by
  sorry

theorem cero_mas (n : Nat) : 0 + n = n := by
  sorry

theorem longitud_map {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length := by
  sorry

theorem suma_cero (n : Nat) : n + 0 = n := by
  sorry

end LeanTT.Practica.E00
