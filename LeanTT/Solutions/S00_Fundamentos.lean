/-! # Soluciones del taller inicial: lógica, igualdad e inducción
Reconstruye primero las pruebas de `practica/E00_Fundamentos.lean`.
-/
namespace LeanTT.Solutions.S00

variable {P Q R : Prop}

theorem identidad : P → P := by
  intro hp
  exact hp

theorem constante : P → Q → P := by
  intro hp _hq
  exact hp

theorem composicion : (P → Q) → (Q → R) → P → R := by
  intro hpq hqr hp
  exact hqr (hpq hp)

theorem intercambiar_conjuncion : P ∧ Q → Q ∧ P := by
  rintro ⟨hp, hq⟩
  exact ⟨hq, hp⟩

theorem introducir_disyuncion : P → P ∨ Q := by
  intro hp
  exact Or.inl hp

theorem eliminar_disyuncion : (P → R) → (Q → R) → P ∨ Q → R := by
  intro hpr hqr hpq
  rcases hpq with hp | hq
  · exact hpr hp
  · exact hqr hq

theorem contradiccion : P → ¬P → False := by
  intro hp hnp
  exact hnp hp

theorem testigo : ∃ n : Nat, n = 3 := by
  exact ⟨3, rfl⟩

theorem reescribir (a b : Nat) (h : a = b) : a + 1 = b + 1 := by
  rw [h]

theorem cero_mas (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [Nat.add_succ, ih]

theorem longitud_map {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.length_cons, ih]

theorem suma_cero (n : Nat) : n + 0 = n := by
  rfl

end LeanTT.Solutions.S00
