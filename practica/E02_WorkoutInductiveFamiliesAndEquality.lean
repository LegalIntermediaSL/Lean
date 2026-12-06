/-! # Práctica independiente E02
Completa cada `sorry`. Consulta las pistas en README.md antes de abrir el solucionario.
Estos huecos son intencionales y no forman parte de la biblioteca verificada.
-/

namespace LeanTT.Practica.E02

universe u v

/-- Familia inductiva de vectores de longitud exacta `n` para los ejercicios del Taller 02 -/
inductive VecE (α : Type u) : Nat → Type u where
  | nil  : VecE α 0
  | cons : {n : Nat} → α → VecE α n → VecE α (n + 1)
  deriving Repr, DecidableEq

namespace VecE

/-- EJERCICIO 1 (Cabeza segura en tiempo de compilación):
    Extrae el primer elemento de un vector no vacío `VecE α (n + 1)` sin usar `Option`. -/
def ej1_head {α : Type u} {n : Nat} : VecE α (n + 1) → α := by
  sorry

/-- EJERCICIO 2 (Cola segura en tiempo de compilación):
    Extrae la cola de longitud `n` de un vector `VecE α (n + 1)`. -/
def ej2_tail {α : Type u} {n : Nat} : VecE α (n + 1) → VecE α n := by
  sorry

/-- EJERCICIO 3 (Reconstrucción η de un vector no vacío):
    Demuestra por casos sobre `v : VecE α (n + 1)` que unir su cabeza y su cola reconstruye `v`. -/
theorem ej3_cons_head_tail {α : Type u} {n : Nat} (v : VecE α (n + 1)) :
    VecE.cons (ej1_head v) (ej2_tail v) = v := by
  sorry

/-- EJERCICIO 4 (Mapeo preservando el índice de longitud `n`):
    Define `map` sobre `VecE α n` y demuestra que mapear la identidad devuelve el mismo vector. -/
@[simp]
def ej4_map {α : Type u} {β : Type v} {n : Nat} (f : α → β) : VecE α n → VecE β n := by
  sorry

theorem ej4_map_id {α : Type u} {n : Nat} (v : VecE α n) :
    ej4_map (fun x => x) v = v := by
  sorry

/-- EJERCICIO 5 (Fusión de dos `map` sucesivos sin recorrer el vector dos veces):
    Demuestra que `ej4_map g (ej4_map f v) = ej4_map (fun x => g (f x)) v`. -/
theorem ej5_map_map {α β γ : Type u} {n : Nat} (f : α → β) (g : β → γ) (v : VecE α n) :
    ej4_map g (ej4_map f v) = ej4_map (fun x => g (f x)) v := by
  sorry

end VecE
end LeanTT.Practica.E02
