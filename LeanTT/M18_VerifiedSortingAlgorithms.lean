/-!
# Módulo 18: Algoritmos de Ordenación Formalmente Verificados (`Insertion Sort`)
## Ámbito: Verificación Formal de Algoritmos

Demostrar que un algoritmo de ordenación es correcto exige probar dos propiedades:
1. Que la salida está **ordenada** (`Sorted (insertionSort xs)`).
2. Que la salida es una **permutación** de la entrada: conserva elementos y multiplicidades.
   Conservar solo la longitud no basta: devolver ceros también conservaría la longitud.

En este módulo definimos inductivamente el predicado `Sorted` y demostramos formalmente
que `insertionSort` siempre devuelve una lista ordenada para cualquier entrada `xs : List Nat`.
-/

namespace LeanTT.M18

/-- Inserta un número `x` en la posición ordenada correspondiente de una lista -/
@[simp]
def orderedInsert (x : Nat) : List Nat → List Nat
  | []      => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: orderedInsert x ys

/-- Ordenación por inserción (`Insertion Sort`) -/
@[simp]
def insertionSort : List Nat → List Nat
  | []      => []
  | x :: xs => orderedInsert x (insertionSort xs)

#eval insertionSort [9, 3, 7, 1, 5, 2, 8] -- [1, 2, 3, 5, 7, 8, 9]

/-! ## 1. Preservación de la Longitud -/

@[simp]
theorem length_orderedInsert (x : Nat) (xs : List Nat) :
    (orderedInsert x xs).length = xs.length + 1 := by
  induction xs with
  | nil          => rfl
  | cons y ys ih =>
    dsimp [orderedInsert]
    split
    · rfl
    · simp [ih]

theorem length_insertionSort (xs : List Nat) :
    (insertionSort xs).length = xs.length := by
  induction xs with
  | nil          => rfl
  | cons x xs ih => simp [ih]

/-! ## 2. Especificación Inductiva de Lista Ordenada (`Sorted`) -/

/-- Una lista está ordenada si es vacía, tiene un solo elemento, o su cabeza es `≤` que
    el siguiente elemento y la cola está ordenada. -/
inductive Sorted : List Nat → Prop where
  | nil  : Sorted []
  | single (x : Nat) : Sorted [x]
  | cons (x y : Nat) (ys : List Nat) (hle : x ≤ y) (hs : Sorted (y :: ys)) :
      Sorted (x :: y :: ys)

/-- Lema clave: Si `y :: ys` está ordenada, entonces `orderedInsert x (y :: ys)` también lo está -/
theorem sorted_orderedInsert (x : Nat) (xs : List Nat) (h : Sorted xs) :
    Sorted (orderedInsert x xs) := by
  induction h with
  | nil =>
    exact Sorted.single x
  | single y =>
    dsimp [orderedInsert]
    split
    · next hxy => exact Sorted.cons x y [] hxy (Sorted.single y)
    · next hxy =>
      have hyx : y ≤ x := by omega
      exact Sorted.cons y x [] hyx (Sorted.single x)
  | cons y z zs hyz hsz ih =>
    dsimp [orderedInsert]
    split
    · next hxy =>
      exact Sorted.cons x y (z :: zs) hxy (Sorted.cons y z zs hyz hsz)
    · next hxy =>
      have hyx : y ≤ x := by omega
      dsimp [orderedInsert] at ih ⊢
      split
      · next hxz =>
        split at ih
        · exact Sorted.cons y x (z :: zs) hyx ih
        · contradiction
      · next hxz =>
        split at ih
        · contradiction
        · exact Sorted.cons y z (orderedInsert x zs) hyz ih

/-- TEOREMA PRINCIPAL: Para toda lista `xs : List Nat`, `insertionSort xs` está ordenada! -/
theorem sorted_insertionSort (xs : List Nat) : Sorted (insertionSort xs) := by
  induction xs with
  | nil          => exact Sorted.nil
  | cons x xs ih => exact sorted_orderedInsert x (insertionSort xs) ih

/-! ## 3. Conservación de los Elementos y Corrección Completa -/

/-- Insertar `x` solo cambia el orden de `x :: xs`. -/
theorem perm_orderedInsert (x : Nat) (xs : List Nat) :
    List.Perm (orderedInsert x xs) (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    dsimp [orderedInsert]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

/-- La ordenación conserva todos los valores, incluidos los repetidos. -/
theorem perm_insertionSort (xs : List Nat) :
    List.Perm (insertionSort xs) xs := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    exact (perm_orderedInsert x (insertionSort xs)).trans (List.Perm.cons x ih)

/-- Especificación completa: salida ordenada y con los mismos elementos. -/
theorem insertionSort_correct (xs : List Nat) :
    Sorted (insertionSort xs) ∧ List.Perm (insertionSort xs) xs :=
  ⟨sorted_insertionSort xs, perm_insertionSort xs⟩

end LeanTT.M18
