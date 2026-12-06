/-!
# Suma de los primeros números impares

Para todo natural n: 1 + 3 + ... + (2n - 1) = n².
Definimos la suma por recursión para evitar restas truncadas en los naturales.
No requiere Mathlib ni otros módulos del repositorio.
-/

namespace DemostracionesMatematicas

/-- Suma de los primeros `n` impares: el siguiente sumando es `2 * n + 1`. -/
def sumaImpares : Nat → Nat
  | 0 => 0
  | n + 1 => sumaImpares n + (2 * n + 1)

/-- Paso algebraico: al cuadrado de `n` le añadimos el siguiente impar. -/
theorem paso_cuadrado (n : Nat) :
    n * n + (2 * n + 1) = (n + 1) * (n + 1) := by
  calc
    n * n + (2 * n + 1) = n * n + n + n + 1 := by omega
    _ = n * (n + 1) + (n + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ = (n + 1) * (n + 1) := (Nat.add_mul n 1 (n + 1)).symm.trans (by simp)

/-- Teorema principal: la suma de los primeros `n` impares es `n²`. -/
theorem sumaImpares_eq_cuadrado (n : Nat) : sumaImpares n = n * n := by
  induction n with
  | zero =>
    -- Caso base: suma vacía = 0².
    rfl
  | succ k ih =>
    -- ih : sumaImpares k = k * k
    -- Sustituimos la suma anterior por k² y aplicamos el lema algebraico.
    calc
      sumaImpares (k + 1) = sumaImpares k + (2 * k + 1) := rfl
      _ = k * k + (2 * k + 1) := by rw [ih]
      _ = (k + 1) * (k + 1) := paso_cuadrado k

-- Ejemplo computacional: 1 + 3 + 5 + 7 + 9 = 25.
#eval sumaImpares 5

-- Instancia del teorema general, comprobada por Lean.
example : sumaImpares 5 = 25 := sumaImpares_eq_cuadrado 5

end DemostracionesMatematicas
