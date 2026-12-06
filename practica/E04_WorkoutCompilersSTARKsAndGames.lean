import LeanTT.M51_ContinuationPassingStyleCPS
import LeanTT.M53_LinearTemporalLogicModelChecking
import LeanTT.M55_STARKsAndFRILowDegreeFolding
import LeanTT.M56_GameTheoryNashEquilibriumAndVCG
import LeanTT.M59_SymbolicExecutionAndWP

/-! # Práctica independiente E04
Completa cada `sorry`. Consulta las pistas en README.md antes de abrir el solucionario.
Estos huecos son intencionales y no forman parte de la biblioteca verificada.
-/

namespace LeanTT.Practica.E04

/-- EJERCICIO 1 (Evaluación CPS de una Suma):
    Demuestra que evaluar `.add e1 e2` mediante `runCPS` devuelve la suma de `runCPS e1` y `runCPS e2`. -/
theorem ej1_runCPS_add (e1 e2 : LeanTT.M51.Expr) :
    LeanTT.M51.runCPS (.add e1 e2) = LeanTT.M51.runCPS e1 + LeanTT.M51.runCPS e2 := by
  sorry

/-- EJERCICIO 2 (Distributividad de `Always` sobre la Conjunción en LTL):
    Demuestra que para toda traza `τ : Trace State`, `□(φ ∧ ψ)` equivale a `(□ φ) ∧ (□ ψ)`. -/
theorem ej2_ltl_always_and_iff {State : Type} (φ ψ : LeanTT.M53.LTLProp State)
    (τ : LeanTT.M53.Trace State) :
    LeanTT.M53.always (fun σ => φ σ ∧ ψ σ) τ ↔
      (LeanTT.M53.always φ τ ∧ LeanTT.M53.always ψ τ) := by
  sorry

/-- EJERCICIO 3 (Diferencia Simétrica en el Plegado FRI de STARKs):
    En el Módulo 55 demostramos que `P(x) + P(-x) = 2 · P_even(x²)`.
    Demuestra ahora la identidad dual para la parte impar:
    `P(x) - P(-x) = 2 · (P_odd(x²) · x)`! -/
theorem ej3_fri_symmetric_diff (P : LeanTT.M55.PolyDeg3) (x : Int) :
    LeanTT.M55.evalDeg3 P x - LeanTT.M55.evalDeg3 P (-x) =
      2 * (LeanTT.M55.evalDeg1 (LeanTT.M55.oddPart P) (x * x) * x) := by
  sorry

/-- EJERCICIO 4 (Verificación con `wp` de Dijkstra de Incremento Doble):
    Usando `hoareTriple_iff_imp_wp` del Módulo 59, demuestra que ejecutar dos veces `x := x + 1`
    desde cualquier estado con `s.x = n` termina con `s.x = n + 2`. -/
theorem ej4_double_inc_wp (n : Int) :
    LeanTT.M59.HoareTriple
      (fun s => s.x = n)
      (.seq (.assignX (.add .varX (.const 1)))
            (.assignX (.add .varX (.const 1))))
      (fun s => s.x = n + 2) := by
  sorry

end LeanTT.Practica.E04
