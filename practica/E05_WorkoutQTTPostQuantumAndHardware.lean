import LeanTT.M61_QuantitativeTypeTheoryQTT
import LeanTT.M62_PostQuantumLatticeCryptoLWE
import LeanTT.M63_VerifiedNeuralNetworkReLURobustness
import LeanTT.M65_ConflictFreeReplicatedDataTypesCRDT
import LeanTT.M66_ReversibleAndQuantumGateLogic
import LeanTT.M69_VerifiedHardwareAdderAndALU

/-! # Práctica independiente E05
Completa cada `sorry`. Consulta las pistas en README.md antes de abrir el solucionario.
Estos huecos son intencionales y no forman parte de la biblioteca verificada.
-/

namespace LeanTT.Practica.E05

/-- EJERCICIO 1 (Identidad de Escalado Lineal en QTT):
    Demuestra que escalar un contexto de multiplicidades `Γ : List Mult` por la multiplicidad
    lineal `.one` (`1`) deja el contexto exactamente intacto (`scaleCtx .one Γ = Γ`). -/
theorem ej1_scaleCtx_one_id (Γ : List LeanTT.M61.Mult) :
    LeanTT.M61.Mult.scaleCtx .one Γ = Γ := by
  sorry

/-- EJERCICIO 2 (Cifrado LWE Sin Ruido):
    Usando `lwe_decrypt_correct` del Módulo 62, demuestra que si `0 < K` y el ruido es `e = 0`,
    el desencriptado LWE recupera exactamente el bit original `m : Bool`. -/
theorem ej2_lwe_noiseless_decrypt (K s a : Int) (m : Bool) (hK : 0 < K) :
    LeanTT.M62.lweDecrypt K s a (LeanTT.M62.lweEncrypt K s a 0 m) = m := by
  sorry

/-- EJERCICIO 3 (Caracterización de Puntos Fijos Positivos de `ReLU`):
    Demuestra que para toda entrada no negativa `0 ≤ x`, la función de activación `relu x`
    actúa como la identidad (`relu x = x`). -/
theorem ej3_relu_eq_self_of_nonneg {x : Int} (h : 0 ≤ x) :
    LeanTT.M63.relu x = x := by
  sorry

/-- EJERCICIO 4 (Simetría de las Entradas `a` y `b` en un *Full-Adder* de Hardware):
    Demuestra que intercambiar los cables de entrada `a` y `b` en un sumador completo de 1 bit
    produce exactamente el mismo bit de suma y el mismo bit de acarreo (`fullAdder a b cin = fullAdder b a cin`). -/
theorem ej4_fullAdder_comm_ab (a b cin : Bool) :
    LeanTT.M69.fullAdder a b cin = LeanTT.M69.fullAdder b a cin := by
  sorry

end LeanTT.Practica.E05
