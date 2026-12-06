# Técnicas para entender demostraciones de Lean

Empieza por el [laboratorio visual](visualizaciones/index.html ':ignore :target=_self') o vuelve al [índice de demostraciones](README.md). El objetivo es poder explicar por qué cada paso transforma lo que falta demostrar.

## 1. Traduce el tipo antes de leer la prueba

Un teorema es un enunciado con un tipo. Identifica los objetos, las hipótesis y la conclusión.

| Forma de la meta | Lectura | Primer movimiento habitual |
| :--- | :--- | :--- |
| `P → Q` | Si P, entonces Q | Introducir P con `intro`. |
| `∀ x, P x` | Para todo x, vale P x | Introducir un x arbitrario. |
| `P ∧ Q` | P y Q | `constructor` abre las dos obligaciones. |
| `P ∨ Q` | P o Q | Elegir un lado con `left` o `right`. |
| `∃ x, P x` | Existe un x que cumple P | Dar un testigo y demostrar su propiedad. |
| `a = b` | a es igual a b | Comprobar si basta calcular; si no, buscar igualdades o lemas. |

Estas son pistas de lectura, no reglas que resuelvan cualquier meta de esa forma. Una biblioteca importada también puede contener un lema que dé directamente la conclusión.

## 2. Separa lo que sabes de lo que debes probar

En el Infoview, las líneas por encima de `⊢` forman el contexto. La línea por debajo es la meta.

```text
k : Nat
ih : sumaImpares k = k * k
⊢ sumaImpares (k + 1) = (k + 1) * (k + 1)
```

Lee: «k es un natural. Sé que la suma de k impares es k². Debo demostrar que la suma de k + 1 impares es (k + 1)²».

No leas `ih` como si ya concediera el caso siguiente. No confundas `k : Nat`, que introduce un objeto, con `ih : …`, que aporta una prueba.

## 3. Predice el efecto de cada táctica

Antes de ejecutar una línea, escribe qué esperas ver después. Compáralo con el Infoview y explica cualquier diferencia.

| Táctica | Qué debes buscar al leerla |
| :--- | :--- |
| `intro h` | Una premisa o variable pasa de la meta al contexto. |
| `exact h` | El tipo de h coincide con la meta y la cierra. |
| `apply f` | La conclusión de f encaja; sus premisas pasan a ser nuevas metas. |
| `rw [h]` | Una igualdad sustituye una subexpresión; con `← h`, cambia la dirección. |
| `rfl` | Los dos lados coinciden por reducción definicional. |
| `simp` | Reescribe usando reglas de simplificación; inspecciona cuáles necesita la prueba. |
| `cases h` | Divide la prueba según los constructores posibles, sin dar una hipótesis inductiva. |
| `induction n` | Abre casos y proporciona hipótesis inductivas para las partes recursivas. |

Ejemplo mínimo de lectura de contexto:

```lean
example (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro h                       -- Ahora sabemos h : P ∧ Q.
  constructor                   -- Quedan dos metas: Q y P.
  · exact h.right               -- Usamos la parte Q de h.
  · exact h.left                -- Usamos la parte P de h.
```

En VS Code, mueve el cursor línea a línea. También puedes insertar temporalmente `trace_state` en una copia de la prueba; es la técnica usada para capturar los estados del laboratorio.

## 4. Distingue cálculo, reescritura y aplicación

Las tres operaciones pueden cerrar metas, pero explican pasos diferentes:

```lean
-- Cálculo por definición de suma de naturales.
example (n : Nat) : n + 0 = n := by
  rfl

-- Sustitución mediante una igualdad que recibimos como hipótesis.
example (a b : Nat) (h : a = b) : a + 1 = b + 1 := by
  rw [h]

-- Reutilización de un resultado ya demostrado.
example (a b : Nat) : a + b = b + a := by
  exact Nat.add_comm a b
```

Si una expresión no se reduce a la otra por definición, busca qué propiedad matemática falta. No concluyas que una igualdad es «obvia» sin identificar esa propiedad.

## 5. Lee hacia atrás para elegir y hacia delante para comprobar

**Hacia atrás:** mira la conclusión y busca un lema que la produzca. Si `hqr : Q → R` y tu meta es R, `apply hqr` cambia la tarea a demostrar Q.

**Hacia delante:** toma lo que ya sabes y deduce resultados intermedios con `have`.

```lean
example (P Q R : Prop) (hp : P) (hpq : P → Q) (hqr : Q → R) : R := by
  have hq : Q := hpq hp
  exact hqr hq

example (P Q R : Prop) (hp : P) (hpq : P → Q) (hqr : Q → R) : R := by
  apply hqr
  apply hpq
  exact hp
```

Ambas pruebas construyen el mismo encadenamiento lógico. Elige la dirección que haga visible el próximo paso.

## 6. Desmonta la inducción en tres frases

Para [la suma de impares](SumaImpares.lean):

1. **Caso base:** la suma vacía es cero y cero al cuadrado es cero.
2. **Hipótesis:** para un k arbitrario, supongo que `sumaImpares k = k * k`.
3. **Paso:** añado `2 * k + 1` a ambos lados y uso el lema algebraico para obtener el caso k + 1.

No confundas «he comprobado n = 0, 1, 2» con una inducción. El paso sucesor debe funcionar para cualquier k.

Si la hipótesis no sirve para la llamada recursiva, comprueba si otra variable cambió. En pruebas con acumuladores puede ser necesario generalizarla antes de la inducción. El [módulo M81](../LeanTT/M81_ProofAnatomyAndAIScaffolding.lean) desarrolla este problema con `fastRev`.

## 7. Lee calc como una cadena de obligaciones

En cada salto pregunta: «¿por qué son iguales estas dos expresiones?». En el ejemplo visual:

| Salto | Justificación |
| :--- | :--- |
| Suma siguiente → suma anterior más impar | Definición recursiva; `rfl`. |
| Suma anterior → cuadrado anterior | Hipótesis inductiva; `rw [ih]`. |
| Cuadrado anterior más impar → cuadrado siguiente | Lema algebraico; `exact paso_cuadrado k`. |

El guion bajo `_` en la siguiente línea de `calc` representa la expresión del lado derecho de la línea anterior. No es una nueva hipótesis ni un valor arbitrario.

## 8. Consulta firmas antes de abrir pruebas largas

Usa `#check` para conocer qué pide y qué devuelve un lema, e «ir a la definición» para ver sus detalles. `#print` muestra una declaración y `#print axioms` enumera sus dependencias axiomáticas.

```lean
#check Nat.add_comm
#print Nat.add_comm
#print axioms Nat.add_comm
```

Cuando leas una demostración que usa un lema, entiende primero su enunciado y cómo se instancia. Después decide si necesitas estudiar también su demostración. La ausencia de `sorry` no convierte un modelo simplificado en una teoría más amplia: lee sus [hipótesis y alcance](../docs/alcance_modelos.md).

## 9. Practica recordando, no copiando

1. Lee una prueba corta una vez.
2. Ocúltala y escribe una explicación en lenguaje natural.
3. Reconstrúyela en una plantilla de [práctica](../practica/README.md).
4. Si te bloqueas, anota la meta y qué dato te falta antes de consultar una pista.
5. Repite el ejercicio más tarde cambiando nombres o el orden de las hipótesis.

**Reto:** con `h : P ∧ (Q ∧ R)`, demuestra R. Antes de escribir código, identifica qué proyección debes usar dos veces.

<details>
<summary>Ver una solución explicada</summary>

Primero extraemos `Q ∧ R` con `h.right`; después extraemos R con otra proyección derecha.

```lean
example (P Q R : Prop) (h : P ∧ (Q ∧ R)) : R := by
  exact h.right.right
```

</details>

Has entendido una prueba cuando puedes explicar su enunciado, predecir sus metas intermedias y reconstruir sus pasos esenciales sin consultar el cuerpo original.
