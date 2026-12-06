# Práctica independiente

Aquí están las versiones **sin respuestas** de los talleres. Hay 12 retos iniciales en E00 y 28 declaraciones por completar en E01–E06. Los archivos de `LeanTT/Exercises/` siguen disponibles como ejemplos resueltos.

## Cómo trabajar

1. Ejecuta `lake build` desde la raíz para preparar los módulos importados.
2. Abre una plantilla en VS Code y sustituye cada `sorry` por tu prueba o definición.
3. Observa el Infoview antes y después de cada táctica. Anota por qué ese paso acerca la meta.
4. Comprueba el archivo con `lake env lean -DwarningAsError=true practica/E00_Fundamentos.lean`, cambiando el nombre según el taller. Al terminar no debe quedar ningún aviso de `sorry`.

La compilación de la biblioteca no importa estas plantillas: sus huecos son deliberados. Completar los ejercicios no exige modificar las soluciones.

| Taller | Plantilla | Solucionario |
| :--- | :--- | :--- |
| E00: lógica, igualdad e inducción | [E00](E00_Fundamentos.lean) | [S00](../LeanTT/Solutions/S00_Fundamentos.lean) |
| E01: funciones y lógica | [E01](E01_WorkoutLambdaAndLogic.lean) | [S01](../LeanTT/Solutions/S01_WorkoutLambdaAndLogic.lean) |
| E02: vectores e índices | [E02](E02_WorkoutInductiveFamiliesAndEquality.lean) | [S02](../LeanTT/Solutions/S02_WorkoutInductiveFamiliesAndEquality.lean) |
| E03: verificación y criptografía | [E03](E03_WorkoutVerificationAndCryptography.lean) | [S03](../LeanTT/Solutions/S03_WorkoutVerificationAndCryptography.lean) |
| E04: CPS, LTL, FRI y programas | [E04](E04_WorkoutCompilersSTARKsAndGames.lean) | [S04](../LeanTT/Solutions/S04_WorkoutCompilersSTARKsAndGames.lean) |
| E05: QTT, LWE, ReLU y hardware | [E05](E05_WorkoutQTTPostQuantumAndHardware.lean) | [S05](../LeanTT/Solutions/S05_WorkoutQTTPostQuantumAndHardware.lean) |
| E06: física y operadores cuánticos | [E06](E06_WorkoutPhysicsAndQuantumMechanics.lean) | [S06](../LeanTT/Solutions/S06_WorkoutPhysicsAndQuantumMechanics.lean) |

## Pistas progresivas

Lee primero la pista conceptual. La segunda pista menciona herramientas concretas, pero deja la construcción de la prueba a tu cargo.

| Retos | Pista 1: idea | Pista 2: herramientas |
| :--- | :--- | :--- |
| E00: identidad, constante, composición | Introduce las premisas; busca qué función produce la conclusión. | `intro`, `exact`, `apply`; composición requiere un resultado intermedio. |
| E00: conjunción y disyunción | Descompón lo que tienes y construye lo que pide la meta. | `rcases`, `constructor`, `left`, `right`; una disyunción requiere dos casos. |
| E00: contradicción y testigo | Una negación consume una prueba; un existencial necesita un valor y su propiedad. | `¬P` significa `P → False`; para el testigo usa `⟨valor, prueba⟩`. |
| E00: igualdad | Decide si necesitas sustituir una hipótesis o calcular una definición. | `rw [h]` frente a `rfl`. |
| E00: inducción | Resuelve cero o lista vacía; identifica qué expresión describe la hipótesis inductiva. | `induction`; `Nat.add_succ`, `List.map_cons` y `List.length_cons`. |
| E01: 1–2 | Da nombres a la función y a los argumentos; dos inversiones recuperan el orden. | `fun`; comprueba si la igualdad se reduce por definición. |
| E01: 3–5 | Divide el bicondicional; extrae la propiedad del subtipo; separa lógica de aritmética. | `constructor`, `rcases`; `.property`; `omega` o inducción. |
| E02: 1–3 | Un vector de longitud sucesora solo tiene constructor `cons`. | Patrones `.cons`; `cases` para reconstruir el vector. |
| E02: 4–5 | Define el mapeo por constructores; después recorre la estructura mediante inducción. | `.nil`, `.cons`, llamada recursiva; `simp` con la definición y la hipótesis inductiva. |
| E03: 1–2 | Una restricción booleana da dos valores posibles por entrada. | Reescribe con `bitConstraint_iff` y separa casos. |
| E03: 3–4 | Reutiliza el lema de suma de polinomios; sustituye el desafío nulo. | `evalHorner_addPoly`, `simp`; despliega `verifySigma`, usa `rw [hc]`. |
| E04: 1–2 | Despliega la evaluación; intercambia dos cuantificaciones y la conjunción. | `simp [runCPS]`; `constructor`, funciones sobre el índice de la traza. |
| E04: 3–4 | Desarrolla el polinomio y sus signos; transforma la terna de Hoare en una precondición. | `Int.neg_mul_neg`, `Int.mul_neg`, `Int.add_mul`; `hoareTriple_iff_imp_wp`. |
| E05: 1–2 | Induce sobre el contexto; aplica el teorema general de descifrado. | `cases` sobre la multiplicidad; `lwe_decrypt_correct` y sus cotas. |
| E05: 3–4 | Usa el signo de la entrada; agota los valores de los cables. | Despliega `relu`, `split`; `cases` sobre cada booleano. |
| E06: 1–2 | Calcula las dimensiones; comprueba que las dos diferencias de posición son la misma velocidad. | `decide`; despliega `SatisfiesDEL` y `freeParticle`, reescribe las diferencias. |
| E06: 3–5 | Reutiliza la preservación del cono de luz; los operadores restantes tienen finitos casos. | `boostX_preserves_lightcone`; `decide`; `cases` sobre signo y etiqueta de Pauli. |

## Criterio de finalización

Una plantilla está terminada cuando compila sin huecos y puedes explicar sus pruebas. Repite al día siguiente un ejercicio sin consultar tu solución. Si una prueba usa un resultado previo, comprueba también que ese resultado no conserve un hueco.
