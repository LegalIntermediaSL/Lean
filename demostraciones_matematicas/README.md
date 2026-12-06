# Demostraciones matemáticas con Lean

Cada ejemplo de esta carpeta reúne un enunciado matemático, una explicación de la estrategia y un archivo `.lean` que verifica la prueba. Empieza después de aprender `rw`, `calc` e `induction` en la [ruta inicial](../docs/ruta_inicial.md).

## Ver y entender las demostraciones

- [Abrir el laboratorio visual interactivo](visualizaciones/index.html ':ignore :target=_self'): construye cuadrados con capas impares, recorre los estados de Lean y comprueba tu comprensión.
- [Técnicas para entender pruebas de Lean](tecnicas_para_entender_pruebas.md): traducción de enunciados, contexto y meta, lectura de tácticas, inducción y uso de lemas.
- [Cómo mantener las visualizaciones](visualizaciones/README.md): estructura del visualizador y regeneración de los estados.

El laboratorio funciona sin instalar bibliotecas y puede abrirse directamente desde su archivo HTML o desde la web del curso. Los estados mostrados se capturan de [una reconstrucción verificable de la prueba](SumaImparesTraza.lean); la página no ejecuta Lean en vivo.

## Ejemplo 01: la suma de impares es un cuadrado

**Enunciado.** Para todo número natural $n$:

$$\sum_{k=0}^{n-1}(2k+1)=n^2.$$

La suma vacía vale cero. Por ejemplo, para $n=5$: $1+3+5+7+9=25=5^2$.

**Archivo:** [SumaImpares.lean](SumaImpares.lean). Es independiente de Mathlib y de los módulos del curso; se puede copiar completo al Playground.

## De la idea matemática a la prueba

1. **Definir la suma.** `sumaImpares 0 = 0` y `sumaImpares (n + 1) = sumaImpares n + (2 * n + 1)`. Esta definición también cubre $n=0$, sin restas en los naturales.
2. **Aislar el álgebra.** El lema `paso_cuadrado` demuestra $n^2+(2n+1)=(n+1)^2$ mediante distributividad y aritmética lineal. `omega` resuelve los reordenamientos lineales; las multiplicaciones variables se desarrollan con lemas explícitos.
3. **Caso base.** Para cero, ambos lados se reducen a cero y `rfl` cierra la meta.
4. **Paso inductivo.** La hipótesis `ih` dice `sumaImpares k = k * k`. Desplegamos el siguiente paso de la suma, reescribimos con `ih` y aplicamos `paso_cuadrado k`.

El teorema `sumaImpares_eq_cuadrado` prueba el resultado para **todos** los naturales. `#eval sumaImpares 5` solo calcula un caso concreto; no sustituye al teorema.

## Ejecutarlo

Desde la raíz del repositorio:

```bash
lake build
lake env lean demostraciones_matematicas/SumaImpares.lean
```

También puedes abrir el archivo en VS Code y recorrer la prueba con el Lean Infoview. La carpeta está incluida en la compilación habitual y en la publicación web.

## Práctica posterior

Sin mirar la prueba, vuelve a demostrar el teorema usando solo la definición y el lema algebraico. Después intenta deducir que `sumaImpares (n + 1) > sumaImpares n`. Has entendido el ejemplo cuando puedes explicar qué afirma `ih` y por qué cambia de `k` a `k + 1`.
