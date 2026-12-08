# Puente práctico a Mathlib

Este proyecto independiente enseña a importar una biblioteca, reutilizar sus estructuras y buscar lemas. Usa Lean 4.36.0 y fija Mathlib al commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` de la versión `v4.36.0`, para que la configuración sea reproducible.

Las dependencias están fijadas también en `lake-manifest.json`: no hace falta ejecutar `lake update` para compilar. Para ahorrar disco, descarga solo la caché de `Mathlib.Tactic.Ring` y sus dependencias, como en los comandos siguientes. Tras la verificación puedes eliminar esta carpeta `.lake/`; las fuentes del ejemplo y el manifiesto se conservan.

La primera preparación necesita conexión y espacio para las dependencias y su caché. El curso principal sigue compilándose sin Mathlib.

## Preparar y comprobar

Desde la raíz del repositorio:

```bash
cd ejemplos_mathlib
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake exe cache get Mathlib.Tactic.Ring
lake build
```

Abre esta subcarpeta como proyecto en VS Code. El archivo [Binomio.lean](PuenteMathlib/Binomio.lean) importa `Mathlib.Tactic.Ring`; por eso se ejecuta en este proyecto y no como bloque independiente en el Playground básico.

## Qué aprender

1. **Reutilizar una estructura.** `{R : Type*} [CommRing R]` expresa que `R` es cualquier anillo conmutativo. No es necesario reconstruir su suma, producto ni leyes.
2. **Encontrar un lema.** Escribe `#check add_comm` o `#check pow_two`, observa la firma y usa «ir a la definición» para ver dónde se declara. También puedes buscar por forma del tipo en [Loogle](https://loogle.lean-lang.org/) y consultar la [documentación de Mathlib](https://leanprover-community.github.io/mathlib4_docs/). Comprueba siempre el resultado en la versión local.
3. **Aplicarlo.** `intercambiar_suma` usa `add_comm` y `cuadrado_como_producto` reescribe con `pow_two`.
4. **Automatizar el álgebra.** `cuadrado_suma` usa `ring`, después de haber identificado la estructura y el enunciado correcto.

## Práctica

En una copia del archivo, demuestra $(a-b)^2=a^2-2ab+b^2$ con `ring`. Después escribe una prueba de `a + 0 = a` reutilizando un lema de la biblioteca. Has completado el puente cuando puedes explicar de dónde vienen tanto las operaciones como los lemas y las tácticas.
