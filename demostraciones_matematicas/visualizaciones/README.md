# Visualizaciones de demostraciones

[Abrir el laboratorio](index.html ':ignore :target=_self') · [Guía de técnicas de lectura](../tecnicas_para_entender_pruebas.md) · [Volver a demostraciones](../README.md)

## Qué incluye

| Vista | Qué permite hacer |
| :--- | :--- |
| Geometría | Elegir n entre 0 y 12, ocultar o añadir la siguiente capa impar y relacionar el recuento de celdas con la identidad algebraica. |
| Recorrido de la prueba | Seleccionar siete pasos, leer las metas reales capturadas por Lean y consultar la táctica, explicación y técnica de lectura de cada uno. |
| Dependencias | Relacionar la definición, el lema algebraico y el principio de inducción con el teorema. |
| Técnicas y comprensión | Practicar lectura de contexto, predicción de metas e inducción con preguntas y respuestas explicadas. |

El dibujo muestra ejemplos finitos. La prueba general se verifica con Lean. Los estados del lector son capturas estáticas; no simulan una sesión de Infoview ni verifican código escrito por el visitante.

## Abrirlo

Abre `index.html` de esta carpeta en un navegador: no requiere conexión, paquetes JavaScript ni un servidor para mostrar el laboratorio. Los enlaces al resto del curso abren el portal Docsify, que sí utiliza bibliotecas externas.

La web del repositorio publica esta carpeta completa mediante el flujo de GitHub Pages existente. El enlace desde Docsify utiliza `:ignore` para abrir la página HTML directamente.

## De dónde salen los estados

[SumaImparesTraza.lean](../SumaImparesTraza.lean) reconstruye el teorema importando su definición y lema originales. Cada `trace_state` tiene un marcador `@paso`. El generador compila ese archivo, exige que no haya errores ni avisos y extrae sus estados mediante la salida JSON de Lean.

Desde la raíz del repositorio:

```bash
lake build
python3 scripts/update_proof_visualizations.py
python3 scripts/update_proof_visualizations.py --check
node scripts/check_proof_visualizations.cjs
```

`datos.js` guarda los estados, el código original, una huella de su contenido y las explicaciones. Se carga como archivo JavaScript para que el laboratorio también funcione al abrirlo localmente. La comprobación de CI regenera los estados y detecta si el archivo ha quedado desactualizado.

## Añadir otra demostración

1. Escribe su archivo `.lean` y verifica el enunciado.
2. Prepara una reconstrucción con `trace_state` en los puntos que ayudan a leerla.
3. Añade un generador de datos con una clave estable por paso, sus estados y explicaciones; usa el generador actual como referencia.
4. Reutiliza el lector por pasos y las tarjetas de técnicas. Implementa un modelo geométrico específico si el resultado lo admite: la geometría actual corresponde a la suma de impares.
5. Comprueba los estados contra Lean, la correspondencia del dibujo con el modelo y los controles en un navegador.

El primer laboratorio contiene una sola demostración. El lector está separado del modelo geométrico para facilitar la incorporación de otras pruebas.
