# Verificador integrado de la región (a)

La entrada nueva es `scripts/run_integrated_case.py`. Congela el código y las
entradas en una carpeta nueva, recalcula (a) y el lado izquierdo con los
núcleos revisados, ejecuta el programa conservado de (b),(c), y comprueba la
unión de los resultados. Los programas y certificados históricos no cambian.

## Qué hace cada programa

| Programa o módulo | Tarea |
| --- | --- |
| `scripts/run_integrated_case.py` | Prepara y ejecuta un caso documentado, una etapa a la vez. |
| `scripts/certify_region_a.py` | Entrada independiente para (a), el lado izquierdo, o ambos. |
| `src/verification/geometry.py` | Enumera las franjas y reconstruye sus extremos matemáticos. |
| `src/verification/taylor.py` | Evalúa la suma finita con Acb y comprueba las hipótesis del resto E=50. |
| `src/verification/region_a.py` | Une evaluaciones, números de vueltas, derivadas, interpolación y errores. |
| `src/verification/composition.py` | Comprueba parámetros exactos, inclusiones, bloques y componentes antes de aceptar el resultado conjunto. |
| `scripts/audit_region_a_integration.py` | Pruebas específicas de cobertura, extremos degenerados y rechazo de números de vueltas incorrectos. |

Las fórmulas AB, C y de derivadas se importan de los módulos revisados del
mismo directorio. La región (a) conserva la cota logarítmica de C0. El
programa de (b),(c) sigue siendo la fuente conservada, con su cota
3.33*sqrt(m); no se afirma que esa parte ya haya migrado a módulos nuevos.
Sus valores se vuelven a calcular y su precisión efectiva queda registrada.

## Comandos

Desde la raíz del repositorio, elige nombres de ejecución nuevos:

```sh
.venv/bin/python scripts/run_integrated_case.py --case m4 --run-name m004_integrated_trial02
.venv/bin/python scripts/run_integrated_case.py --case m7 --run-name m007_integrated_trial02
```

Ejecuta un comando y espera su término antes de lanzar el siguiente. Cada
comando usa un proceso numérico a la vez y limita a uno los hilos de las
bibliotecas. Rechaza una carpeta ya existente. No vuelve a ejecutar GP:
reutiliza sus subdivisiones temporales y espaciales, pero no sus valores de
f, sus derivadas, sus errores ni sus números de vueltas.

Para preparar primero las copias sin calcular, añade `--prepare-only`.
Después puedes ejecutar esa preparación añadiendo `--execute-prepared` al
mismo comando. Las huellas de las entradas congeladas deben coincidir y la
ejecución todavía no debe haber comenzado. No hay reanudación automática de
una ejecución interrumpida.

El resultado principal es `combined_certificate.json`; `run_state.json`
registra el estado y los tiempos de las etapas. Un estado
`passed_numerical_regions` corresponde a las verificaciones numéricas y la
inclusión de dominios de ese caso. No significa que se haya revisado toda la
tabla ni todas las entradas analíticas del artículo.

## Cobertura y fronteras

Los nodos interiores impresos por GP se interpretan como racionales exactos.
El primer y último nodo se sustituyen por los extremos que dan las fórmulas
de la franja. Los puntos y las cotas se recalculan en esos extremos. Así, la
cobertura no depende de que un decimal de GP esté cerca de un número
irracional. Los datos impresos de coordenadas iniciales y finales no se usan
como evidencia geométrica.

El rango de M se decide con intervalos y se exige la presencia de todas las
franjas de duración positiva, incluso si son muy cortas. Una decisión que no
pueda separarse con la precisión disponible produce un resultado inconcluso,
no una elección aproximada de entero ni la supresión de una franja. Si una
franja nace o termina dentro del intervalo temporal, se usa la identidad
exacta que hace coincidir sus dos lados verticales en ese extremo. Se evalúa
también el contorno degenerado, que recorre un segmento en ambos sentidos.

El radio espacial usa la derivada global de la franja. El transporte entre
dos tiempos usa ambas derivadas sobre esa celda y la velocidad de los lados
móviles. C usa la menor ordenada de la celda y su tiempo inicial; no se
supone monotonía de C a lo largo de la curva móvil.

## Alcance y limitaciones

La entrada conjunta está preparada para m=4 y para la composición de d=-7.
El verificador separado acepta una configuración explícita y su malla; no
incluye un buscador nuevo de X, t0 o y0. El resto de la tabla sigue teniendo
su auditoría histórica propia y no queda recertificado por estas repeticiones.

Las pruebas de franjas múltiples y de duración 1e-50 son controles de
geometría y del algoritmo. No son una certificación de una nueva función L
con M variable. Un extremo entero no separable se comunica como inconcluso.
La prueba general por franjas y las cotas analíticas siguen siendo
indispensables.

El caso D=3/4 se obtiene aquí por inclusión desde dominios verificados con
D=1, cuando q=y0^2+2t0<9/16. Su conclusión sobre Lambda sigue dependiendo
de la hipótesis global de franja inicial que explica el manuscrito.

No cambian los pares, las tablas, las figuras ni el TeX vigente:
`manuscript/Main_derivatives_interpolation.tex`. La implementación integrada
aplica las reglas de interpolación y extremos que ya describe esa versión.

Las entradas y resultados de estas ejecuciones pertenecen al repositorio
privado. El archivo Overleaf destinado a compartir el manuscrito no los
incluye.

## Repeticiones terminadas el 17 de octubre de 2026

| Caso | t0 | y0 | lambda_pair | Margen (a) | Margen inferior (b) | Margen (c) |
| --- | --- | --- | --- | --- | --- | --- |
| m=4, d=-4 | 5031/20000 | 13/100 | 0.26000 | 0.07722147 | 0.00124755 | 0.06296435 |
| m=7, d=-7 | 6743/25000 | 3/20 | 0.28097 | 0.12366958 | 0.00002470 | 0.04988867 |

Los márgenes de la tabla están redondeados hacia abajo. Las ejecuciones
usaron 256 bits efectivos en todas las etapas. Se verificaron 66 bloques
finitos para m=4 y 53 para d=-7. Los tiempos numéricos sumados fueron
aproximadamente 145 y 134 segundos, respectivamente, en este ordenador.

Los informes principales están en:

- `runs/m004_integrated_20261017/combined_certificate.json`;
- `runs/m007_integrated_20261017/combined_certificate.json`.

Ambos cubren las condiciones numéricas para D=1 y D=3/4 por las inclusiones
registradas. Las condiciones iniciales de franja global y las entradas
analíticas del método mantienen su papel; el programa no las demuestra.
Los controles geométricos adicionales están en
`audit/integration/region_a_20261017/tests.json`. Su informe de comparación
con las repeticiones anteriores es `replays.json` en la misma carpeta.
