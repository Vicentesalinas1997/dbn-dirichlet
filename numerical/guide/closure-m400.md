# Cierre de la reproducción numérica hasta m = 400

Propuesta del 2 de noviembre de 2026. Alcance: los resultados del artículo
para caracteres reales primitivos con `3 <= m <= 400`, donde `m = |d|`
y `d` es un discriminante fundamental. No amplía las cotas del artículo.

## Estado comprobado hoy

Se volvió a ejecutar `scripts/check_m040_numeric_pilot.py`: pasaron los
controles de las 26 ejecuciones guardadas, entradas congeladas, certificados,
huellas, parámetros exactos y 78 solapamientos de márgenes. Este comando
solo lee evidencia guardada: hoy no se reevaluaron funciones L con Arb.

El inventario de toda la tabla se generó con
`scripts/inventory_m400_reproduction.py`, que solo usa aritmética racional
y presencia de archivos. Sus salidas son:

- [242 casos base D=1](../manifests/m400_inventory_20261102/reference_D1.csv).
- [14 variantes de parámetros](../manifests/m400_inventory_20261102/distinct_D34_parameters.csv).
- [Conteos, fuentes y límites del inventario](../manifests/m400_inventory_20261102/summary.json).

Los CSV registran rutas del archivo local. Su presencia en GitHub no implica
que todas esas entradas, mallas y salidas ya estén distribuidas en el remoto.
Esta carpeta sigue siendo un índice y un plan, no el paquete autónomo de
reproducción completa.

| Conjunto | Total | Evidencia fresca ya guardada | Pendiente de reevaluar |
| --- | ---: | ---: | ---: |
| Casos base D=1 | 242 | 26 del piloto | 216 |
| Variantes retenidas para D=3/4 con parámetros diferentes | 14 | 0 en este piloto | 14 |
| Grupos distintos de parámetros | 256 | 26 | 230 |

Un grupo no es necesariamente un único comando: una verificación por
composición puede necesitar un padre y una restricción, además de las
regiones finales. El caso `d=-7`, ya reevaluado, tiene precisamente esa ruta.
El inventario encuentra sus entradas a través del plan del piloto; las
mallas no están junto a su configuración final y no se declaran perdidas.

### Por qué hay 14 variantes y 13 mejoras adicionales

Los pares de referencia D=1 mejoran `9/32` para 136 caracteres. La selección
específica de D=3/4 contiene 149 mejoras: 135 repiten los parámetros de D=1,
y 14 usan otros parámetros. Trece de esas variantes consiguen una mejora
sobre `9/32` que el par de referencia no daba. La restante es `d=-111`:
su referencia ya da `341/1250 = 0.2728`, y la selección específica mejora a
`1363/5000 = 0.2726`. No aumenta el conteo de caracteres que mejoran la franja.

La variante de `d=-111` está registrada bajo un cap de origen `5/6`.
Reproducirla exige comprobar la restricción a `3/4` o verificar directamente
el dominio final con esos mismos parámetros; no basta cambiar la etiqueta D.
El resto de las variantes tiene discriminantes
`145, 161, 185, 205, -215, -235, 265, -295, 305, -335, -355, 365, -395`.

Las otras 93 selecciones de D=3/4 conservan la cota analítica de franja.
No requieren 93 verificaciones numéricas sin candidato. Las conclusiones
para este cap mantienen la hipótesis global de franja inicial del manuscrito.

## Secuencia propuesta

### 1. Congelar las entradas y preparar el ejecutor de m <= 400

La referencia matemática de este plan es la fuente identificada por el autor
en `manuscript/submission.json`, conservada en
`audit/submitted_version_20261022/source.txt`. Su huella aparece en el
inventario. Antes de cerrar el paquete para revista se cotejará con la fuente
que efectivamente se envíe; este inventario no afirma identidad byte a byte
con el paquete de arXiv.

Preparar un ejecutor general nuevo que reciba un manifiesto y un caso
explícitos; el ejecutor del piloto no está generalizado hoy. Mantener el
piloto y sus manifiestos históricos sin convertirlos en un estado mutable
para toda la tabla. La nueva ejecución debe:

1. Guardar las fracciones exactas `t0`, `y0`, `lambda_pair`, `q` y el decimal
   exacto de X, junto con `(m,d)`, cap de origen, cap de destino, M y M1.
2. Copiar y congelar las entradas, fuentes y dependencias efectivas en un
   directorio nuevo por grupo. Registrar versiones y 256 bits de precisión
   efectiva en ambos verificadores, no solo una precisión solicitada.
3. Reevaluar región (a), lado izquierdo, bloques de (b), cola de (c) y la
   composición/inclusión de sus dominios. Conservar las mallas guardadas
   como subdivisiones; descartar sus valores muestreados como evidencia.
4. Rechazar intervalos inconclusos, coberturas incompletas y componentes con
   salida fallida. Guardar el fallo y el motivo; una nueva subdivisión o
   reparación exige una nueva ejecución identificada.
5. Persistir el estado terminal después de escribir el certificado y sus
   huellas, y poder continuar un lote sin sobrescribir resultados.

No hace falta repetir la búsqueda heurística para reproducir las cotas
retenidas. La regeneración de mallas PARI/GP es una comprobación adicional
de portabilidad y procedencia; no debe confundirse con la nueva reevaluación
intervalar de unas subdivisiones ya preservadas.

### 2. Probar primero ocho grupos representativos

Antes de lanzar toda la campaña, ejecutar los cinco caracteres siguientes,
con ocho grupos de parámetros en total:

| Carácter | Grupos | Qué resuelve |
| --- | ---: | --- |
| d=60 | referencia D=1 | La menor cota de la tabla y una cola larga. |
| d=-111 | referencia y variante | La variante que mejora una cota ya admisible; cap padre 5/6. |
| d=-331 | referencia D=1 | Un caso que alcanza el máximo uniforme `953/3200`. |
| d=365 | referencia y variante | Pares diferentes para los dos caps. |
| d=-395 | referencia y variante | Caso registrado con M=3988; evita fijar M=3989 en el ejecutor. |

Registrar tiempos, número de celdas/bloques y memoria de cada etapa para
estimar el coste restante. Los tiempos del piloto no bastan para prometer
la duración de las colas grandes ni de las nuevas rutas.

### 3. Completar los lotes sin repetir lo ya aceptado

Una vez que esos grupos pasen, integrarlos en los lotes correspondientes:

| Conductores | Bases D=1 pendientes | Variantes | Total antes de descontar los ocho grupos |
| --- | ---: | ---: | ---: |
| 41--100 | 35 | 0 | 35 |
| 101--200 | 61 | 4 | 65 |
| 201--300 | 62 | 5 | 67 |
| 301--400 | 58 | 5 | 63 |
| Total | 216 | 14 | 230 |

Correr inicialmente un caso a la vez, como en el piloto. Separar los
certificados finales elegidos de intentos fallidos o superados, conservando
estos últimos en el archivo local. No convertir una ausencia de registro
en un éxito ni un cribado sin candidato en una imposibilidad matemática.

### 4. Cerrar las dos comparaciones de D=3/4

Para el apéndice que repite los pares D=1, comprobar las 136 restricciones
admisibles y registrar que en los otros 106 casos la cota de franja es más
fuerte que ese par de referencia. Para la selección específica, enlazar las
135 reutilizaciones, las 14 variantes y las 93 cotas de franja.

Comprobar `q < 9/16` con fracciones exactas es necesario para reutilizar un
par, pero no sustituye las inclusiones completas de los tres dominios,
la identidad de X y de los parámetros, ni la composición de certificados.
El informe debe distinguir estos enlaces de una corrida intervalar nueva.

## Cuándo podremos decir que la reproducción hasta 400 está cerrada

- Los 242 caracteres coinciden con la enumeración de discriminantes
  fundamentales y tienen su verificación D=1 enlazada y aprobada.
- Los 14 grupos distintos están reevaluados o enlazados a una nueva
  verificación de un dominio padre con restricción comprobada.
- Las regiones, fronteras, truncaciones y colas cubren el dominio afirmado,
  sin huecos al cambiar M o al unir bloques.
- Las 484 filas del apéndice se regeneran desde parámetros exactos;
  se verifican los redondeos y el máximo `953/3200`.
- El resumen D=3/4 se reconstruye como `135 + 14 + 93 = 242`, con
  `149 = 136 + 13` mejoras sobre la franja. Se conserva la hipótesis global.
- Cada certificado identifica entradas, fuentes, entorno, precisión,
  cobertura y márgenes intervalares decididos. Las discrepancias se resuelven
  explícitamente, sin exigir igualdad byte a byte de todos los intervalos.
  El solapamiento con resultados antiguos es un diagnóstico adicional,
  no el criterio matemático de aceptación de una nueva ejecución.
- Una copia limpia, fuera del archivo de trabajo, puede ejecutar los
  comandos documentados sin rutas del ordenador del autor. Se comprueban
  primero los casos representativos y después toda la campaña.

La reproducción numérica no verifica de nuevo Platt, no demuestra la
hipótesis D=3/4 y no reemplaza la revisión de las estimaciones analíticas.

## Paquete final para el revisor

Preparar un directorio de distribución con un README de comandos, mapa de
código, entorno fijado, casos exactos y subdivisiones, fuentes necesarias,
certificados elegidos, resumen de cobertura y registro de las comprobaciones.
Los programas de búsqueda y las figuras ilustrativas deben figurar aparte
como opcionales. Un revisor que solo quiera verificar las cotas no debe
necesitar reproducir la búsqueda ni leer los intentos superados.

La estructura de distribución se fijará al preparar el ejecutor, manteniendo
el código de desarrollo y el archivo histórico en sus rutas actuales. Medir
el tamaño antes de decidir entre archivos del repositorio y un archivo de
release. Publicar una versión identificable y comprobarla desde un checkout
limpio; no borrar resultados ni reescribir el historial para conseguir una
presentación ordenada.

El manuscrito no cambia por organizar o reevaluar. Solo una discrepancia real
en parámetros, cobertura, desigualdades o afirmaciones justificaría corregir
su texto o tablas. Una nota de disponibilidad de código podrá apuntar al
paquete que finalmente se compruebe.

## Primer paso recomendado

Preparar el manifiesto de ejecución y el ejecutor general, y resolver los
ocho grupos representativos antes del lote completo. Este documento es el
plan de esa campaña; no anuncia que los 230 grupos hayan sido ejecutados.
