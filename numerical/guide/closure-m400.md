# Cierre de la reproducción numérica hasta m = 400

Actualizado el 3 de noviembre de 2026. Alcance: los resultados del artículo
para caracteres reales primitivos con `3 <= m <= 400`, donde `m = |d|`
y `d` es un discriminante fundamental. No amplía las cotas del artículo.

## Estado de campaña: reevaluación hasta 400 completada

Los 256 grupos numéricos retenidos pasaron una reevaluación intervalar fresca:
242 pares de referencia D=1 y 14 variantes con parámetros diferentes para
D=3/4. No hay grupos pendientes. El [worklist final](../manifests/m400_reproduction_worklist_20261103_complete.csv)
enlaza cada certificado y su SHA-256; el [estado de campaña](../validation/m400_campaign_status_20261103_complete.json)
resume las etapas.

El último lote, 301--400, incluyó 55 grupos D=1 y tres variantes D=3/4.
Los 58 pasaron a 256 bits. El checker de solo lectura validó 58/58; el tiempo
de las etapas fue 7362.045 s, la mediana 123.444 s por grupo, el máximo RSS
muestreado 153.266 MiB y la cobertura 3482 bloques finitos M. El informe
[del lote final](../validation/m400_batch_301_400_20261103.md) contiene los
márgenes mínimos y explica exactamente qué comprueba el checker.

Las 484 filas de comparación de la tabla también se revisaron con aritmética
racional: 136 pares de referencia mejoran 9/32; la selección D=3/4 contiene
149 mejoras, desglosadas en 135 pares con los mismos parámetros, 14 variantes
y 93 casos que conservan la cota de franja. El máximo de referencia es
953/3200. La comprobación confirmó los caps D=3/4 en las 135 reutilizaciones
y en las 14 variantes.

Las ejecuciones reutilizaron las mallas PARI/GP como subdivisiones y no
repitieron ni su generación ni la búsqueda de parámetros. Tampoco verifican de
nuevo Platt, las estimaciones analíticas del manuscrito ni la hipótesis global
de franja inicial que se requiere para las conclusiones con D=3/4.

La reevaluación numérica está cerrada; el paquete distribuible para revisores
no. Los certificados, las entradas y fuentes congeladas están en el checkout
del autor y aún falta comprobar el paquete desde un checkout limpio.

## Inventario y estado de partida antes del lote 41--100

Se volvió a ejecutar `scripts/check_m040_numeric_pilot.py`: pasaron los
controles de las 26 ejecuciones guardadas, entradas congeladas, certificados,
huellas, parámetros exactos y 78 solapamientos de márgenes.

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

| Conjunto | Total | Reevaluaciones intervalares frescas | Pendiente de reevaluar |
| --- | ---: | ---: | ---: |
| Casos base D=1 | 242 | 31 (26 con `m <= 40`, 5 del nuevo piloto) | 211 |
| Variantes retenidas para D=3/4 con parámetros diferentes | 14 | 3 del nuevo piloto | 11 |
| Grupos distintos de parámetros | 256 | 34 | 222 |

El piloto de ocho grupos pasó: cinco pares de referencia y tres variantes,
incluida la restricción 5/6 a 3/4 para `d=-111`. Los certificados y la tabla
de tiempos están en
[`validation/pilot_m400_closure_20261102.md`](../validation/pilot_m400_closure_20261102.md).
El control posterior cotejó los ocho certificados, cap, parámetros, precisión,
márgenes, bloques consecutivos y 161 huellas de entradas. El tiempo acumulado
de los verificadores fue 1035.3 segundos; el directorio ocupa 37 MB. La
memoria residente no se midió en estas ocho ejecuciones. El ejecutor nuevo
[`scripts/run_m400_reproduction.py`](../../scripts/run_m400_reproduction.py)
muestrea RSS en las siguientes.

El preflight de los 222 grupos pendientes comprobó que están las
configuraciones, mallas y registros de subdivisión de borde requeridos. No
ejecutó los verificadores para esos grupos. El worklist de 256 grupos y sus
cuatro lotes pendientes están en
[`manifests/m400_reproduction_worklist_20261102.csv`](../manifests/m400_reproduction_worklist_20261102.csv)
y [`manifests/m400_pending_batches_20261102/`](../manifests/m400_pending_batches_20261102/).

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

El ejecutor general y el worklist están preparados. Mantener el piloto `m <= 40`
y sus manifiestos históricos sin convertirlos en un estado mutable para toda
la tabla. Cada nueva ejecución debe:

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

### 2. Probar primero ocho grupos representativos — completado

Antes de lanzar toda la campaña, ejecutar los cinco caracteres siguientes,
con ocho grupos de parámetros en total:

| Carácter | Grupos | Qué resuelve |
| --- | ---: | --- |
| d=60 | referencia D=1 | La menor cota de la tabla y una cola larga. |
| d=-111 | referencia y variante | La variante que mejora una cota ya admisible; cap padre 5/6. |
| d=-331 | referencia D=1 | Un caso que alcanza el máximo uniforme `953/3200`. |
| d=365 | referencia y variante | Pares diferentes para los dos caps. |
| d=-395 | referencia y variante | Caso registrado con M=3988; evita fijar M=3989 en el ejecutor. |

Los ocho grupos pasaron con precisión efectiva de 256 bits en los informes de
región (a) y regiones (b),(c). La comprobación posterior encontró márgenes
positivos y bloques consecutivos en todos ellos. Se registraron tiempos y
conteos de bloques; la memoria no se midió en esta primera corrida. El
ejecutor actual añade muestreo de memoria para los siguientes lotes. Estos
tiempos no bastan para prometer la duración de toda la cola.

### 3. Reevaluar el lote final — completado

Los 58 grupos de 301--400 pasaron: 55 pares de referencia D=1 y tres variantes
D=3/4. El preflight comprobó las entradas antes de correr, y luego se ejecutaron
los verificadores Arb en serie, con un run-tag nuevo. El checker posterior
pasó 58/58. El informe y los certificados locales están en
[`validation/m400_batch_301_400_20261103.md`](../validation/m400_batch_301_400_20261103.md)
y `runs/m400_closure_pilot_20261103_batch_301_400/`.

### 4. Comparaciones de D=3/4 — comprobación aritmética completada

La tabla de 484 filas se revisó con aritmética exacta. Las 136 referencias que
mejoran 9/32 y las 149 selecciones D=3/4 se desglosan como 135 pares con los
mismos parámetros, 14 variantes y 93 cotas de franja. Se comprobó `q < 9/16`
y el cap `3/4` en los certificados frescos para los 135 casos de reutilización;
las 14 variantes tienen sus certificados directos con ese cap. El resultado
está en [`validation/m400_batch_301_400_20261103.md`](../validation/m400_batch_301_400_20261103.md)
y en [`validation/m400_campaign_status_20261103_complete.json`](../validation/m400_campaign_status_20261103_complete.json).

## Estado de cierre

La reevaluación fresca de todos los grupos tabulados está completa. El worklist
final contiene 256/256 grupos aprobados, y el lote final tiene certificados a
256 bits con parámetros, cobertura, márgenes e inputs enlazados. La aritmética
exacta de las 484 filas y la descomposición `135 + 14 + 93 = 242` también se
comprobaron. Esto cierra el cómputo numérico descrito en las tablas.

La campaña no vuelve a verificar Platt ni demuestra la hipótesis global de
franja D=3/4, y la reevaluación no regenera las mallas ni la búsqueda de
parámetros. El bundle curado permite revisar los registros guardados; eso no
equivale a volver a ejecutar Arb.

## Paquete final para el revisor

El archivo `m400_reviewer_bundle_20261103.tar.zst` contiene los 256 grupos,
las entradas y fuentes congeladas, los certificados seleccionados y los
manifiestos de corrida. Comprimido pesa unos 342 MiB; por ello se distribuye
fuera del historial Git. La guía
[`reviewer-bundle-m400.md`](reviewer-bundle-m400.md) documenta el checksum,
la extracción y los siete controles de solo lectura. El constructor deja
intactos los directorios originales.

El registro de la extracción, los conteos, el SHA-256 y el commit de GitHub
están en
[`../validation/m400_reviewer_bundle_20261103.md`](../validation/m400_reviewer_bundle_20261103.md).

El archivo se generó y se verificó al extraerlo en un directorio temporal.
Los checkers leen los registros guardados, no vuelven a ejecutar Arb. El
paquete se entrega aparte con su sidecar SHA-256; no se presenta como un
Release de GitHub mientras el binario no esté alojado allí.

El manuscrito no cambia por organizar o reevaluar. Solo una discrepancia real
en parámetros, cobertura, desigualdades o afirmaciones justificaría corregir
su texto o tablas. Una nota de disponibilidad de código podrá apuntar al
paquete que finalmente se compruebe.

## Estado de distribución

La reevaluación tabulada y los controles de registros están cerrados. Para
entregar el bundle a un revisor, compartir el archivo comprimido y su checksum
junto con la guía. Si se quiere alojar el binario en GitHub, hace falta subirlo
como Release asset o usar otro almacenamiento; no conviene incorporarlo como
archivo regular al repositorio por su tamaño. No hace falta repetir las
corridas numéricas para completar esta entrega.
