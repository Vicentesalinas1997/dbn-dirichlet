# Reutilización entre `D = 1` y `D = 3/4` para `m <= 40`

Las 52 filas de `pilot_m040.csv` son comparaciones de 26 caracteres bajo dos
caps; no representan 52 ejecuciones independientes. Para reducir `D`, la
condición del criterio es

```text
q = y0^2 + 2 t0 = 2 lambda_pair < D^2.
```

Para `D = 3/4`, esto equivale a `lambda_pair < 9/32 = 0.28125`. Si el
certificado de `D = 1` verifica los dominios mayores y se cumple esa
desigualdad estricta, la comprobación se restringe al dominio menor por la
inclusión demostrada en el manuscrito. No hace falta recalcular las regiones
para ese segundo cap. La condición global de franja inicial para `D = 3/4`
sigue siendo una hipótesis externa.

## Resultado del cotejo del piloto

En las 26 filas de `D = 3/4`, 18 comparten exactamente la ruta de certificado
de su fila `D = 1`. Las otras ocho tienen `no_screened_pair`. Para estas ocho
se leyó la configuración exacta de `D = 1` y se calculó `lambda_pair` con
aritmética racional:

| `m` | `d` | `lambda_pair` de `D = 1` | Decimal | Comparación con `9/32` |
| ---: | ---: | ---: | ---: | --- |
| 11 | -11 | `5721/20000` | 0.2860500 | Mayor |
| 13 | 13 | `1439/5000` | 0.2878000 | Mayor |
| 17 | 17 | `23129/80000` | 0.2891125 | Mayor |
| 19 | -19 | `1449/5000` | 0.2898000 | Mayor |
| 23 | -23 | `23241/80000` | 0.2905125 | Mayor |
| 29 | 29 | `233/800` | 0.2912500 | Mayor |
| 31 | -31 | `233/800` | 0.2912500 | Mayor |
| 37 | 37 | `23361/80000` | 0.2920125 | Mayor |

Son precisamente los ocho conductores primos del piloto `m <= 40` para los
que el cribado no retuvo un par de `D = 3/4`. Como cada valor de
`lambda_pair` supera `9/32`, la cota de franja `Lambda_L <= 9/32`, bajo la
hipótesis global correspondiente, es más fuerte que el par de `D = 1`. No
hay motivo para ejecutar un segundo certificado de regiones para estos ocho
casos, salvo que una búsqueda posterior proponga un par distinto que mejore
`9/32`.

Esta comprobación solo evalúa las fracciones exactas y coteja rutas del
índice; no vuelve a ejecutar los intervalos. Las fuentes son
[`audit/cases.csv`](../../audit/cases.csv) y las configuraciones enlazadas
desde [`pilot_m040_provenance.csv`](../manifests/pilot_m040_provenance.csv).
