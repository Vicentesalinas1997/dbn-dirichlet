# Reejecuciones de referencia: 28 de octubre de 2026

Se volvieron a ejecutar los dos casos que cubre el flujo integrado mantenido,
en serie y con carpetas nuevas. El driver reutilizó las mallas PARI/GP
existentes, recalculó las cantidades intervalares y verificó la composición
de dominios de `m = 7`. No se hizo una búsqueda nueva de parámetros ni se
repitió PARI/GP.

## Comandos

Desde la raíz del repositorio:

```sh
.venv/bin/python scripts/run_integrated_case.py --case m4 --run-name m004_numeric_pilot_20261028
.venv/bin/python scripts/run_integrated_case.py --case m7 --run-name m007_numeric_pilot_20261028
```

Los estados finales de ambas ejecuciones son `passed_numerical_regions`.
La precisión efectiva registrada es de 256 bits para las dos partes del
verificador. En esta máquina, los tiempos totales fueron aproximadamente
146 segundos para `m = 4` y 134 segundos para `m = 7`.

## Resultados recalculados

| Caso | Par `(t0, y0)` | Cota `t0 + y0^2/2` | Bloques finitos | Margen región (a) | Margen inferior (b) | Margen (c) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `m = 4, d = -4` | `(5031/20000, 13/100)` | `13/50 = 0.26` | 66 | 0.0772214739165268 | 0.00124755165822603 | 0.0629643556910473 |
| `m = 7, d = -7` | `(6743/25000, 3/20)` | `28097/100000 = 0.28097` | 53 | 0.123669581809625 | 0.0000247041061533 | 0.0498886773765650 |

Los márgenes se leen de los certificados combinados y son positivos. La
ejecución de `m = 7` incluye la revisión del lado izquierdo completo y la
composición del certificado padre. Los dos informes también registran los
caps `D = 1` y `D = 3/4`; la conclusión para `D = 3/4` conserva la hipótesis
global de franja inicial del artículo.

## Comparación con las ejecuciones guardadas

Se compararon los campos numéricos y de alcance de los certificados nuevos
con los informes guardados del 17 de octubre: [m4](../../runs/m004_integrated_20261017/combined_certificate.json)
y [m7](../../runs/m007_integrated_20261017/combined_certificate.json). Coinciden
exactamente como cadenas serializadas: parámetros, valores de `q`, número de
bloques, márgenes, caps, estados, alcances y precisión. El JSON completo no
es idéntico porque los manifiestos, hashes y tiempos corresponden a las
nuevas carpetas.

## Archivos de salida

- [Certificado recalculado de m4](../../runs/m004_numeric_pilot_20261028/combined_certificate.json),
  [manifiesto](../../runs/m004_numeric_pilot_20261028/producer_manifest.json)
  y [estado](../../runs/m004_numeric_pilot_20261028/run_state.json).
- [Certificado recalculado de m7](../../runs/m007_numeric_pilot_20261028/combined_certificate.json),
  [manifiesto](../../runs/m007_numeric_pilot_20261028/producer_manifest.json)
  y [estado](../../runs/m007_numeric_pilot_20261028/run_state.json).

Esta reejecución respalda solo estos dos casos integrados. No reproduce las
otras filas de `audit/cases.csv`, no valida de nuevo la demostración analítica
ni demuestra la hipótesis global de franja inicial.
