# Revisión del paquete de registros hasta `m = 400`

Fecha: 3 de noviembre de 2026.

## Archivo

El paquete `m400_reviewer_bundle_20261103.tar.zst` contiene los resultados
seleccionados de 256 grupos: 242 pares de referencia `D=1` y 14 variantes
`D=3/4`. Incluye 256 directorios de caso, 10 715 archivos de caso y sus
entradas, fuentes congeladas y metadatos. Los archivos de caso suman
1113.90 MiB sin comprimir. El archivo pesa 358 293 418 bytes (341.70 MiB).

SHA-256:

```text
b9366aa8de76df96acf5ec112378f336fa4a986ef6e300d21d3326732b88ded3
```

El checksum también está en el archivo lateral
`m400_reviewer_bundle_20261103.tar.zst.sha256`. El paquete se conserva fuera
del historial Git; el procedimiento para obtenerlo y extraerlo está en
[`../guide/reviewer-bundle-m400.md`](../guide/reviewer-bundle-m400.md).

## Material en GitHub

El commit privado
[`5677c9e`](https://github.com/Vicentesalinas1997/dbn-dirichlet-private/commit/5677c9e3867ff0a8ae3d8b6a8035be83e1349e91)
añade el checker del piloto, el constructor del paquete, las instrucciones
actualizadas y los 24 certificados históricos `D=1` que faltaban. Los otros
dos certificados requeridos ya estaban en el repositorio. Así quedan
disponibles los 26 certificados que el checker `m <= 40` compara con las
reevaluaciones frescas.

Se compararon los SHA de Git locales con los blobs remotos para 40 archivos:
los 33 archivos añadidos o actualizados en el commit y siete dependencias que
ya estaban publicadas. Ese commit se publicó en la rama `main`; el repositorio
sigue privado.

## Comprobaciones ejecutadas

- El SHA-256 del archivo coincide con su sidecar y `zstd -t` lo leyó sin error.
- Se extrajo el paquete en un directorio temporal vacío. Para formar el árbol
  de revisión se añadieron el checker, sus tablas y los 26 certificados
  históricos; los SHA de esas fuentes coinciden con los blobs del commit
  remoto indicado arriba.
- Con Python 3.12.14 y `python-flint` 0.9.0, pasaron los siete comandos de la
  guía: el checker `m <= 40` validó 26 grupos, 78 solapamientos de márgenes y
  las rutas de cap; los seis controles generales pasaron 12, 22, 8, 63, 67 y
  58 grupos, respectivamente. En total, los registros de los 256 grupos
  pasaron el control de solo lectura.

Estos controles leen certificados y registros guardados, y comprueban hashes,
parámetros, precisión, márgenes y cobertura. No vuelven a ejecutar Arb ni
constituyen una segunda evaluación intervalar.

## Alcance que queda fuera

El paquete no regenera las mallas PARI/GP ni repite la búsqueda de parámetros.
Tampoco vuelve a verificar el resultado de Platt, las estimaciones analíticas
del manuscrito ni la hipótesis global de franja inicial necesaria para las
conclusiones con `D=3/4`. El archivo comprimido no se ha subido como un asset
de GitHub Release; debe compartirse por separado junto con su checksum.
