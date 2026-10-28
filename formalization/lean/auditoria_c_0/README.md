# Auditoría reproducible de `c_0`

Empiece por [`report.md`](report.md). Allí se separan las comprobaciones ejecutadas, los registros reutilizados y los límites de lo que el suplemento Lean respalda.

El paquete para revisar está en [`../c_0/`](../c_0/README.md). Para cotejar la copia con sus huellas, desde `formalization/lean/` ejecute:

```sh
shasum -a 256 -c auditoria_c_0/source_hashes.sha256
```

En GNU/Linux también puede usar `sha256sum -c auditoria_c_0/source_hashes.sha256`. Para compilar y mostrar los axiomas, siga los comandos de `c_0/README.md`.
