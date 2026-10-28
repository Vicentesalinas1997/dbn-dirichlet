# Auditoría del paquete Lean de $C_0^{(m)}$

Fecha: 28 de octubre de 2026. Paquete: [`../c_0/`](../c_0/README.md).

## Comprobaciones registradas

- **Compilación del paquete:** desde `formalization/lean/c_0/` se ejecutó `lake build C0`. La ejecución independiente terminó con código 0 y compiló 3648 trabajos. Su resultado resumido está en [`package_build_summary.txt`](package_build_summary.txt).
- **Transcripción completa de una compilación:** [`canonical_build.log`](canonical_build.log) es la salida completa del build final de 3648 trabajos conservado en la auditoría del proyecto. [`canonical_source_comparison.txt`](canonical_source_comparison.txt) confirma que los 34 módulos activos, `C0.lean` y `C0/Audit.lean` del paquete coinciden byte a byte con las fuentes a las que corresponde ese registro.
- **Axiomas:** `lake env lean C0/Audit.lean` se ejecutó desde el paquete y terminó con código 0. La salida de `#print axioms` cubre 53 declaraciones; aparecen únicamente `propext`, `Classical.choice` y `Quot.sound`. Véase [`axioms.log`](axioms.log).
- **Fuentes:** el barrido de los 36 archivos Lean incluidos no encontró `sorry`, `admit` ni declaraciones locales `axiom`; véase [`source_scan.log`](source_scan.log).
- **Versiones:** [`environment.txt`](environment.txt) registra Lean, Lake y la revisión fijada de Mathlib.
- **Integridad del paquete:** [`source_hashes.sha256`](source_hashes.sha256) contiene las huellas de todos los archivos distribuidos en `c_0/`. Desde `formalization/lean/`, compruébelas con `shasum -a 256 -c auditoria_c_0/source_hashes.sha256` (macOS) o `sha256sum -c auditoria_c_0/source_hashes.sha256` (GNU/Linux).

El build completo emite algunos avisos no fatales del linter sobre estilo/sintaxis obsoleta en módulos auxiliares; no son errores de compilación.

Durante la preparación se inició también una segunda reconstrucción tras limpiar la caché local; se detuvo manualmente porque estaba recompilando dependencias de Mathlib y la compilación independiente anterior ya había terminado con éxito. Esa reconstrucción incompleta no se presenta como una comprobación aprobada ni se incluye como registro de éxito.

## Qué respalda y qué no respalda esta auditoría

La compilación confirma que Lean verifica las demostraciones incluidas para las definiciones y los enunciados codificados. La revisión de axiomas y las huellas dejan inspeccionables sus dependencias y el contenido exacto. El lector aún debe cotejar la transcripción con el artículo; Lean no decide si esa correspondencia editorial y matemática es fiel.

El paquete formaliza la subsección de $C_0^{(m)}$ descrita en su guía. No formaliza `lemmabox` completo, no reproduce las verificaciones intervalares de Arb de las tablas del artículo y no constituye una revisión matemática independiente de todo el manuscrito.
