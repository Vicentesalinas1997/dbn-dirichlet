# Paquete de revisión Lean de la subsección de $C_0^{(m)}$

Esta carpeta es un paquete independiente para que un lector descargue y revise la formalización de la subsección de $C_0^{(m)}$. Incluye los 34 módulos del cierre de imports del objetivo `C0`, el archivo `C0/Audit.lean`, la configuración de Lake y la guía de lectura en `guide/main.tex`.

## Requisitos y reproducción

Instale Elan y abra una terminal en esta carpeta. `lean-toolchain` selecciona Lean 4.34.1 y `lake-manifest.json` fija Mathlib y las dependencias transitivas. Ejecute:

```sh
lake exe cache get
lake build C0
lake env lean C0/Audit.lean
```

`lake build C0` compila el objetivo y todas sus dependencias Lean. El último comando ejecuta los `#print axioms` de `C0/Audit.lean`. El registro de la ejecución preparada para este paquete está en `../auditoria_c_0/`.

Para leer la prueba, abra `guide/main.tex` y siga la tabla de módulos. El archivo `C0.lean` reúne el objetivo de compilación; los módulos de `C0/` contienen definiciones y demostraciones. No se incluyen los archivos de exploración `Check*.lean` ni `Scratch*.lean`, porque no pertenecen al cierre de imports de `C0`.

## Alcance

El paquete formaliza la normalización de Lemma 4.7, la fórmula de Proposition 4.8 y su continuación resonante en una rama fija, Remark 4.2, los límites laterales al cambiar de rama y la cota uniforme $|C_0^{(m)}|<3.33\sqrt m$ en el rango codificado. La guía explica las hipótesis exactas de cada resultado.

La formalización no verifica automáticamente que la transcripción Lean coincida con cada argumento del artículo. El lector debe cotejar las definiciones y enunciados señalados en la guía. Este paquete tampoco formaliza `lemmabox` completo ni reproduce los cálculos de aritmética de intervalos de las tablas numéricas del manuscrito.
