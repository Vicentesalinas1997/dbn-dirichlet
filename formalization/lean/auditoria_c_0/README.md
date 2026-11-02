# Verification records for the C0 supplement

The [30 October review](review_20261030/report.md) describes the current package, its changes, successful builds, source comparison and axiom check for all 244 public declarations. The [reader package](../c_0/README.md) contains the English guide and short appendix.

The [2 November documentation refresh](guide_refresh_20261102/report.md) adds a detailed Spanish study guide and corrects the integral-bridge references in both guides. The same 39 proof/configuration hashes were checked again; the build and all 244 public-declaration axiom checks passed. No Lean proof source changed. This refresh does not reproduce the numerical tables.

To check current distributed hashes, run from `formalization/lean/`:

```sh
shasum -a 256 -c auditoria_c_0/review_20261030/source_hashes.sha256
```

On GNU/Linux use `sha256sum` instead of `shasum -a 256`. This checks file integrity; the build and axiom commands are documented in the package and the review report.

The files directly in this directory record the original 28 October package. They are preserved for traceability; their hashes refer to that earlier version.
