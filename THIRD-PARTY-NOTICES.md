# Third-party notices

This repository contains only project source and documentation, released under the Apache License 2.0 (see [LICENSE](LICENSE)). It bundles no third-party code, data, toolchains or wheels.

## Tools needed to reproduce the build (not included)

| Tool | Version used | License |
| --- | --- | --- |
| Lean 4 and Lake | 4.22.0 (`ba2cbbf09d49`) | [Apache-2.0](https://github.com/leanprover/lean4/blob/v4.22.0/LICENSE) |
| Python | 3.10 or later | [PSF License](https://docs.python.org/3/license.html) |
| NumPy | 2.2.6 | [BSD-3-Clause](https://pypi.org/project/numpy/2.2.6/) |

The Lake manifest lists no external packages; Mathlib is not used.

## Code lineage

`CertKit/RowTree.lean` generalizes a certificate-tree module written earlier in the same project for a different covering problem. The primality definitions and their proof in `Erdos273/Spec.lean` come from a small test module of the same project. Both are the project's own code. No code, data, figures or text from the works listed in [docs/PRIOR-ART.md](docs/PRIOR-ART.md) are included; those works are cited for their mathematics and results only.

## Mathematical credits

- P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe, M. Tiba, *On the Erdős covering problem: the density of the uncovered set*, Invent. Math. 228 (2022), [doi:10.1007/s00222-021-01087-5](https://doi.org/10.1007/s00222-021-01087-5).
- Dai, Li, Li and Yi, comparison using nested indicators, [arXiv:2611.15110](https://arxiv.org/abs/2611.15110).
