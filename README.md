# No Shape or Composite of Stable Centrosymmetric Solids Can Beat the Flexoelectric Coupling of Its Best Material

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/NKDXF.VJFBR  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25721537  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25721536

## Abstract

A strain gradient polarizes every insulating solid. The classical formula for this flexoelectric effect in thin beams has no upper limit as the thickness goes to zero. We prove a limit in three-dimensional strain-gradient elasticity. Take a body of any shape, composed in any way of centrosymmetric materials that are uniformly stable. Its electromechanical coupling factor $k^2$, the relative difference between its energies with open and with short-circuited electrodes, is strictly below the largest local coupling factor of its materials, whenever that value is positive. More precisely, $k^2$ is at most this value times the share of the strain gradients in the mechanical energy, taken at zero electric displacement. Very thin plates in constrained bending approach the limit of their bending channel. We also prove limits for ferroelectrics in the continuum theory of Landau, Ginzburg, and Devonshire. (1) For a ball with isotropic gradient energy in a screening or insulating medium, we compute the lowest eigenvalue of the gradient and depolarization energy over all vector fields. For second-order transitions it decides when a small ball loses its polarization, and whether uniform polarization or a vortex appears first. For films we bound the corresponding critical thickness from both sides. (2) For a laterally infinite ferroelectric layer on a dielectric layer, we show that the state of negative capacitance without domains has three regimes of thickness: its amplification is unbounded, or it has a finite cap, or the state is unstable for every finite dielectric layer. (3) For a uniaxial quartic double well, we bound the energy barrier for switching from below, with explicit constants and without assuming a shape of the nucleus. In a weak field $E$, the bound grows like $E^{-5/2}$ in the bulk and like $h/E$ in a sufficiently thin film of thickness $h$ between ideal electrodes. (4) In a film between ideal electrodes and without chiral interactions, we exclude localized stationary textures that are uniform across the film or purely of Bloch type, among them the corresponding polar skyrmions, if the uniform background has the lowest local energy and a standard dilation condition holds. Numerical computations illustrate the results.

## Contents

- `paper/ferroelectric_and_flexoelectric_limits_v1.pdf`: the paper (v1, 51 pages).
- `paper/ferroelectric_and_flexoelectric_limits_v1.tex`: its LaTeX source.
- `paper/fig5_flexo_mindlin_lifshitz.pdf, paper/fig1_depol_vortex_slab.pdf, paper/fig2_nc_phase_and_ceiling.pdf, paper/fig3_switching_landauer_afe.pdf, paper/fig4_skyrmion_virial.pdf`: the figures.
- `lean/`: Lean 4 partial formalization (24 files; see [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md)).
- `LICENSE`: repository license (All rights reserved).
- `SHA256SUMS`: checksums of the files.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_ferroelectric_and_flexoelectric_limits/tree/main/lean

**Partial formalization.** Lean 4 proves parts of all five theorems in version 1. None of the five is fully formalized. For Theorem 5, `lake comparator` matched 10 proofs to the statements in `lean/RegistryChallenge.lean`. Seven are direct, including the plate calculation at fixed bending strain and gradient. Three coupling bounds assume that the energy minima or load maxima are attained in an abstract model. The full boundary conditions and mechanical equilibrium of the plate remain outside Lean.

The library contains 39 further statements outside this comparison, 22 direct and 17 conditional. Some results assume steps of this paper's own proof, including reductions from continuum fields to scalar estimates. Lean 4 checked all 49 declarations. `nanoda 0.4.32` rechecked the 10 compared proofs. Only Lean’s three standard axioms are used. No computer checks are assumed. See [the Lean README](lean/README.md) and [the guide](lean/WHAT_TO_READ.md) for the assumptions and omissions.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_ferroelectric_and_flexoelectric_limits/

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE) and [`lean/LICENSE`](lean/LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 16:05:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982033** (`2026-12-28 17:07:06 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](timestamps/lean_v1/SHA256SUMS.txt) (24 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 02:35:02 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
