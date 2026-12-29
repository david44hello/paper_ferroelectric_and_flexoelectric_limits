-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FerroelectricLimits.Defs
public import FerroelectricLimits.Proofs.Theorem1Depol
public import FerroelectricLimits.Proofs.Theorem2NC
public import FerroelectricLimits.Proofs.Theorem3Switching
public import FerroelectricLimits.Proofs.Theorem4Skyrmion
public import FerroelectricLimits.Proofs.Theorem5Flexo

/-!
# Public Theorem Statements for `FerroelectricLimits` (Version 1)

Clean public declarations in `namespace FerroelectricLimits` corresponding one-to-one
with `CLAIM_MAP.tsv` for Theorems 1–5 of
*No Shape or Composite of Stable Centrosymmetric Solids Can Beat the Flexoelectric
Coupling of Its Best Material* (Goel 2026, version 1, doi:10.5281/zenodo.25721537).

The ten headline Theorem 5 declarations (`theorem5a_uniform_equiv`, `theorem5a_pointwise_bounds`,
`theorem5b_displacement_mult`, `theorem5b_displacement_keff`, `theorem5b_load_keff`,
`theorem5b_composite_Skappa`, `theorem5c_plate_variational`, `theorem5c_saturation_iff`,
`theorem5d_ii_compatibility_le`, `theorem5d_ii_cubic_m3m_gap`) are mirrored verbatim in
`RegistryChallenge.lean` and checked by `lake comparator` + `nanoda`.
-/

@[expose] public section

namespace FerroelectricLimits

open scoped BigOperators Matrix Topology
open Filter MeasureTheory

/-! ## Theorem 5 — Flexoelectric Coupling Ceiling, Plate Saturation & Christoffel–Lifshitz Stability -/

/-- Theorem 5(a) (compared in `RegistryChallenge.lean`): full 4-way uniform stability equivalence
on a bounded open connected domain `D` (`D.Ω ⊂ ℝ³`) of positive finite volume. Assuming pointwise
positive-definite `ε_b, χ`, uniformly positive-definite `C, H`, and uniformly bounded `H, χ, f`
a.e. on `D.Ω` (no upper bound on `C` and no uniform lower bound on `χ` is required), the local
`(ε, η, P)` internal energy at `E = 0` is uniformly strictly positive definite a.e. iff
`H_E(x) ⪰ δ I` a.e. for some `δ > 0`, iff `essSupOn D.Ω κ_P² < 1`, iff both `H_D(x) ⪰ δ' I` a.e.
for some `δ' > 0` and `essSupOn D.Ω κ_D² < 1`. No external PDE hypotheses are assumed. -/
theorem theorem5a_uniform_equiv (D : BoundedDomain)
    (mat : (Fin 3 → ℝ) → FlexoMaterialPoint)
    (hC_lo : ∃ mC : ℝ, ∀ᵐ x ∂(volume.restrict D.Ω), MatrixUniformPosDef (mat x).C mC)
    (hH_lo : ∃ mH : ℝ, ∀ᵐ x ∂(volume.restrict D.Ω), MatrixUniformPosDef (mat x).H mH)
    (hH_hi : ∃ MH : ℝ, 0 < MH ∧ ∀ᵐ x ∂(volume.restrict D.Ω),
      ∀ η : Fin 18 → ℝ, quadForm (mat x).H η ≤ MH * dotProduct η η)
    (hChi_hi : ∃ Mchi : ℝ, 0 < Mchi ∧ ∀ᵐ x ∂(volume.restrict D.Ω),
      ∀ P : Fin 3 → ℝ, quadForm (mat x).chi P ≤ Mchi * dotProduct P P)
    (hf_hi : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ᵐ x ∂(volume.restrict D.Ω),
      ∀ η : Fin 18 → ℝ, dotProduct ((mat x).f.mulVec η) ((mat x).f.mulVec η) ≤ Mf * dotProduct η η) :
    let P_int : Prop := ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ᵐ x ∂(volume.restrict D.Ω),
      ∀ (ε : Fin 6 → ℝ) (η : Fin 18 → ℝ) (P : Fin 3 → ℝ),
        (δ0 / 2) * (dotProduct ε ε + dotProduct η η + dotProduct P P) ≤
          (mat x).internalEnergyDensity ε η P
    let P_kP : Prop := essSupOn D.Ω (fun x => (mat x).kappaPSq) < 1
    let P_HE : Prop := ∃ δ : ℝ, ∀ᵐ x ∂(volume.restrict D.Ω), MatrixUniformPosDef (mat x).H_E δ
    let P_HD_kD : Prop :=
      (∃ δ' : ℝ, ∀ᵐ x ∂(volume.restrict D.Ω), MatrixUniformPosDef (mat x).H_D δ') ∧
      essSupOn D.Ω (fun x => (mat x).kappaDSq) < 1
    (P_int ↔ P_HE) ∧ (P_HE ↔ P_kP) ∧ (P_HE ↔ P_HD_kD) :=
  Theorem5.theorem5a_uniform_equiv D mat hC_lo hH_lo hH_hi hChi_hi hf_hi

/-- Theorem 5(a) (library): spectral identification `kappaSq A B M = λ_max(A⁻¹/² M B⁻¹ Mᵀ A⁻¹/²)`
(Eq. (7.1) / `eq:kappa_def`), proving that the Rayleigh supremum `kappaSq` equals the matrix
maximum eigenvalue in Eq. (7.1). -/
theorem kappaSq_eq_max_eigenvalue {m n : ℕ} [NeZero m] [NeZero n]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    let S : Matrix (Fin m) (Fin m) ℝ :=
      posDefSqrt hA.inv * M * B⁻¹ * Mᵀ * posDefSqrt hA.inv
    ∃ hS : S.IsHermitian, kappaSq A B M = maxEigenvalue hS :=
  Theorem5.kappaSq_eq_max_eigenvalue hA hB M

/-- Theorem 5(a) (library): pointwise 4-way Schur stability equivalence for a single
`FlexoMaterialPoint`. -/
theorem theorem5a_pointwise_equiv (m : FlexoMaterialPoint) :
    (m.H_E.PosDef ↔ m.kappaPSq < 1) ∧
    (m.H_E.PosDef ↔ m.H_D.PosDef ∧ m.kappaDSq < 1) ∧
    (m.H_E.PosDef ↔
      ∀ (ε : Fin 6 → ℝ) (η : Fin 18 → ℝ) (P : Fin 3 → ℝ),
        (ε ≠ 0 ∨ η ≠ 0 ∨ P ≠ 0) → 0 < m.internalEnergyDensity ε η P) :=
  Theorem5.theorem5a_pointwise_equiv m

/-- Theorem 5(a) (compared in `RegistryChallenge.lean`): pointwise stability bounds
`0 ≤ κ_D² ≤ κ_P² < 1` and Loewner bound `H_D - H_E = μᵀ ε_tot⁻¹ μ ⪯ κ_D² H_D`
under `H_E ≻ 0`. No external PDE hypotheses are assumed. -/
theorem theorem5a_pointwise_bounds (m : FlexoMaterialPoint) (hHE : m.H_E.PosDef) :
    0 ≤ m.kappaDSq ∧ m.kappaDSq ≤ m.kappaPSq ∧ m.kappaPSq < 1 ∧
    LoewnerLE (m.H_D - m.H_E) (m.kappaDSq • m.H_D) :=
  Theorem5.theorem5a_pointwise_bounds m hHE

/-- Theorem 5(a) (library): isotropic scalar relation `κ_D² = r κ_P² / (1 - (1 - r) κ_P²)`
with `r = χ / ε_tot ∈ (0, 1)`. -/
theorem theorem5a_isotropic_kappaDSq {eps_b chi H f : ℝ}
    (heps : 0 < eps_b) (hchi : 0 < chi) (hH : 0 < H) (hHE : 0 < H - f ^ 2 * chi) :
    let epsTot := eps_b + chi
    let r := chi / epsTot
    let kP2 := chi * f ^ 2 / H
    let mu := chi * f
    let H_D := (H - f ^ 2 * chi) + mu ^ 2 / epsTot
    let kD2 := mu ^ 2 / (epsTot * H_D)
    0 < r ∧ r < 1 ∧ kD2 = r * kP2 / (1 - (1 - r) * kP2) :=
  Theorem5.theorem5a_isotropic_kappaDSq heps hchi hH hHE

/-- Theorem 5(b) (compared in `RegistryChallenge.lean`): universal displacement-controlled
multiplicative energy bound Eq. (7.2) (`eq:thm5_mult`), holding universally (including
`U_OC = 0` without forming `0/0`) and with nonnegative exterior stray-field energy `E_ext`
satisfying `E_ext(0) = 0`.
Takes `FlexoDispMinAttainment B E_ext` (packaging SC/OC minimizer attainment, motivated by
Lax–Milgram `EXT-03` and Second Korn inequality `EXT-13`; boundary/electrode `H²`/`H(div)` trace
constructions and `η = ∇ε` remain outside the abstract `FlexoBody` interface). -/
theorem theorem5b_displacement_mult (B : FlexoBody) (hStab : B.UniformlyStable)
    (E_ext : ((Fin 3 → ℝ) → (Fin 3 → ℝ)) → ℝ)
    (M : FlexoDispMinAttainment B E_ext) :
    let U_SC := B.U_helm M.u_SC M.D_SC_min + E_ext M.D_SC_min
    let U_OC := B.U_helm M.u_OC M.D_OC_min + E_ext M.D_OC_min
    0 ≤ U_OC - U_SC ∧
    U_OC - U_SC ≤ B.S_kappa M.u_SC ∧
    B.S_kappa M.u_SC ≤ B.kappaMaxSq * B.E_SG_D M.u_SC :=
  Theorem5.theorem5b_displacement_mult B hStab E_ext M

/-- Theorem 5(b) (compared in `RegistryChallenge.lean`): universal 3D displacement-controlled
flexoelectric coupling ceiling Eq. (7.3) (`eq:thm5_keff`), proving `E_el[u_SC] > 0`,
`k_eff² ≤ S_κ / (E + S) ≤ κ_max² θ_SG(u_SC) = κ_max² ℓ_SG² R / (1 + ℓ_SG² R) ≤ κ_max² < 1`,
and strict inequality `k_eff² < κ_max²` whenever `κ_max² > 0`, for any non-rigid loading
(`U_OC > 0`) and nonnegative exterior stray-field energy `E_ext` with `E_ext(0) = 0`.
Takes `FlexoDispMinAttainment B E_ext` (motivated by `EXT-03`, `EXT-13`). -/
theorem theorem5b_displacement_keff (B : FlexoBody) (hStab : B.UniformlyStable)
    (E_ext : ((Fin 3 → ℝ) → (Fin 3 → ℝ)) → ℝ)
    (M : FlexoDispMinAttainment B E_ext)
    (hOC_pos : 0 < B.U_helm M.u_OC M.D_OC_min + E_ext M.D_OC_min)
    {l_SG : ℝ} (hl_SG : 0 < l_SG) :
    let U_SC := B.U_helm M.u_SC M.D_SC_min + E_ext M.D_SC_min
    let U_OC := B.U_helm M.u_OC M.D_OC_min + E_ext M.D_OC_min
    let E := B.E_el M.u_SC
    let S := B.E_SG_D M.u_SC
    let S_k := B.S_kappa M.u_SC
    let k_eff2 := 1 - U_SC / U_OC
    0 < E ∧
    k_eff2 ≤ S_k / (E + S) ∧
    S_k / (E + S) ≤ B.kappaMaxSq * B.thetaSG M.u_SC ∧
    B.kappaMaxSq * B.thetaSG M.u_SC =
      (B.kappaMaxSq * l_SG ^ 2 * B.ratioR l_SG M.u_SC) / (1 + l_SG ^ 2 * B.ratioR l_SG M.u_SC) ∧
    B.kappaMaxSq * B.thetaSG M.u_SC ≤ B.kappaMaxSq ∧
    B.kappaMaxSq < 1 ∧
    (0 < B.kappaMaxSq → k_eff2 < B.kappaMaxSq) :=
  Theorem5.theorem5b_displacement_keff B hStab E_ext M hOC_pos hl_SG

/-- Theorem 5(b) (compared in `RegistryChallenge.lean`): universal 3D load-controlled
flexoelectric coupling ceiling, proving `0 < W_SC`, `0 < E_el[u_SC]`, and
`1 - W_OC / W_SC ≤ S_κ / (E + S) ≤ κ_max² θ_SG(u_SC) ≤ κ_max² < 1` (strict when `κ_max² > 0`)
for any nonzero homogeneous mechanical load (`∃ u₀, L.load u₀ ≠ 0`) with scaling-closed `D_SC` and
degree-2 homogeneous nonnegative exterior energy `E_ext` satisfying `E_ext(0) = 0`. Takes
`FlexoLoadAttainment B E_ext` (motivated by `EXT-03`, `EXT-13`). -/
theorem theorem5b_load_keff (B : FlexoBody) (hStab : B.UniformlyStable)
    (E_ext : ((Fin 3 → ℝ) → (Fin 3 → ℝ)) → ℝ)
    (L : FlexoLoadAttainment B E_ext)
    (hload_ne : ∃ u0 : B.Disp, L.load u0 ≠ 0)
    (hE_ext_quad : ∀ (α : ℝ) (D : (Fin 3 → ℝ) → (Fin 3 → ℝ)), D ∈ B.D_SC →
      (fun x => α • D x) ∈ B.D_SC ∧ E_ext (fun x => α • D x) = α ^ 2 * E_ext D) :
    let W_SC := L.load L.u_SC - (B.U_helm L.u_SC L.D_SC_max + E_ext L.D_SC_max)
    let W_OC := L.load L.u_OC - (B.U_helm L.u_OC L.D_OC_max + E_ext L.D_OC_max)
    let E := B.E_el L.u_SC
    let S := B.E_SG_D L.u_SC
    let S_k := B.S_kappa L.u_SC
    let k_load2 := 1 - W_OC / W_SC
    0 < W_SC ∧
    0 < E ∧
    k_load2 ≤ S_k / (E + S) ∧
    S_k / (E + S) ≤ B.kappaMaxSq * B.thetaSG L.u_SC ∧
    B.kappaMaxSq * B.thetaSG L.u_SC ≤ B.kappaMaxSq ∧
    B.kappaMaxSq < 1 ∧
    (0 < B.kappaMaxSq → k_load2 < B.kappaMaxSq) :=
  Theorem5.theorem5b_load_keff B hStab E_ext L hload_ne hE_ext_quad

/-- Theorem 5(b) (compared in `RegistryChallenge.lean`): exact `M`-phase composite decomposition
`S_κ[u] = ∑ m, κ_{D,m}² E_{SG,m}^D[u]` for any measurable pairwise-disjoint phase partition
`Ω = ⋃ m, Ω_m` on which `κ_D²` is a.e. constant per phase. No external PDE hypotheses. -/
theorem theorem5b_composite_Skappa (B : FlexoBody) (u : B.Disp)
    {M : ℕ} (phases : Fin M → Set (Fin 3 → ℝ))
    (hmeas : ∀ m, MeasurableSet (phases m))
    (hdisj : Pairwise (fun i j => Disjoint (phases i) (phases j)))
    (hcover : B.domain.Ω = ⋃ m : Fin M, phases m)
    (kPhase : Fin M → ℝ)
    (hconst : ∀ m, ∀ᵐ x ∂(volume.restrict (phases m)), (B.mat x).kappaDSq = kPhase m) :
    B.S_kappa u =
      ∑ m : Fin M, kPhase m *
        (∫ x in phases m, (1 / 2 : ℝ) * quadForm (B.mat x).H_D (B.eta u x)) :=
  Theorem5.theorem5b_composite_Skappa B u phases hmeas hdisj hcover kPhase hconst

/-- Theorem 5(c) (compared in `RegistryChallenge.lean`): exact 3D variational plate minimization
over electric displacement `D` at fixed uniform-curvature bending strain `ε(x) = (-K x₃) e_ε`
and strain gradient `η(x) = (-K) e_η` on `(0, L₁) × (0, L₂) × (-h/2, h/2)` for a homogeneous
material with `H_E ≻ 0`, `K ≠ 0`, and nonzero `e_eps`, `e_eta` (covering both constrained
cylindrical bending and Poisson-relaxed bending directions upon substituting the corresponding
vectors): proves `D_SC ≡ (-K)(μ e_η)` globally minimizes the 3D Helmholtz functional over all `D`
with integrable Helmholtz energy density, `D_OC ≡ 0` globally minimizes over all `D` with
integrable quadratic energy `(1/2) Dᵀ ε_tot⁻¹ D`, integrable cross term
`D · (ε_tot⁻¹ μ (-K e_η))`, and vanishing cross-flux `∫_Ω D · (ε_tot⁻¹ μ (-K e_η)) dV = 0`,
evaluates the exact 3D plate integrals, proves both forms of Eq. (7.4), and under orthotropic
alignment `(ε_tot⁻¹ μ e_η)₀ = (ε_tot⁻¹ μ e_η)₁ = 0` derives the vanishing cross-flux integral and
`U(D_OC) ≤ U(D)` for every field `D` that is `C¹` in a neighbourhood of the closed plate `Ωbar`
with `∇·D = 0`, zero lateral flux, and zero net bottom-electrode charge.
Note: mechanical equilibrium of the bending subspace, the strict finite-`h` bound, and SC zero side
flux under orthotropy stay outside this statement. -/
theorem theorem5c_plate_variational (m : FlexoMaterialPoint) (hHE : m.H_E.PosDef)
    {L1 L2 h K : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hh : 0 < h) (hK : K ≠ 0)
    (e_eps : Fin 6 → ℝ) (he_eps : e_eps ≠ 0)
    (e_eta : Fin 18 → ℝ) (he_eta : e_eta ≠ 0) :
    let Ω : Set (Fin 3 → ℝ) :=
      Set.univ.pi ![Set.Ioo 0 L1, Set.Ioo 0 L2, Set.Ioo (-h / 2) (h / 2)]
    let epsF : (Fin 3 → ℝ) → (Fin 6 → ℝ) := fun x => (-K * x 2) • e_eps
    let etaF : (Fin 3 → ℝ) → (Fin 18 → ℝ) := fun _ => (-K) • e_eta
    let U : ((Fin 3 → ℝ) → (Fin 3 → ℝ)) → ℝ := fun D =>
      ∫ x in Ω, m.helmholtzDensity (epsF x) (etaF x) (D x)
    let D_SC_star : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ => (-K) • (m.mu.mulVec e_eta)
    let D_OC_star : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ => 0
    let c := quadForm m.C e_eps
    let H_D_bend := quadForm m.H_D e_eta
    let kappa_bend2 := quadForm m.epsTot⁻¹ (m.mu.mulVec e_eta) / H_D_bend
    let l_SG := Real.sqrt (H_D_bend / c)
    (∀ D : (Fin 3 → ℝ) → (Fin 3 → ℝ),
      Integrable (fun x => m.helmholtzDensity (epsF x) (etaF x) (D x)) (volume.restrict Ω) →
      U D_SC_star ≤ U D) ∧
    (∀ D : (Fin 3 → ℝ) → (Fin 3 → ℝ),
      Integrable (fun x => (1 / 2 : ℝ) * quadForm m.epsTot⁻¹ (D x)) (volume.restrict Ω) →
      Integrable (fun x => dotProduct (D x) (m.epsTot⁻¹.mulVec (m.mu.mulVec ((-K) • e_eta)))) (volume.restrict Ω) →
      (∫ x in Ω, dotProduct (D x) (m.epsTot⁻¹.mulVec (m.mu.mulVec ((-K) • e_eta)))) = 0 →
      U D_OC_star ≤ U D) ∧
    U D_OC_star = (1 / 2 : ℝ) * c * K ^ 2 * (L1 * L2 * h ^ 3 / 12) +
      (1 / 2 : ℝ) * H_D_bend * K ^ 2 * (L1 * L2 * h) ∧
    U D_SC_star = (1 / 2 : ℝ) * c * K ^ 2 * (L1 * L2 * h ^ 3 / 12) +
      (1 - kappa_bend2) * ((1 / 2 : ℝ) * H_D_bend * K ^ 2 * (L1 * L2 * h)) ∧
    kappa_bend2 ≤ m.kappaDSq ∧ m.kappaDSq < 1 ∧
    1 - U D_SC_star / U D_OC_star = (12 * kappa_bend2 * l_SG ^ 2) / (h ^ 2 + 12 * l_SG ^ 2) ∧
    1 - U D_SC_star / U D_OC_star =
      (12 * quadForm m.epsTot⁻¹ (m.mu.mulVec e_eta)) / (c * (h ^ 2 + 12 * l_SG ^ 2)) ∧
    ((m.epsTot⁻¹.mulVec (m.mu.mulVec e_eta)) 0 = 0 ∧
      (m.epsTot⁻¹.mulVec (m.mu.mulVec e_eta)) 1 = 0 →
      ∀ (D : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (d1 d2 d3 : (Fin 3 → ℝ) → ℝ),
        let Ωbar : Set (Fin 3 → ℝ) :=
          Set.univ.pi ![Set.Icc 0 L1, Set.Icc 0 L2, Set.Icc (-h / 2) (h / 2)]
        ContinuousOn D Ωbar → ContinuousOn d1 Ωbar → ContinuousOn d2 Ωbar → ContinuousOn d3 Ωbar →
        (∀ x ∈ Ωbar, HasDerivAt (fun t => D ![t, x 1, x 2] 0) (d1 x) (x 0)) →
        (∀ x ∈ Ωbar, HasDerivAt (fun t => D ![x 0, t, x 2] 1) (d2 x) (x 1)) →
        (∀ x ∈ Ωbar, HasDerivAt (fun t => D ![x 0, x 1, t] 2) (d3 x) (x 2)) →
        (∀ x ∈ Ωbar, d1 x + d2 x + d3 x = 0) →
        (∀ x1 ∈ Set.Icc 0 L2, ∀ z ∈ Set.Icc (-h / 2) (h / 2), D ![0, x1, z] 0 = 0 ∧ D ![L1, x1, z] 0 = 0) →
        (∀ x0 ∈ Set.Icc 0 L1, ∀ z ∈ Set.Icc (-h / 2) (h / 2), D ![x0, 0, z] 1 = 0 ∧ D ![x0, L2, z] 1 = 0) →
        (∫ x0 in (0 : ℝ)..L1, ∫ x1 in (0 : ℝ)..L2, D ![x0, x1, -h / 2] 2) = 0 →
        U D_OC_star ≤ U D) :=
  Theorem5.theorem5c_plate_variational m hHE hL1 hL2 hh hK e_eps he_eps e_eta he_eta

/-- Theorem 5(c) (compared in `RegistryChallenge.lean`): exact maximizing-eigenspace saturation
characterization: `κ_bend² ≤ κ_D²`, with equality `κ_bend² = κ_D²` iff `H_D^{1/2} η_bend` is an
eigenvector of `H_D^{-1/2} μᵀ ε_tot⁻¹ μ H_D^{-1/2}` with eigenvalue `κ_D²`. No external PDE
hypotheses are assumed. -/
theorem theorem5c_saturation_iff (m : FlexoMaterialPoint) (hHD : m.H_D.PosDef)
    (η_bend : Fin 18 → ℝ) (hη : η_bend ≠ 0) :
    let kappa_bend2 := quadForm m.epsTot⁻¹ (m.mu.mulVec η_bend) / quadForm m.H_D η_bend
    let S_op : Matrix (Fin 18) (Fin 18) ℝ :=
      (posDefSqrt hHD)⁻¹ * m.muᵀ * m.epsTot⁻¹ * m.mu * (posDefSqrt hHD)⁻¹
    let v : Fin 18 → ℝ := (posDefSqrt hHD).mulVec η_bend
    kappa_bend2 ≤ m.kappaDSq ∧
    (kappa_bend2 = m.kappaDSq ↔ S_op.mulVec v = m.kappaDSq • v) :=
  Theorem5.theorem5c_saturation_iff m hHD η_bend hη

/-- Theorem 5(c) (library): nanoscale limit `lim_{h → 0⁺} k_eff²(h) = κ_bend²`. -/
theorem theorem5c_plate_limit {kappa_bend2 l_SG : ℝ} (hl : 0 < l_SG) :
    Tendsto (fun h : ℝ => (12 * kappa_bend2 * l_SG ^ 2) / (h ^ 2 + 12 * l_SG ^ 2))
      (𝓝[>] 0) (𝓝 kappa_bend2) :=
  Theorem5.theorem5c_plate_limit hl

/-- Theorem 5(d)(i) (library): pointwise Lifshitz energy square-completion coercivity floor
under `G_eff = G - f_Lᵀ C⁻¹ f_L ⪰ δ I`. -/
theorem theorem5d_i_lifshitz_coercivity {nP : ℕ}
    {C : Matrix (Fin 6) (Fin 6) ℝ} (hC : C.PosDef)
    (G : Matrix (Fin nP) (Fin nP) ℝ) (fL : Matrix (Fin 6) (Fin nP) ℝ)
    {δ : ℝ} (hGeff : MatrixUniformPosDef (G - fLᵀ * C⁻¹ * fL) δ)
    {γ4 : ℝ} (hγ4 : 0 ≤ γ4)
    {α : Matrix (Fin 3) (Fin 3) ℝ} (hα : α.PosDef)
    (ε : Fin 6 → ℝ) (gradP : Fin nP → ℝ) (hessPNormSq : ℝ) (hhess : 0 ≤ hessPNormSq)
    (P : Fin 3 → ℝ) :
    (1 / 2) * δ * dotProduct gradP gradP + (γ4 / 2) * hessPNormSq + (1 / 2) * quadForm α P ≤
      (1 / 2) * quadForm C ε + (1 / 2) * quadForm G gradP + (γ4 / 2) * hessPNormSq -
        dotProduct ε (fL.mulVec gradP) + (1 / 2) * quadForm α P :=
  Theorem5.theorem5d_i_lifshitz_coercivity hC G fL hGeff hγ4 hα ε gradP hessPNormSq hhess P

/-- Theorem 5(d)(ii) (compared in `RegistryChallenge.lean`): 3D anisotropic Christoffel–Lifshitz
compatibility Loewner inequality for ANY `6 × 6` SPD stiffness `C`, ANY `6 × 3` directional
coupling `f_L`, and ANY nonzero wavevector `n : Fin 3 → ℝ`: proves directly from the explicit
3D Saint-Venant symmetric-gradient matrix `S = strainCompatMatrix n` that `Γ(n) = Sᵀ C S ≻ 0`
and `M_comp(n) = Bᵀ Γ⁻¹ B ⪯ f_Lᵀ C⁻¹ f_L` in the Loewner order. No external PDE hypotheses. -/
theorem theorem5d_ii_compatibility_le
    (C : Matrix (Fin 6) (Fin 6) ℝ) (hC : C.PosDef)
    (fL : Matrix (Fin 6) (Fin 3) ℝ) (n : Fin 3 → ℝ) (hn : n ≠ 0) :
    let S := strainCompatMatrix n
    let Gamma := Sᵀ * C * S
    let B := Sᵀ * fL
    let M_comp := Bᵀ * Gamma⁻¹ * B
    Gamma.PosDef ∧ LoewnerLE M_comp (fLᵀ * C⁻¹ * fL) :=
  Theorem5.theorem5d_ii_compatibility_le C hC fL n hn

/-- Theorem 5(d)(ii) (compared in `RegistryChallenge.lean`): exact holohedral cubic (`m3̄m`)
Saint-Venant compatibility stability margin along `[100]` (Eq. (7.5) / `eq:thm5_christoffel`),
proved directly from the full `6 × 6` cubic stiffness `cubicC6 c11 c12 c44`, the `6 × 3`
`[100]` coupling `cubicFL6 f11 f12 f44`, and `S = strainCompatMatrix ![1, 0, 0]`: proves
`C ≻ 0`, `Γ ≻ 0`, `M_comp(ê₁) = diag(f₁₁²/c₁₁, f₄₄²/c₄₄, f₄₄²/c₄₄)`, and
`f_Lᵀ C⁻¹ f_L - M_comp = diag(2 (c₁₁ f₁₂ - c₁₂ f₁₁)² / (c₁₁ (c₁₁ - c₁₂)(c₁₁ + 2 c₁₂)), 0, 0)`. -/
theorem theorem5d_ii_cubic_m3m_gap {c11 c12 c44 f11 f12 f44 : ℝ}
    (hc_shear : 0 < c11 - c12) (hc_bulk : 0 < c11 + 2 * c12) (hc44 : 0 < c44) :
    let C := cubicC6 c11 c12 c44
    let fL := cubicFL6 f11 f12 f44
    let S := strainCompatMatrix ![1, 0, 0]
    let Gamma := Sᵀ * C * S
    let B := Sᵀ * fL
    let M_comp := Bᵀ * Gamma⁻¹ * B
    let gap := 2 * (c11 * f12 - c12 * f11) ^ 2 / (c11 * (c11 - c12) * (c11 + 2 * c12))
    C.PosDef ∧ Gamma.PosDef ∧
    M_comp = Matrix.diagonal ![f11 ^ 2 / c11, f44 ^ 2 / c44, f44 ^ 2 / c44] ∧
    fLᵀ * C⁻¹ * fL - M_comp = Matrix.diagonal ![gap, 0, 0] ∧
    0 ≤ gap :=
  Theorem5.theorem5d_ii_cubic_m3m_gap hc_shear hc_bulk hc44

/-- Theorem 5(d)(ii) (library): exact `γ_4 > 0` finite-wavevector instability criterion
`(∃ k ≥ 0, α_eff + g_eff k² + γ_4 k⁴ < 0) ↔ g_eff < -2 √(γ_4 α_eff)`. -/
theorem theorem5d_ii_gamma4_criterion {α_eff g_eff γ4 : ℝ}
    (hα : 0 < α_eff) (hγ4 : 0 < γ4) :
    (∃ k : ℝ, 0 ≤ k ∧ α_eff + g_eff * k ^ 2 + γ4 * k ^ 4 < 0) ↔
      g_eff < -2 * Real.sqrt (γ4 * α_eff) :=
  Theorem5.theorem5d_ii_gamma4_criterion hα hγ4

/-- Theorem 5(d)(iii) (library): exact axial flexoelectric spinodal threshold `K_c(λ₀)`
for the quartic double well with uniform axial depolarization `λ₀`. (The sharp-interface and
diffuse-`H¹` inhomogeneous mechanical-writing barrier inequalities reuse
`bulk_level_crossing_barrier_sharp`, `bulk_level_crossing_barrier`, and
`thin_film_level_crossing_barrier` below; field-to-scalar reduction from `L²` flexo fields
stays outside Lean.) -/
theorem theorem5d_iii_spinodal {β P_s lam0 f_eff K : ℝ}
    (hβ : 0 < β) (hf : f_eff ≠ 0) :
    let W' := fun p : ℝ => β * p ^ 3 - (β * P_s ^ 2 - lam0) * p - f_eff * K
    let W'' := fun p : ℝ => 3 * β * p ^ 2 - (β * P_s ^ 2 - lam0)
    (∀ p, HasDerivAt (axialFlexoPotential β P_s lam0 f_eff K) (W' p) p) ∧
    (β * P_s ^ 2 ≤ lam0 → ∀ p, 0 ≤ W'' p) ∧
    (lam0 < β * P_s ^ 2 →
      let a := β * P_s ^ 2 - lam0
      let Kc := 2 * a ^ (3 / 2 : ℝ) / (3 * Real.sqrt (3 * β) * |f_eff|)
      (∀ p, W' p = 0 → 0 < W'' p → f_eff * K * p < 0 → |K| < Kc) ∧
      (|K| < Kc → 0 < |K| → ∃ p, W' p = 0 ∧ 0 < W'' p ∧ f_eff * K * p < 0)) :=
  Theorem5.theorem5d_iii_spinodal hβ hf

/-! ## Theorem 1 — 3D Depolarization Extinction, Ball Toroidal Vortex & Slab Bounds (Library) -/

/-- Theorem 1(a) (library): first positive zero `β₁₁ ∈ (π/2, 2π/3)` of `j₁'(x) = 0`,
with `β₁₁² < 5` (strictly below the rigid-rotation threshold). -/
theorem exists_unique_beta11 :
    ∃ β11 : ℝ, Real.pi / 2 < β11 ∧ β11 < 2 * Real.pi / 3 ∧
      sphericalBesselJ1Deriv β11 = 0 ∧
      β11 ^ 2 < 5 ∧
      (∀ x : ℝ, 0 < x → x < β11 → 0 < sphericalBesselJ1Deriv x) ∧
      (∀ x : ℝ, β11 < x → x ≤ 2 * Real.pi / 3 → sphericalBesselJ1Deriv x < 0) :=
  Theorem1.exists_unique_beta11

/-- Theorem 1(a) (library): modified spherical Bessel log-derivative
`-s k₁'(s)/k₁(s) = 2 + s² / (1 + s)` (Step 2 of Appendix A.1). -/
theorem modSphericalBesselK1_logDeriv {s : ℝ} (hs : 0 < s) :
    ∃ k1' : ℝ, HasDerivAt modSphericalBesselK1 k1' s ∧
      -s * k1' / modSphericalBesselK1 s = 2 + s ^ 2 / (1 + s) :=
  Theorem1.modSphericalBesselK1_logDeriv hs

/-- Theorem 1(a) (library): exact ball depolarization–gradient Rayleigh infimum
`Λ₁(B_R) = min(λ_unif, g β₁₁² / R²)` conditional on `BallSpectralSetup` (which packages the
mean–fluctuation split, Neumann Poincaré floor, and uniform/toroidal branch realizations from
App. A.1 Steps 2–5 alongside `EXT-01`, `EXT-03`, `EXT-11`, `EXT-12`). -/
theorem theorem1a_ball_eigenvalue {g R lam_unif beta11 : ℝ}
    (hg : 0 < g) (hR : 0 < R) (S : BallSpectralSetup g R lam_unif beta11) :
    let Λ1 := min lam_unif (g * beta11 ^ 2 / R ^ 2)
    (∀ P : S.Field, Λ1 * S.normSq P ≤ g * S.gradSq P + 2 * S.depEnergy P) ∧
    (g * S.gradSq S.unifMode + 2 * S.depEnergy S.unifMode = lam_unif * S.normSq S.unifMode) ∧
    (g * S.gradSq S.vortMode + 2 * S.depEnergy S.vortMode =
      (g * beta11 ^ 2 / R ^ 2) * S.normSq S.vortMode) ∧
    (sInf { r : ℝ | ∃ P : S.Field, 0 < S.normSq P ∧
      r = (g * S.gradSq P + 2 * S.depEnergy P) / S.normSq P } = Λ1) :=
  Theorem1.theorem1a_ball_eigenvalue hg hR S

/-- Theorem 1(a) (library): existence and uniqueness of the Thomas–Fermi crossover radius
`R_*(λ_s) > 0` and closed-form unscreened limit `R_*(∞)`. -/
theorem theorem1a_unique_crossover_radius {g beta11 eps0 eps_b eps_e lam_s : ℝ}
    (hg : 0 < g) (hβ : 0 < beta11) (heps0 : 0 < eps0) (heps_b : 0 < eps_b)
    (heps_e : 0 < eps_e) (hlam : 0 < lam_s) :
    (∃! Rstar : ℝ, 0 < Rstar ∧
      g * beta11 ^ 2 / Rstar ^ 2 = lambdaUnifTF eps0 eps_b eps_e Rstar lam_s) ∧
    (let Rinf := beta11 * Real.sqrt (g * eps0 * (eps_b + 2 * eps_e))
     0 < Rinf ∧ g * beta11 ^ 2 / Rinf ^ 2 = lambdaUnifUnscreened eps0 eps_b eps_e) :=
  Theorem1.theorem1a_unique_crossover_radius hg hβ heps0 heps_b heps_e hlam

/-- Theorem 1(a) (library): algebraic identification of skew-symmetric `3 × 3` matrices with
cross products `r ↦ b × r` (Step 5 of App. A.1; continuum spherical-harmonic boundary reduction
stays outside Lean). -/
theorem theorem1a_skew_cross_product (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ r : Fin 3 → ℝ, dotProduct r (M.mulVec r) = 0) ↔
    ∃! b : Fin 3 → ℝ, ∀ r : Fin 3 → ℝ,
      M.mulVec r = ![b 1 * r 2 - b 2 * r 1, b 2 * r 0 - b 0 * r 2, b 0 * r 1 - b 1 * r 0] :=
  Theorem1.theorem1a_skew_cross_product M

/-- Theorem 1(b) (library): general bounded connected Lipschitz Young-inequality lower bound
Eq. (3.3) (`eq:thm1_lipschitz`) conditional on `LipschitzDepolSetup` (`EXT-01`, `EXT-03`,
plus the paper's `c = (ε₀ ε_b)⁻¹` upper bound and positive `a, b` from Step 6). -/
theorem theorem1b_lipschitz_lower_bound {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hca : a ≤ c)
    (L : LipschitzDepolSetup a b c) :
    0 < lipschitzLowerBound a b c ∧
    ∀ P : L.Field, lipschitzLowerBound a b c * L.normSq P ≤ L.gradEnergy P + L.depBilin P P :=
  Theorem1.theorem1b_lipschitz_lower_bound ha hb hca L

/-- Theorem 1(b) (library): unscreened ellipsoid sharpening Eq. (3.4) (`eq:thm1_ellipsoid`)
under Maxwell orthogonality (`EXT-11`). -/
theorem theorem1b_ellipsoid_lower_bound {a b c : ℝ}
    (L : LipschitzDepolSetup a b c)
    (hMaxwell : ∀ P : L.Field, L.depBilin (L.meanPart P) (L.fluctPart P) = 0) :
    ∀ P : L.Field, min a b * L.normSq P ≤ L.gradEnergy P + L.depBilin P P :=
  Theorem1.theorem1b_ellipsoid_lower_bound L hMaxwell

/-- Theorem 1(c) (library): unique slab root `ω₀(k, h) ∈ (0, π/h)` of Eq. (3.5) and strict
Euler-product lower bound Eq. (3.7). -/
theorem theorem1c_slab_root_and_euler {eps_b eps_e eps_p_k kappa_s_k h k : ℝ}
    (heps_b : 0 < eps_b) (heps_e : 0 < eps_e) (heps_p : 0 < eps_p_k)
    (hkap : 0 < kappa_s_k) (hh : 0 < h) (hk : 0 < k) :
    ∃! ω0 : ℝ, 0 < ω0 ∧ ω0 < Real.pi / h ∧
      ω0 * Real.tan (ω0 * h / 2) = eps_p_k * k ^ 2 / (eps_e * kappa_s_k) ∧
      muMinSlabClosed eps_b eps_e eps_p_k kappa_s_k h k <
        1 / (eps_b + eps_p_k * k ^ 2 / ω0 ^ 2) :=
  Theorem1.theorem1c_slab_root_and_euler heps_b heps_e heps_p hkap hh hk

/-- Theorem 1(c) (library): exact `O(k²)` dispersion curvature `g_∥ - g_*(λ_s, h)` derived
directly from the transcendental slab root equation (`g_in = 0`), plus finite-`k` undercut
when `g_∥ < g_*(λ_s, h)` (App. A.1 Step 10; bridge from full 3D slab eigenvalue to `μ_min`
stays outside Lean). -/
theorem theorem1c_slab_slope_and_undercut_gin0 {eps0 eps_b eps_e alpha_perp lam_s h g_par : ℝ}
    (heps0 : 0 < eps0) (heps_b : 0 < eps_b) (heps_e : 0 < eps_e)
    (ha_perp : 0 < alpha_perp) (hlam : 0 < lam_s) (hh : 0 < h)
    (ω : ℝ → ℝ)
    (hω_pos : ∀ k : ℝ, 0 < k → 0 < ω k)
    (hω_lt : ∀ k : ℝ, 0 < k → ω k < Real.pi / h)
    (hω_root : ∀ k : ℝ, 0 < k →
      ω k * Real.tan (ω k * h / 2) =
        (eps_b + 1 / (eps0 * alpha_perp)) * k ^ 2 / (eps_e * kappaS lam_s k)) :
    let eps_p := eps_b + 1 / (eps0 * alpha_perp)
    let Λ : ℝ → ℝ := fun k => g_par * k ^ 2 + (1 / (eps_b + eps_p * k ^ 2 / (ω k) ^ 2)) / eps0
    let Λ0 : ℝ := (1 / (eps_b + h * eps_e / (2 * lam_s))) / eps0
    Tendsto (fun k : ℝ => (Λ k - Λ0) / k ^ 2) (𝓝[>] 0)
      (𝓝 (g_par - gStarSlab eps0 eps_b eps_e alpha_perp 0 lam_s h)) ∧
    (g_par < gStarSlab eps0 eps_b eps_e alpha_perp 0 lam_s h → ∃ k : ℝ, 0 < k ∧ Λ k < Λ0) :=
  ⟨Theorem1.theorem1c_slab_slope_gin0 heps0 heps_b heps_e ha_perp hlam hh ω hω_pos hω_lt hω_root,
   Theorem1.theorem1c_undercut_from_root heps0 heps_b heps_e ha_perp hlam hh ω hω_pos hω_lt hω_root⟩

/-- Theorem 1(c) (library): exact finite-`g_in` 1D Neumann BVP profile, ODE, Neumann BCs, and
relaxation integral yielding `Θ_slab(s) ∈ (0, 1)` (App. A.1 Step 10). -/
theorem theorem1c_finite_gin_neumann_bvp {g_in alpha_perp h : ℝ}
    (hg : 0 < g_in) (ha : 0 < alpha_perp) (hh : 0 < h) :
    let s := h * Real.sqrt (alpha_perp / g_in)
    let p : ℝ → ℝ := fun ζ => ζ - (h / s) * Real.sinh (s * ζ / h) / Real.cosh (s / 2)
    let p' : ℝ → ℝ := fun ζ => 1 - Real.cosh (s * ζ / h) / Real.cosh (s / 2)
    let p'' : ℝ → ℝ := fun ζ => -(s / h) * Real.sinh (s * ζ / h) / Real.cosh (s / 2)
    0 < thetaSlab s ∧ thetaSlab s < 1 ∧
    (∀ ζ : ℝ, HasDerivAt p (p' ζ) ζ) ∧
    (∀ ζ : ℝ, HasDerivAt p' (p'' ζ) ζ) ∧
    (∀ ζ : ℝ, -g_in * p'' ζ + alpha_perp * p ζ = alpha_perp * ζ) ∧
    p' (-h / 2) = 0 ∧ p' (h / 2) = 0 ∧
    (∫ ζ in (-h / 2)..(h / 2), ζ * p ζ) = (h ^ 3 / 12) * thetaSlab s := by
  have hs : 0 < h * Real.sqrt (alpha_perp / g_in) := by positivity
  have ht := Theorem1.thetaSlab_mem_Ioo hs
  have hb := Theorem1.theorem1c_finite_gin_neumann_bvp hg ha hh
  exact ⟨ht.1, ht.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2⟩

/-! ## Theorem 2 — 3D Negative-Capacitance Regime Trichotomy & Multidomain Ceiling (Library) -/

/-- Theorem 2(a) (library): unique `ω₀(k)` satisfying `(0, π / (2 t_F))`, Eq. (4.1), and the
strict Euler-product lower bound Eq. (4.3) (strict `t_D`-monotonicity of `μ_min^NC` is proved
separately in `Theorem2NC.lean`). -/
theorem theorem2a_bilayer_root_and_euler {eps_b eps_D eps_p_k t_F t_D k : ℝ}
    (heps_b : 0 < eps_b) (heps_D : 0 < eps_D) (heps_p : 0 < eps_p_k)
    (htF : 0 < t_F) (htD : 0 < t_D) (hk : 0 < k) :
    ∃! ω0 : ℝ, 0 < ω0 ∧ ω0 < Real.pi / (2 * t_F) ∧
      ω0 * Real.tan (ω0 * t_F) = (eps_p_k / eps_D) * k * Real.tanh (k * t_D) ∧
      muMinNCClosed eps_b eps_D eps_p_k t_F t_D k <
        1 / (eps_b + eps_p_k * k ^ 2 / ω0 ^ 2) :=
  Theorem2.theorem2a_bilayer_root_and_euler heps_b heps_D heps_p htF htD hk

/-- Theorem 2(a) (library): explicit positive lower bound on `t_F^low` via `u coth u ≤ 1 + u²/3`
and `Θ(s) ∈ (3/4, 1)`. -/
theorem theorem2a_tFlow_lower_bound {eps0 eps_b eps_p eps_D alpha_z_abs g_par t_F k : ℝ}
    (heps0 : 0 < eps0) (heps_b : 0 < eps_b) (heps_p : 0 < eps_p) (heps_D : 0 < eps_D)
    (hα : 0 < alpha_z_abs) (hg : 0 < g_par) (htF : 0 < t_F) (hk : 0 < k)
    (hη : eps0 * eps_b * alpha_z_abs < 1)
    (htF_le : g_par ≥ eps0 * alpha_z_abs ^ 2 * t_F ^ 2 *
      ((4 / Real.pi ^ 2) * eps_p + eps0 * alpha_z_abs * eps_D ^ 2 / (3 * (1 - eps0 * eps_b * alpha_z_abs)))) :
    let t_Dc := (eps0 * alpha_z_abs * eps_D / (1 - eps0 * eps_b * alpha_z_abs)) * t_F
    alpha_z_abs ≤ g_par * k ^ 2 + muMinNCClosed eps_b eps_D eps_p t_F t_Dc k / eps0 :=
  Theorem2.theorem2a_tFlow_lower_bound heps0 heps_b heps_p heps_D hα hg htF hk hη htF_le

/-- Theorem 2(a) (library): universal `g_in = 0` critical background factor
`η_b^crit ∈ (0.9724, 0.9725)` forcing `Λ_NC^LB(t_F^*, ∞) / |α_z| > 1` (`t_F^* < t_F^NC`)
for all `Δ ≥ 0, q ≥ 0`. -/
theorem theorem2a_universal_etaBCrit :
    (0.9724 : ℝ) < etaBCrit ∧ etaBCrit < (0.9725 : ℝ) ∧
    ∀ {η_b Δ q : ℝ}, 0 < η_b → η_b < etaBCrit → 0 ≤ Δ → 0 ≤ q →
      let sinφ := Real.sqrt (Δ / (1 + Δ))
      let cosφ := Real.sqrt (1 / (1 + Δ))
      1 < q ^ 2 + (η_b + Real.sqrt (3 * (1 - η_b)) * q * sinφ +
        (12 / Real.pi ^ 2) * q ^ 2 * cosφ ^ 2)⁻¹ :=
  Theorem2.theorem2a_universal_etaBCrit

/-- Theorem 2(a) (library): exact `O(k²)` bilayer slope `g_∥ - g_*^NC` and `t_F > t_F^*`
undercut derived directly from the transcendental bilayer root equation (`g_in = 0`).
Note: linking the full variational eigenvalue `Λ_NC` to the `g_z = 0` lower root expression
remains outside Lean. -/
theorem theorem2a_bilayer_slope_and_tFstar_undercut {eps0 eps_b eps_D eps_p alpha_z_abs g_par t_F : ℝ}
    (heps0 : 0 < eps0) (heps_b : 0 < eps_b) (heps_D : 0 < eps_D) (heps_p : 0 < eps_p)
    (ha : 0 < alpha_z_abs) (hη : eps0 * eps_b * alpha_z_abs < 1)
    (hg : 0 < g_par) (htF : 0 < t_F)
    (htF_gt : 1 / alpha_z_abs *
        Real.sqrt (3 * g_par / (eps0 * (eps_p + eps0 * alpha_z_abs * eps_D ^ 2 / (1 - eps0 * eps_b * alpha_z_abs)))) < t_F)
    (ω : ℝ → ℝ)
    (hω_pos : ∀ k : ℝ, 0 < k → 0 < ω k)
    (hω_lt : ∀ k : ℝ, 0 < k → ω k < Real.pi / (2 * t_F))
    (hω_root : ∀ k : ℝ, 0 < k →
      ω k * Real.tan (ω k * t_F) =
        (eps_p / eps_D) * k * Real.tanh (k * ((eps0 * alpha_z_abs * eps_D / (1 - eps0 * eps_b * alpha_z_abs)) * t_F))) :
    let t_Dc := (eps0 * alpha_z_abs * eps_D / (1 - eps0 * eps_b * alpha_z_abs)) * t_F
    let Λ : ℝ → ℝ := fun k => g_par * k ^ 2 + (1 / (eps_b + eps_p * k ^ 2 / (ω k) ^ 2)) / eps0
    let Λ0 : ℝ := (1 / (eps_b + eps_D * t_F / t_Dc)) / eps0
    let gStarNC : ℝ := t_Dc ^ 2 * t_F * (eps_D * t_Dc + eps_p * t_F) /
      (3 * eps0 * (eps_D * t_F + eps_b * t_Dc) ^ 2)
    Tendsto (fun k : ℝ => (Λ k - Λ0) / k ^ 2) (𝓝[>] 0) (𝓝 (g_par - gStarNC)) ∧
    ∃ k : ℝ, 0 < k ∧
      g_par * k ^ 2 + (1 / (eps_b + eps_p * k ^ 2 / (ω k) ^ 2)) / eps0 < alpha_z_abs :=
  ⟨Theorem2.theorem2a_bilayer_slope_gin0 heps0 heps_b heps_D heps_p htF
      (by have : 0 < 1 - eps0 * eps_b * alpha_z_abs := sub_pos.mpr hη; positivity)
      ω hω_pos hω_lt hω_root,
   Theorem2.theorem2a_tFstar_undercut_from_root heps0 heps_b heps_D heps_p ha hη hg htF htF_gt ω hω_pos hω_lt hω_root⟩

/-- Theorem 2(a) (library): Regime (ii) unique threshold `t_{D,min}^{3D} > t_{D,c}^{1D}` and
finite amplification cap Eq. (4.5) (`eq:thm2_Amax`) from continuity, strict `t_D`-monotonicity,
and crossing signs (continuum proof of continuity and strict `t_D`-monotonicity of the full
3D variational eigenvalue `Λ_NC` in App. A.2 Step 1b stays outside Lean). -/
theorem theorem2a_unique_tDmin_and_cap {Λ : ℝ → ℝ} {alpha_z_abs t_Dc : ℝ}
    (htDc : 0 < t_Dc)
    (hcont : ContinuousOn Λ (Set.Ioi 0))
    (hmono : StrictMonoOn Λ (Set.Ioi 0))
    (hlow : Λ t_Dc < alpha_z_abs)
    (hhi : ∃ t_hi : ℝ, t_Dc < t_hi ∧ alpha_z_abs < Λ t_hi) :
    ∃! t_Dmin : ℝ, t_Dc < t_Dmin ∧ Λ t_Dmin = alpha_z_abs ∧
      (∀ t_D : ℝ, 0 < t_D → t_D < t_Dmin → Λ t_D < alpha_z_abs) ∧
      (∀ t_D : ℝ, t_Dmin < t_D → alpha_z_abs < Λ t_D ∧
        ampDF t_D t_Dc < t_Dmin / (t_Dmin - t_Dc)) :=
  Theorem2.theorem2a_unique_tDmin_and_cap htDc hcont hmono hlow hhi

/-- Theorem 2(b) (library): exact convex even Legendre energy-equivalent capacitance identity
Eqs. (4.7)–(4.8) (taking the Thomson-dual splitting `e_tot(D) = D²/(2 C_D) + e_FE(D)`, evenness,
convexity on `[-P_s, P_s]`, and endpoint `e_FE(P_s) = 0` from App. A.2 Step 3 and `EXT-07`). -/
theorem theorem2b_legendre_capacitance {C_D P_s : ℝ} (hCD : 0 < C_D) (hPs : 0 < P_s)
    {e_tot e_FE : ℝ → ℝ}
    (hsplit : ∀ D, e_tot D = D ^ 2 / (2 * C_D) + e_FE D)
    (heven : ∀ D, e_tot (-D) = e_tot D)
    (hconv : ConvexOn ℝ (Set.Icc (-P_s) P_s) e_tot)
    (hPs0 : e_FE P_s = 0) :
    let E_tot := e_tot P_s - e_tot 0
    0 ≤ E_tot ∧
    2 * C_D * E_tot = P_s ^ 2 - 2 * C_D * e_FE 0 ∧
    2 * C_D * e_FE 0 ≤ P_s ^ 2 ∧
    (2 * C_D * e_FE 0 < P_s ^ 2 →
      let C_eff := P_s ^ 2 / (2 * E_tot)
      1 / C_eff = 1 / C_D - 2 * e_FE 0 / P_s ^ 2 ∧
      C_eff / C_D = 1 / (1 - 2 * C_D * e_FE 0 / P_s ^ 2)) :=
  Theorem2.theorem2b_legendre_capacitance hCD hPs hsplit heven hconv hPs0

/-- Theorem 2(b) (library): exact Voigt 2D-clamped intra-wall elastic stiffness excess
`Δ_el^wall = vᵀ C_ff v` with `v = q_f + C_ff⁻¹ C_fc q_c` (plus orthorhombic and cubic
reductions proved in `Theorem2NC`). -/
theorem theorem2b_voigt_clamped_excess (d : VoigtClampedData) (e_c_sub : Fin 3 → ℝ) (P_s Pz : ℝ) :
    let e_f_opt : ℝ → Fin 3 → ℝ := fun p =>
      (p ^ 2) • d.q_f - d.C_ff⁻¹.mulVec (d.C_fc.mulVec (e_c_sub - (p ^ 2) • d.q_c))
    0 ≤ d.deltaElWall ∧
    (∀ e_f : Fin 3 → ℝ, d.elasticDensity e_c_sub (e_f_opt Pz) Pz ≤ d.elasticDensity e_c_sub e_f Pz) ∧
    d.elasticDensity e_c_sub (e_f_opt P_s) Pz - d.elasticDensity e_c_sub (e_f_opt Pz) Pz =
      (1 / 2) * d.deltaElWall * (Pz ^ 2 - P_s ^ 2) ^ 2 :=
  Theorem2.theorem2b_voigt_clamped_excess d e_c_sub P_s Pz

/-- Theorem 2(b) (library): exact sine-ramp wall and Kittel period optimization Eq. (4.9),
and flat-band limit `lim_{g_∥ → 0⁺} C_eff / C_D = 1`. -/
theorem theorem2b_sine_ramp_kittel_and_flat_band {C_D g_par beta_wall P_s c_K t_F : ℝ}
    (hCD : 0 < C_D) (hg : 0 < g_par) (hβ : 0 < beta_wall) (hPs : 0 < P_s)
    (hcK : 0 < c_K) (htF : 0 < t_F)
    {e_FE : ℝ → ℝ}
    (he_nn : ∀ g : ℝ, 0 < g → 0 ≤ e_FE g)
    (he_le : ∀ g : ℝ, 0 < g →
      e_FE g ≤ kittelUpper (sigmaSin g beta_wall P_s) (deltaStar g beta_wall P_s) c_K P_s t_F) :
    let σ := sigmaSin g_par beta_wall P_s
    let δstar := deltaStar g_par beta_wall P_s
    let wallE : ℝ → ℝ := fun δ => Real.pi ^ 2 * g_par * P_s ^ 2 / (8 * δ) +
      3 * beta_wall * P_s ^ 4 * δ / 16
    let kittelE : ℝ → ℝ := fun d => σ * t_F / d + c_K * P_s ^ 2 * d
    (wallE δstar = σ ∧ ∀ δ : ℝ, 0 < δ → σ ≤ wallE δ) ∧
    (∃ d : ℝ, 2 * δstar ≤ d ∧ kittelE d = kittelUpper σ δstar c_K P_s t_F) ∧
    (∀ d : ℝ, 2 * δstar ≤ d → kittelUpper σ δstar c_K P_s t_F ≤ kittelE d) ∧
    Tendsto (fun g => 1 / (1 - 2 * C_D * e_FE g / P_s ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  have hk := Theorem2.theorem2b_sine_ramp_kittel hg hβ hPs hcK htF
  have hf := Theorem2.theorem2b_flat_band_limit hCD hβ hPs hcK htF he_nn he_le
  exact ⟨hk.1, hk.2.1, hk.2.2, hf⟩

/-! ## Theorem 3 — Diffuse-`H¹` 3D Switching Lower Bounds & 3D Kittel Antiferroelectrics (Library) -/

/-- Theorem 3(a) (library): explicit anisotropic Fourier–BV–`H⁻¹` interpolation inequality Eq. (5.1)
and `E_tot` bound Eq. (5.2) with exact constants `c₀` and `K₁` (taking the 3-region Fourier
split `hsplit` from App. A.3 Steps 1–2 and `EXT-04`, `EXT-06`). -/
theorem theorem3a_fourier_bv_interp_and_Etot {M1 M2 Per D_rho rho σ_eff κ_eff : ℝ}
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hPer : 0 ≤ Per) (hD : 0 ≤ D_rho)
    (hrho : 0 < rho) (hσ : 0 < σ_eff) (hκ : 0 < κ_eff)
    (hsplit : ∀ R S : ℝ, 0 < R → 0 < S →
      M2 ≤ (kappa1Const * Per) / R + (rho + R ^ 2 / S ^ 2) * D_rho +
        (R ^ 2 * S / (4 * Real.pi ^ 2)) * M1 ^ 2) :
    let E_tot := σ_eff * Per + κ_eff * D_rho
    c0Const * (max (M2 - rho * D_rho) 0) ^ 9 ≤ Per ^ 6 * D_rho * M1 ^ 4 ∧
    M2 ≤ (rho / κ_eff) * E_tot +
      K1Const * (M1 ^ ((4 : ℝ) / 9) / (σ_eff ^ ((2 : ℝ) / 3) * κ_eff ^ ((1 : ℝ) / 9))) *
        E_tot ^ ((7 : ℝ) / 9) := by
  have h1 := Theorem3.theorem3a_fourier_bv_interp hM1 hM2 hPer hD hrho hsplit
  exact ⟨h1, Theorem3.theorem3a_Etot_bound hM1 hPer hD hrho hσ hκ h1⟩

/-- Theorem 3(a) (library): sharp-interface 3D Landauer barrier Eq. (5.3) (`eq:thm3_sharp`,
also covering Theorem 5(d)(iii)(A) bulk sharp mechanical writing) with the exact `(7/5)` split
on the full sharp field range `0 < E < 5 P_s / (7 ε₀ ε_b)` and exact constant `c3DSharpConst`
(taking the field-to-scalar interpolation estimate `hinterp` from App. A.3 Step 2). -/
theorem bulk_level_crossing_barrier_sharp {P_s E σ_DW eps0 eps_b eps_p : ℝ}
    (hPs : 0 < P_s) (hE : 0 < E) (hσ : 0 < σ_DW)
    (heps0 : 0 < eps0) (heps_b : 0 < eps_b) (heps_p : 0 < eps_p)
    (hfield : 7 * eps0 * eps_b * E / (5 * P_s) < 1)
    {v E_tot ΔF : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Set.Icc 0 1))
    (hE_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ E_tot t)
    (hΔF_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, E_tot t - 2 * P_s * E * v t ≤ ΔF t)
    (hinterp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let κ_d := 2 * P_s ^ 2 / (eps0 * eps_p)
      let rho := eps_b / eps_p
      v t ≤ (rho / κ_d) * E_tot t +
        K1Const * (v t ^ ((4 : ℝ) / 9) / (σ_DW ^ ((2 : ℝ) / 3) * κ_d ^ ((1 : ℝ) / 9))) *
          E_tot t ^ ((7 : ℝ) / 9)) :
    let Δf := 2 * P_s * E
    let κ_d := 2 * P_s ^ 2 / (eps0 * eps_p)
    let γ_sharp := 7 * eps0 * eps_b * E / (5 * P_s)
    let A_sharp := (1 - γ_sharp) ^ ((9 : ℝ) / 7) * K1Const ^ (-(9 : ℝ) / 7) *
      σ_DW ^ ((6 : ℝ) / 7) * κ_d ^ ((1 : ℝ) / 7)
    let vstar := (5 * A_sharp / (7 * Δf)) ^ ((7 : ℝ) / 2)
    let barrier := c3DSharpConst * (1 - γ_sharp) ^ ((9 : ℝ) / 2) *
      (σ_DW ^ 3 / (P_s ^ ((3 : ℝ) / 2) * (eps0 * eps_p) ^ ((1 : ℝ) / 2) * E ^ ((5 : ℝ) / 2)))
    0 < vstar ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < v t → v t ≤ vstar → 0 < ΔF t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, v t = vstar → barrier ≤ ΔF t) ∧
    (v 0 ≤ vstar → vstar ≤ v 1 → ∃ t ∈ Set.Icc (0 : ℝ) 1, barrier ≤ ΔF t) :=
  Theorem3.bulk_level_crossing_barrier_sharp hPs hE hσ heps0 heps_b heps_p hfield
    hv_cont hE_nn hΔF_ge hinterp

/-- Theorem 3(a) (library): diffuse-`H¹` 3D Landauer barrier Eq. (5.5) (`eq:thm3_diffuse`,
also covering Theorem 5(d)(iii)(B) diffuse bulk mechanical writing) with exact `2 Δf v` split
(taking the field-to-scalar Modica–Mortola/Schur reduction `hM1_bound`, `hinterp` from App. A.3
Step 3 and `EXT-04`). -/
theorem bulk_level_crossing_barrier {Δf γ1 γ2 σ_eff κ_eff rho : ℝ}
    (hΔf : 0 < Δf) (hγ1 : 0 < γ1) (hγ2_lt : γ2 < 1)
    (hσ : 0 < σ_eff) (hκ : 0 < κ_eff) (hrho : 0 < rho)
    (hγ2_eq : 2 * Δf * (rho / κ_eff) = γ2)
    {v M1 E_pos ΔF : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Set.Icc 0 1))
    (hv_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ v t)
    (hE_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ E_pos t)
    (hΔF_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, E_pos t - Δf * v t ≤ ΔF t)
    (hM1_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, E_pos t < 2 * Δf * v t → M1 t ≤ γ1 * v t)
    (hM1_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ M1 t)
    (hinterp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      v t ≤ (rho / κ_eff) * E_pos t +
        K1Const * (M1 t ^ ((4 : ℝ) / 9) / (σ_eff ^ ((2 : ℝ) / 3) * κ_eff ^ ((1 : ℝ) / 9))) *
          E_pos t ^ ((7 : ℝ) / 9)) :
    let A_diff := (1 - γ2) ^ ((9 : ℝ) / 7) * γ1 ^ (-(4 : ℝ) / 7) * K1Const ^ (-(9 : ℝ) / 7) *
      σ_eff ^ ((6 : ℝ) / 7) * κ_eff ^ ((1 : ℝ) / 7)
    let vstar := (5 * A_diff / (7 * Δf)) ^ ((7 : ℝ) / 2)
    let barrier := (2 * (5 : ℝ) ^ ((5 : ℝ) / 2)) / ((7 : ℝ) ^ ((7 : ℝ) / 2) * K1Const ^ ((9 : ℝ) / 2)) *
      ((1 - γ2) ^ ((9 : ℝ) / 2) / γ1 ^ 2) * (σ_eff ^ 3 * κ_eff ^ ((1 : ℝ) / 2) / Δf ^ ((5 : ℝ) / 2))
    0 < vstar ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < v t → v t ≤ vstar → 0 < ΔF t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, v t = vstar → barrier ≤ ΔF t) ∧
    (v 0 ≤ vstar → vstar ≤ v 1 → ∃ t ∈ Set.Icc (0 : ℝ) 1, barrier ≤ ΔF t) :=
  Theorem3.bulk_level_crossing_barrier hΔf hγ1 hγ2_lt hσ hκ hrho hγ2_eq
    hv_cont hv_nn hE_nn hΔF_ge hM1_bound hM1_nn hinterp

/-- Theorem 3(b) (library): shorted thin-film interpolation Eq. (5.6) (`eq:thm3_slab`, taking
the mirror-image Fourier/2D-isoperimetric split `hsplit` from App. A.3 Step 5 and `EXT-05`). -/
theorem theorem3b_thin_film_interp {M2 Per D_rho rho h : ℝ}
    (hPer : 0 ≤ Per) (hD : 0 ≤ D_rho) (hrho : 0 < rho) (hh : 0 < h)
    (hsplit : ∀ R : ℝ, 0 < R →
      M2 ≤ Per ^ 2 / (4 * Real.pi * h) + (kappa1Const / R) * Per +
        (rho + h ^ 2 * R ^ 2 / Real.pi ^ 2) * D_rho) :
    M2 ≤ Per ^ 2 / (4 * Real.pi * h) + rho * D_rho +
      (3 * kappa1Const ^ ((2 : ℝ) / 3) / ((2 : ℝ) ^ ((2 : ℝ) / 3) * Real.pi ^ ((2 : ℝ) / 3))) *
        h ^ ((2 : ℝ) / 3) * Per ^ ((2 : ℝ) / 3) * D_rho ^ ((1 : ℝ) / 3) :=
  Theorem3.theorem3b_thin_film_interp hPer hD hrho hh hsplit

/-- Theorem 3(b) (library): shorted thin-film `h / E` level-crossing barrier Eq. (5.8)
(also covering Theorem 5(d)(iii)(A)–(B) thin-film mechanical writing). -/
theorem thin_film_level_crossing_barrier {a b Δf δ_s : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hΔf : 0 < Δf) (hδ_pos : 0 < δ_s)
    (hbΔf : b * Δf ≤ 1 - δ_s)
    {v E_tot ΔF : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Set.Icc 0 1))
    (hE_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ E_tot t)
    (hΔF_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, E_tot t - Δf * v t ≤ ΔF t)
    (hquad : ∀ t ∈ Set.Icc (0 : ℝ) 1, v t ≤ a * (E_tot t) ^ 2 + b * E_tot t) :
    let ustar := δ_s / (2 * a * Δf)
    let vstar := a * ustar ^ 2 + b * ustar
    let barrier := δ_s ^ 2 / (4 * a * Δf)
    0 < vstar ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < v t → v t ≤ vstar → 0 < ΔF t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, v t = vstar → barrier ≤ ΔF t) ∧
    (v 0 ≤ vstar → vstar ≤ v 1 → ∃ t ∈ Set.Icc (0 : ℝ) 1, barrier ≤ ΔF t) :=
  Theorem3.thin_film_level_crossing_barrier ha hb hΔf hδ_pos hbΔf hv_cont hE_nn hΔF_ge hquad

/-- Theorem 3(c)(i) (library): exact 3D Kittel AFE zero-field antipolar protection identity
(`w_AFE(P, Q) ≥ e_AFE(0)` with equality iff `P = 0` and `|Q|² = |α_Q| / β₁`). -/
theorem theorem3c_i_afe_protection {alpha_P alpha_Q beta1 beta2 : ℝ}
    (hαQ : alpha_Q < 0) (hαdiff : 0 < alpha_P - alpha_Q)
    (hβ1 : 0 < beta1) (hβdiff : beta1 < beta2)
    (P Q : Fin 3 → ℝ) :
    wAFE alpha_P alpha_Q beta1 beta2 P Q - eAFE0 alpha_Q beta1 =
      ((alpha_P - alpha_Q) / 2) * dotProduct P P +
      (beta1 / 4) * (dotProduct P P + dotProduct Q Q - (-alpha_Q) / beta1) ^ 2 +
      ((beta2 - beta1) / 2) * dotProduct P P * dotProduct Q Q ∧
    eAFE0 alpha_Q beta1 ≤ wAFE alpha_P alpha_Q beta1 beta2 P Q ∧
    (wAFE alpha_P alpha_Q beta1 beta2 P Q = eAFE0 alpha_Q beta1 ↔
      P = 0 ∧ dotProduct Q Q = (-alpha_Q) / beta1) :=
  Theorem3.theorem3c_i_afe_protection hαQ hαdiff hβ1 hβdiff P Q

/-- Theorem 3(c)(ii) (library): uniform-axial AFE branch gap, tricritical curvature sign,
and pointwise Clapeyron–envelope derivative Eq. (5.9) with derivative signs given ordered
differentiable coexisting stationary branches with positive stiffnesses (existence stays outside
Lean). -/
theorem theorem3c_ii_afe_clapeyron {alpha_P alpha_Q beta1 beta2 : ℝ}
    (hαQ : alpha_Q < 0) (hαdiff : 0 < alpha_P - alpha_Q)
    (hβ1 : 0 < beta1) (hβdiff : beta1 < beta2) :
    let P0 := Real.sqrt (|alpha_Q| / beta2)
    (∀ lam0 P : ℝ,
      eAxialFE alpha_P beta1 lam0 P - eAxialAFERed alpha_P alpha_Q beta1 beta2 lam0 P =
        (|alpha_Q| - beta2 * P ^ 2) ^ 2 / (4 * beta1)) ∧
    (∀ lam0 : ℝ,
      (alpha_P + lam0 + (beta2 / beta1) * |alpha_Q|) -
        3 * ((beta2 ^ 2 - beta1 ^ 2) / beta1) * P0 ^ 2 =
      lam0 - lambda0Tricrit alpha_P alpha_Q beta1 beta2) ∧
    (∀ {E_AF P_FE P_AFE : ℝ → ℝ} {lam0 : ℝ},
      P_AFE lam0 < P_FE lam0 →
      HasDerivAt E_AF (deriv E_AF lam0) lam0 →
      HasDerivAt P_FE (deriv P_FE lam0) lam0 →
      HasDerivAt P_AFE (deriv P_AFE lam0) lam0 →
      (∀ᶠ l in 𝓝 lam0, eAxialFE alpha_P beta1 l (P_FE l) - E_AF l * P_FE l =
            eAxialAFERed alpha_P alpha_Q beta1 beta2 l (P_AFE l) - E_AF l * P_AFE l) →
      (∀ᶠ l in 𝓝 lam0, (alpha_P + l) * P_FE l + beta1 * (P_FE l) ^ 3 = E_AF l) →
      (∀ᶠ l in 𝓝 lam0, (alpha_P + l + (beta2 / beta1) * |alpha_Q|) * P_AFE l -
            ((beta2 ^ 2 - beta1 ^ 2) / beta1) * (P_AFE l) ^ 3 = E_AF l) →
      0 < (alpha_P + lam0) + 3 * beta1 * (P_FE lam0) ^ 2 →
      0 < (alpha_P + lam0 + (beta2 / beta1) * |alpha_Q|) -
            3 * ((beta2 ^ 2 - beta1 ^ 2) / beta1) * (P_AFE lam0) ^ 2 →
      deriv E_AF lam0 = (P_FE lam0 + P_AFE lam0) / 2 ∧
      deriv P_FE lam0 < 0 ∧
      0 < deriv P_AFE lam0) :=
  Theorem3.theorem3c_ii_afe_clapeyron hαQ hαdiff hβ1 hβdiff

/-- Theorem 3(c)(ii) (library): exact two-sided finite-`λ₀` coexistence shift enclosure Eq. (5.10). -/
theorem theorem3c_ii_afe_shift_enclosure {lam0 : ℝ} (hlam : 0 ≤ lam0)
    {E_AF P_FE P_AFE : ℝ → ℝ}
    (hderiv : ∀ l ∈ Set.Icc (0 : ℝ) lam0, HasDerivAt E_AF ((P_FE l + P_AFE l) / 2) l)
    (hPFE_anti : AntitoneOn P_FE (Set.Icc 0 lam0))
    (hPAFE_mono : MonotoneOn P_AFE (Set.Icc 0 lam0)) :
    (lam0 / 2) * (P_FE lam0 + P_AFE 0) ≤ E_AF lam0 - E_AF 0 ∧
    E_AF lam0 - E_AF 0 ≤ (lam0 / 2) * (P_FE 0 + P_AFE lam0) :=
  Theorem3.theorem3c_ii_afe_shift_enclosure hlam hderiv hPFE_anti hPAFE_mono

/-- Theorem 3(c)(iii) (library): passive isothermal AFE unloading work ceiling and
Thomas–Fermi terminal displacement-work identity. -/
theorem theorem3c_iii_unloading_ceiling {alpha_P alpha_Q beta1 lam0 eps0 eps_b T P_max : ℝ}
    (hβ1 : 0 < beta1) (hT : 0 ≤ T)
    {e_path E_path P_path Pdot_path Eapp_path Eapp_dot : ℝ → ℝ}
    (he_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt e_path (deriv e_path t) t)
    (he_int : IntervalIntegrable (deriv e_path) MeasureTheory.volume 0 T)
    (hEP_int : IntervalIntegrable (fun t => E_path t * Pdot_path t) MeasureTheory.volume 0 T)
    (hdiss : ∀ t ∈ Set.Icc (0 : ℝ) T, deriv e_path t ≤ E_path t * Pdot_path t)
    (hstart : e_path 0 ≤ eAxialFE alpha_P beta1 lam0 P_max)
    (hend : eAFE0 alpha_Q beta1 ≤ e_path T)
    (hEapp_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt Eapp_path (Eapp_dot t) t)
    (hEapp_int : IntervalIntegrable (fun t => Eapp_path t * Eapp_dot t) MeasureTheory.volume 0 T)
    (hE_eff : ∀ t, E_path t = (1 - eps0 * eps_b * lam0) * Eapp_path t) :
    let W_rec := -(∫ t in (0 : ℝ)..T, E_path t * Pdot_path t)
    let W_term := -(∫ t in (0 : ℝ)..T, Eapp_path t *
      ((1 - eps0 * eps_b * lam0) * (Pdot_path t + eps0 * eps_b * Eapp_dot t)))
    W_rec ≤ e_path 0 - eAFE0 alpha_Q beta1 ∧
    e_path 0 - eAFE0 alpha_Q beta1 ≤
      ((alpha_P + lam0) / 2) * P_max ^ 2 + (beta1 / 4) * P_max ^ 4 + alpha_Q ^ 2 / (4 * beta1) ∧
    W_term = W_rec + (1 / 2) * eps0 * eps_b * (1 - eps0 * eps_b * lam0) *
      ((Eapp_path 0) ^ 2 - (Eapp_path T) ^ 2) :=
  Theorem3.theorem3c_iii_unloading_ceiling hβ1 hT he_deriv he_int hEP_int hdiss hstart hend
    hEapp_deriv hEapp_int hE_eff (_P_path := P_path)

/-! ## Theorem 4 — Polar Skyrmions, Lateral Derrick–Pohozaev Virial & Variational Bounds (Library) -/

/-- Theorem 4(a)(i) (library): 3D bulk Derrick–Pohozaev scaling no-go identity
`E_∇ + 3 (E_bulk + E_dep) = 0` forcing all three terms to vanish (continuum dilation scaling
from App. A.4 Step 1 stays outside Lean). -/
theorem theorem4a_i_bulk_nogo {E_grad E_bulk E_dep : ℝ}
    (hgrad : 0 ≤ E_grad) (hbulk : 0 ≤ E_bulk) (hdep : 0 ≤ E_dep)
    (hstat : HasDerivAt (fun lam : ℝ => lam * E_grad + lam ^ 3 * (E_bulk + E_dep)) 0 1) :
    E_grad + 3 * (E_bulk + E_dep) = 0 ∧ E_grad = 0 ∧ E_bulk = 0 ∧ E_dep = 0 :=
  Theorem4.theorem4a_i_bulk_nogo hgrad hbulk hdep hstat

/-- Theorem 4(a)(ii) (library): lateral slab Derrick–Pohozaev virial Eq. (6.2). -/
theorem theorem4a_ii_lateral_virial {E_grad_perp E_grad_z E_bulk_eff I_stray' : ℝ}
    {I_stray : ℝ → ℝ}
    (hI : HasDerivAt I_stray I_stray' 1)
    (hstat : HasDerivAt
      (fun lam : ℝ => E_grad_perp + lam ^ 2 * (E_grad_z + E_bulk_eff) - I_stray lam) 0 1) :
    2 * (E_grad_z + E_bulk_eff) = I_stray' :=
  Theorem4.theorem4a_ii_lateral_virial hI hstat

/-- Theorem 4(a)(iii) (library): exact shorted-slab Fourier mode lateral-virial derivative
Eq. (6.3) (`eq:thm4_shorted`) and nonnegativity for `v = 0` (`z`-uniform / uniaxial) and
`u = 0` (pure Bloch) (the scalar no-go consequence is proved separately in
`Theorem4.theorem4a_iii_shorted_nogo`). -/
theorem theorem4a_iii_shorted_mode_virial {k kz : ℝ} (hkz : 0 < k ^ 2 + kz ^ 2) (u v : ℂ) :
    HasDerivAt
      (fun lam : ℝ => lam ^ 2 * Complex.normSq (u + (lam : ℂ) * v) / (k ^ 2 + lam ^ 2 * kz ^ 2))
      (shortedModeVirial k kz u v) 1 ∧
    (v = 0 → shortedModeVirial k kz u v = 2 * k ^ 2 * Complex.normSq u / (k ^ 2 + kz ^ 2) ^ 2 ∧
      0 ≤ shortedModeVirial k kz u v) ∧
    (u = 0 → shortedModeVirial k kz u v = 2 * (2 * k ^ 2 + kz ^ 2) * Complex.normSq v / (k ^ 2 + kz ^ 2) ^ 2 ∧
      0 ≤ shortedModeVirial k kz u v) :=
  Theorem4.theorem4a_iii_shorted_mode_virial hkz u v

/-- Theorem 4(b) (library): strict monotonicity of the uniform-`z` stray-field weight `w(k)`
and sharp-interface axisymmetric bubble collapse ceiling Eq. (6.5) (`eq:thm4_Ecol`) (taking
the Hankel-transform equilibrium identity and integral bound `I_J0 < λ₀` from App. A.4 Step 3
and `EXT-12`). -/
theorem theorem4b_bubble_equilibrium_ceiling {eps0 eps_b eps_e lam_s h P_s σ_DW R_eq E I_J0 : ℝ}
    (heps0 : 0 < eps0) (heps_b : 0 < eps_b) (heps_e : 0 < eps_e)
    (hlam_s : 0 < lam_s) (hh : 0 < h)
    (hPs : 0 < P_s) (hσ : 0 < σ_DW) (hR : 0 < R_eq) :
    let lam0 := 1 / (eps0 * (eps_b + h / (2 * (lam_s / eps_e))))
    let w := fun k : ℝ => lam0 - lambdaDepUnifZ eps0 eps_b eps_e lam_s h k
    StrictMonoOn w (Set.Ioi 0) ∧
    (σ_DW / R_eq + 2 * P_s * E = 2 * P_s ^ 2 * I_J0 →
      I_J0 < lam0 →
      E < lam0 * P_s - σ_DW / (2 * P_s * R_eq) ∧
      lam0 * P_s - σ_DW / (2 * P_s * R_eq) < lam0 * P_s) :=
  Theorem4.theorem4b_bubble_equilibrium_ceiling heps0 heps_b heps_e hlam_s hh hPs hσ hR

/-- Theorem 4(c)(i)–(iii) (library): uniform monodomain energy, polar-vortex array condensation
threshold `α_⊥^onset(h)` Eq. (6.6), and two-surface Kittel-stripe enclosure Eqs. (6.7)–(6.8). -/
theorem theorem4c_variational_phase_bounds
    {alpha_z_abs alpha_perp lam0 Λ_LB g beta σ δstar c_K_slab P_s h : ℝ}
    (hαz : 0 < alpha_z_abs) (hαp : 0 < alpha_perp) (hg : 0 < g) (hβ : 0 < beta)
    (hσ : 0 < σ) (hδ : 0 < δstar) (hcK : 0 < c_K_slab) (hPs : 0 < P_s) (hh : 0 < h) :
    ((∀ P : ℝ, eMonoSlab alpha_z_abs lam0 beta ≤
        -((alpha_z_abs - lam0) / 2) * P ^ 2 + (beta / 4) * P ^ 4) ∧
      (∃ P : ℝ, -((alpha_z_abs - lam0) / 2) * P ^ 2 + (beta / 4) * P ^ 4 =
        eMonoSlab alpha_z_abs lam0 beta)) ∧
    (((∃ d : ℝ, 0 < d ∧ 0 < vortexDelta alpha_z_abs alpha_perp g d h) ↔
        2 * Real.pi * Real.sqrt (g / alpha_z_abs) < h ∧
        alpha_perp < alphaPerpOnset alpha_z_abs g h) ∧
      (∀ d : ℝ, 0 < d → 0 < vortexDelta alpha_z_abs alpha_perp g d h →
        let Δ := vortexDelta alpha_z_abs alpha_perp g d h
        let eA : ℝ → ℝ := fun A =>
          -(Real.pi ^ 2 * Δ / (8 * d ^ 2 * h ^ 2)) * A ^ 2 +
          (Real.pi ^ 4 * beta * (9 * d ^ 4 + 2 * d ^ 2 * h ^ 2 + 9 * h ^ 4) / (256 * d ^ 4 * h ^ 4)) * A ^ 4
        ∃ A : ℝ, eA A = -(Δ ^ 2) / (beta * (9 * d ^ 4 + 2 * d ^ 2 * h ^ 2 + 9 * h ^ 4)))) ∧
    ((∀ Pz : ℝ, -(max (alpha_z_abs - Λ_LB) 0) ^ 2 / (4 * beta) ≤
        -((alpha_z_abs - Λ_LB) / 2) * Pz ^ 2 + (beta / 4) * Pz ^ 4) ∧
      (∃ d : ℝ, 2 * δstar ≤ d ∧ σ / d + 2 * c_K_slab * P_s ^ 2 * d / h =
        eKittelSlab σ δstar c_K_slab P_s h) ∧
      (∀ d : ℝ, 2 * δstar ≤ d → eKittelSlab σ δstar c_K_slab P_s h ≤
        σ / d + 2 * c_K_slab * P_s ^ 2 * d / h)) :=
  ⟨Theorem4.theorem4c_i_monodomain hβ,
   Theorem4.theorem4c_ii_vortex_condensation hαz hαp hg hβ hh,
   Theorem4.theorem4c_iii_kittel_slab hβ hσ hδ hcK hPs hh⟩

end FerroelectricLimits
