-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Invertible
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Compared Statements for Theorem 5 (Version 1)

Self-contained challenge file stating the ten compared declarations of Theorem 5
(*No Shape or Composite of Stable Centrosymmetric Solids Can Beat the Flexoelectric
Coupling of Its Best Material*, Goel 2026, version 1, doi:10.5281/zenodo.25721537)
together with every definition and typed interface they use, importing Mathlib only.
All 49 public theorems mapped in `CLAIM_MAP.tsv` (covering Theorems 1–5) are proved in
the `FerroelectricLimits` library.
-/

@[expose] public section

namespace FerroelectricLimits

open scoped BigOperators Matrix
open MeasureTheory

/-! ## 1. Real Vector, Matrix, and Quadratic-Form Primitives -/

/-- Quadratic form `vᵀ M v` on `Fin n → ℝ`. -/
def quadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  dotProduct v (M.mulVec v)

/-- Uniform matrix lower bound `M ⪰ δ I` in the Loewner order. -/
def MatrixUniformPosDef {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) : Prop :=
  M.IsHermitian ∧ 0 < δ ∧ ∀ v : Fin n → ℝ, δ * dotProduct v v ≤ quadForm M v

/-- Loewner order `A ⪯ B` for real symmetric matrices: `B - A` is positive semidefinite. -/
def LoewnerLE {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (B - A).PosSemidef

/-- Generalized maximum coupling eigenvalue
`sup_{η ≠ 0} (M η)ᵀ A⁻¹ (M η) / (ηᵀ B η)`. -/
noncomputable def kappaSq {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup { r : ℝ | ∃ η : Fin n → ℝ, η ≠ 0 ∧
    r = quadForm A⁻¹ (M.mulVec η) / quadForm B η }

/-- Symmetric positive-definite square root `A^{1/2}` defined via the spectral theorem. -/
noncomputable def posDefSqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    Matrix (Fin n) (Fin n) ℝ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
    Matrix.diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i)) *
    (star (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))

/-- Essential supremum of a nonnegative real function over a measurable domain `Ω`. -/
noncomputable def essSupOn (Ω : Set (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  sInf { M : ℝ | ∀ᵐ x ∂(volume.restrict Ω), f x ≤ M }

/-! ## 2. 3D Bounded Connected Domains -/

/-- A bounded connected open domain `Ω ⊂ ℝ³` with positive finite Lebesgue volume. -/
structure BoundedDomain where
  Ω : Set (Fin 3 → ℝ)
  isOpen : IsOpen Ω
  isConnected : IsConnected Ω
  isBounded : Bornology.IsBounded Ω
  measurableSet : MeasurableSet Ω
  volume_pos : 0 < (volume Ω).toReal
  volume_ne_top : volume Ω ≠ ⊤

/-! ## 3. Theorem 5 — Pointwise Mindlin Flexoelectric Constitutive Tensors -/

/-- Pointwise centrosymmetric Mindlin flexoelectric material tensors at a point `x ∈ Ω`,
with symmetric strain space `ℝ^6` (`S³`), strain-gradient space `ℝ^18` (`T³`), and
vector polarization / electric-displacement space `ℝ³`. -/
structure FlexoMaterialPoint where
  C : Matrix (Fin 6) (Fin 6) ℝ
  H : Matrix (Fin 18) (Fin 18) ℝ
  eps_b : Matrix (Fin 3) (Fin 3) ℝ
  chi : Matrix (Fin 3) (Fin 3) ℝ
  f : Matrix (Fin 3) (Fin 18) ℝ
  hC : C.PosDef
  hH : H.PosDef
  hEps_b : eps_b.PosDef
  hChi : chi.PosDef

namespace FlexoMaterialPoint

def epsTot (m : FlexoMaterialPoint) : Matrix (Fin 3) (Fin 3) ℝ :=
  m.eps_b + m.chi

def mu (m : FlexoMaterialPoint) : Matrix (Fin 3) (Fin 18) ℝ :=
  m.chi * m.f

def H_E (m : FlexoMaterialPoint) : Matrix (Fin 18) (Fin 18) ℝ :=
  m.H - m.fᵀ * m.chi * m.f

noncomputable def H_D (m : FlexoMaterialPoint) : Matrix (Fin 18) (Fin 18) ℝ :=
  m.H_E + m.muᵀ * m.epsTot⁻¹ * m.mu

noncomputable def internalEnergyDensity (m : FlexoMaterialPoint)
    (ε : Fin 6 → ℝ) (η : Fin 18 → ℝ) (P : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * quadForm m.C ε + (1 / 2) * quadForm m.H η -
    dotProduct P (m.f.mulVec η) + (1 / 2) * quadForm m.chi⁻¹ P

noncomputable def helmholtzDensity (m : FlexoMaterialPoint)
    (ε : Fin 6 → ℝ) (η : Fin 18 → ℝ) (D : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * quadForm m.C ε + (1 / 2) * quadForm m.H_D η +
    (1 / 2) * quadForm m.epsTot⁻¹ D - dotProduct D (m.epsTot⁻¹.mulVec (m.mu.mulVec η))

noncomputable def kappaPSq (m : FlexoMaterialPoint) : ℝ :=
  kappaSq m.chi⁻¹ m.H m.f

noncomputable def kappaDSq (m : FlexoMaterialPoint) : ℝ :=
  kappaSq m.epsTot m.H_D m.mu

end FlexoMaterialPoint

/-! ## 4. Theorem 5(b) — 3D Heterogeneous / Curved Flexoelectric Body -/

structure FlexoBody where
  domain : BoundedDomain
  mat : (Fin 3 → ℝ) → FlexoMaterialPoint
  Disp : Type
  eps : Disp → (Fin 3 → ℝ) → (Fin 6 → ℝ)
  eta : Disp → (Fin 3 → ℝ) → (Fin 18 → ℝ)
  eta_zero_of_eps_zero : ∀ u : Disp,
    (∀ᵐ x ∂(volume.restrict domain.Ω), eps u x = 0) →
    (∀ᵐ x ∂(volume.restrict domain.Ω), eta u x = 0)
  D_SC : Set ((Fin 3 → ℝ) → (Fin 3 → ℝ))
  D_OC : Set ((Fin 3 → ℝ) → (Fin 3 → ℝ))
  D_OC_sub_SC : D_OC ⊆ D_SC
  zero_mem_D_OC : (fun _ => (0 : Fin 3 → ℝ)) ∈ D_OC
  integrable_el : ∀ u : Disp,
    Integrable (fun x => (1 / 2 : ℝ) * quadForm (mat x).C (eps u x)) (volume.restrict domain.Ω)
  integrable_sgD : ∀ u : Disp,
    Integrable (fun x => (1 / 2 : ℝ) * quadForm (mat x).H_D (eta u x)) (volume.restrict domain.Ω)
  integrable_sgE : ∀ u : Disp,
    Integrable (fun x => (1 / 2 : ℝ) * quadForm (mat x).H_E (eta u x)) (volume.restrict domain.Ω)
  integrable_Skappa : ∀ u : Disp,
    Integrable (fun x => (1 / 2 : ℝ) * (mat x).kappaDSq * quadForm (mat x).H_D (eta u x))
      (volume.restrict domain.Ω)
  integrable_elec : ∀ u : Disp, ∀ D ∈ D_SC,
    Integrable (fun x => (1 / 2 : ℝ) * quadForm (mat x).epsTot⁻¹
      (D x - (mat x).mu.mulVec (eta u x))) (volume.restrict domain.Ω)

namespace FlexoBody

noncomputable def E_el (B : FlexoBody) (u : B.Disp) : ℝ :=
  ∫ x in B.domain.Ω, (1 / 2 : ℝ) * quadForm (B.mat x).C (B.eps u x)

noncomputable def E_SG_D (B : FlexoBody) (u : B.Disp) : ℝ :=
  ∫ x in B.domain.Ω, (1 / 2 : ℝ) * quadForm (B.mat x).H_D (B.eta u x)

noncomputable def S_kappa (B : FlexoBody) (u : B.Disp) : ℝ :=
  ∫ x in B.domain.Ω, (1 / 2 : ℝ) * (B.mat x).kappaDSq * quadForm (B.mat x).H_D (B.eta u x)

noncomputable def U_helm (B : FlexoBody) (u : B.Disp) (D : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : ℝ :=
  ∫ x in B.domain.Ω, (B.mat x).helmholtzDensity (B.eps u x) (B.eta u x) (D x)

noncomputable def kappaMaxSq (B : FlexoBody) : ℝ :=
  essSupOn B.domain.Ω (fun x => (B.mat x).kappaDSq)

noncomputable def thetaSG (B : FlexoBody) (u : B.Disp) : ℝ :=
  B.E_SG_D u / (B.E_el u + B.E_SG_D u)

noncomputable def ratioR (B : FlexoBody) (l_SG : ℝ) (u : B.Disp) : ℝ :=
  B.E_SG_D u / (l_SG ^ 2 * B.E_el u)

def UniformlyStable (B : FlexoBody) : Prop :=
  (∃ δC : ℝ, ∀ᵐ x ∂(volume.restrict B.domain.Ω), MatrixUniformPosDef (B.mat x).C δC) ∧
  (∃ δD : ℝ, ∀ᵐ x ∂(volume.restrict B.domain.Ω), MatrixUniformPosDef (B.mat x).H_D δD) ∧
  (∀ᵐ x ∂(volume.restrict B.domain.Ω), (B.mat x).kappaDSq ≤ B.kappaMaxSq) ∧
  B.kappaMaxSq < 1

end FlexoBody

/-- Attainment hypothesis (motivated by `EXT-03` Lax–Milgram + `EXT-13` Second Korn inequality;
extra assumption on an abstract `FlexoBody`): attainment of SC and OC energy minimizers for a
uniformly stable body. -/
structure FlexoDispMinAttainment (B : FlexoBody)
    (E_ext : ((Fin 3 → ℝ) → (Fin 3 → ℝ)) → ℝ) where
  E_ext_nonneg : ∀ D ∈ B.D_SC, 0 ≤ E_ext D
  E_ext_zero : E_ext (fun _ => 0) = 0
  u_SC : B.Disp
  D_SC_min : (Fin 3 → ℝ) → (Fin 3 → ℝ)
  D_SC_mem : D_SC_min ∈ B.D_SC
  isMin_SC : ∀ u : B.Disp, ∀ D ∈ B.D_SC,
    B.U_helm u_SC D_SC_min + E_ext D_SC_min ≤ B.U_helm u D + E_ext D
  u_OC : B.Disp
  D_OC_min : (Fin 3 → ℝ) → (Fin 3 → ℝ)
  D_OC_mem : D_OC_min ∈ B.D_OC
  isMin_OC : ∀ u : B.Disp, ∀ D ∈ B.D_OC,
    B.U_helm u_OC D_OC_min + E_ext D_OC_min ≤ B.U_helm u D + E_ext D

/-- Attainment hypothesis (motivated by `EXT-03` + `EXT-13`; extra assumption on an abstract
`FlexoBody`) for load-controlled flexoelectric coupling. -/
structure FlexoLoadAttainment (B : FlexoBody)
    (E_ext : ((Fin 3 → ℝ) → (Fin 3 → ℝ)) → ℝ) where
  E_ext_nonneg : ∀ D ∈ B.D_SC, 0 ≤ E_ext D
  E_ext_zero : E_ext (fun _ => 0) = 0
  smulDisp : ℝ → B.Disp → B.Disp
  eps_smul : ∀ (α : ℝ) (u : B.Disp) (x : Fin 3 → ℝ), B.eps (smulDisp α u) x = α • B.eps u x
  eta_smul : ∀ (α : ℝ) (u : B.Disp) (x : Fin 3 → ℝ), B.eta (smulDisp α u) x = α • B.eta u x
  load : B.Disp → ℝ
  load_smul : ∀ (α : ℝ) (u : B.Disp), load (smulDisp α u) = α * load u
  u_SC : B.Disp
  D_SC_max : (Fin 3 → ℝ) → (Fin 3 → ℝ)
  D_SC_mem : D_SC_max ∈ B.D_SC
  isMax_SC : ∀ u : B.Disp, ∀ D ∈ B.D_SC,
    load u - (B.U_helm u D + E_ext D) ≤ load u_SC - (B.U_helm u_SC D_SC_max + E_ext D_SC_max)
  u_OC : B.Disp
  D_OC_max : (Fin 3 → ℝ) → (Fin 3 → ℝ)
  D_OC_mem : D_OC_max ∈ B.D_OC
  isMax_OC : ∀ u : B.Disp, ∀ D ∈ B.D_OC,
    load u - (B.U_helm u D + E_ext D) ≤ load u_OC - (B.U_helm u_OC D_OC_max + E_ext D_OC_max)

/-! ## 5. Theorem 5(d) — 3D Saint-Venant Compatibility & Holohedral Cubic (`m3̄m`) Tensors -/

def strainCompatMatrix (n : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  !![n 0, 0,   0;
     0,   n 1, 0;
     0,   0,   n 2;
     0,   n 2, n 1;
     n 2, 0,   n 0;
     n 1, n 0, 0]

def cubicC6 (c11 c12 c44 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![c11, c12, c12, 0,   0,   0;
     c12, c11, c12, 0,   0,   0;
     c12, c12, c11, 0,   0,   0;
     0,   0,   0,   c44, 0,   0;
     0,   0,   0,   0,   c44, 0;
     0,   0,   0,   0,   0,   c44]

def cubicFL6 (f11 f12 f44 : ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  !![f11, 0,   0;
     f12, 0,   0;
     f12, 0,   0;
     0,   0,   0;
     0,   0,   f44;
     0,   f44, 0]

/-! ## 6. Compared Headline Statements of Theorem 5 -/

/-- Theorem 5(a): full 4-way uniform stability equivalence on a bounded 3D domain `D`. -/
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
    (P_int ↔ P_HE) ∧ (P_HE ↔ P_kP) ∧ (P_HE ↔ P_HD_kD) := by
  sorry

/-- Theorem 5(a): pointwise coupling inequalities `0 ≤ κ_D² ≤ κ_P² < 1` and
`H_D - H_E ⪯ κ_D² H_D` under `H_E ≻ 0`. -/
theorem theorem5a_pointwise_bounds (m : FlexoMaterialPoint) (hHE : m.H_E.PosDef) :
    0 ≤ m.kappaDSq ∧ m.kappaDSq ≤ m.kappaPSq ∧ m.kappaPSq < 1 ∧
    LoewnerLE (m.H_D - m.H_E) (m.kappaDSq • m.H_D) := by
  sorry

/-- Theorem 5(b): universal displacement-controlled multiplicative energy bound Eq. (7.2). -/
theorem theorem5b_displacement_mult (B : FlexoBody) (hStab : B.UniformlyStable)
    (E_ext : ((Fin 3 → ℝ) → (Fin 3 → ℝ)) → ℝ)
    (M : FlexoDispMinAttainment B E_ext) :
    let U_SC := B.U_helm M.u_SC M.D_SC_min + E_ext M.D_SC_min
    let U_OC := B.U_helm M.u_OC M.D_OC_min + E_ext M.D_OC_min
    0 ≤ U_OC - U_SC ∧
    U_OC - U_SC ≤ B.S_kappa M.u_SC ∧
    B.S_kappa M.u_SC ≤ B.kappaMaxSq * B.E_SG_D M.u_SC := by
  sorry

/-- Theorem 5(b): universal 3D displacement-controlled flexoelectric coupling ceiling Eq. (7.3). -/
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
    (0 < B.kappaMaxSq → k_eff2 < B.kappaMaxSq) := by
  sorry

/-- Theorem 5(b): universal 3D load-controlled flexoelectric coupling ceiling. -/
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
    (0 < B.kappaMaxSq → k_load2 < B.kappaMaxSq) := by
  sorry

/-- Theorem 5(b): exact `M`-phase composite coupling-energy decomposition. -/
theorem theorem5b_composite_Skappa (B : FlexoBody) (u : B.Disp)
    {M : ℕ} (phases : Fin M → Set (Fin 3 → ℝ))
    (hmeas : ∀ m, MeasurableSet (phases m))
    (hdisj : Pairwise (fun i j => Disjoint (phases i) (phases j)))
    (hcover : B.domain.Ω = ⋃ m : Fin M, phases m)
    (kPhase : Fin M → ℝ)
    (hconst : ∀ m, ∀ᵐ x ∂(volume.restrict (phases m)), (B.mat x).kappaDSq = kPhase m) :
    B.S_kappa u =
      ∑ m : Fin M, kPhase m *
        (∫ x in phases m, (1 / 2 : ℝ) * quadForm (B.mat x).H_D (B.eta u x)) := by
  sorry

/-- Theorem 5(c): exact 3D variational plate minimization over `D` at fixed bending strain/gradient
and exact plate coupling formula Eq. (7.4). -/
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
        U D_OC_star ≤ U D) := by
  sorry

/-- Theorem 5(c): exact maximizing-eigenspace saturation iff. -/
theorem theorem5c_saturation_iff (m : FlexoMaterialPoint) (hHD : m.H_D.PosDef)
    (η_bend : Fin 18 → ℝ) (hη : η_bend ≠ 0) :
    let kappa_bend2 := quadForm m.epsTot⁻¹ (m.mu.mulVec η_bend) / quadForm m.H_D η_bend
    let S_op : Matrix (Fin 18) (Fin 18) ℝ :=
      (posDefSqrt hHD)⁻¹ * m.muᵀ * m.epsTot⁻¹ * m.mu * (posDefSqrt hHD)⁻¹
    let v : Fin 18 → ℝ := (posDefSqrt hHD).mulVec η_bend
    kappa_bend2 ≤ m.kappaDSq ∧
    (kappa_bend2 = m.kappaDSq ↔ S_op.mulVec v = m.kappaDSq • v) := by
  sorry

/-- Theorem 5(d)(ii): 3D anisotropic Christoffel–Lifshitz compatibility Loewner inequality
from the explicit 3D Saint-Venant symmetric-gradient matrix `S(n)`. -/
theorem theorem5d_ii_compatibility_le
    (C : Matrix (Fin 6) (Fin 6) ℝ) (hC : C.PosDef)
    (fL : Matrix (Fin 6) (Fin 3) ℝ) (n : Fin 3 → ℝ) (hn : n ≠ 0) :
    let S := strainCompatMatrix n
    let Gamma := Sᵀ * C * S
    let B := Sᵀ * fL
    let M_comp := Bᵀ * Gamma⁻¹ * B
    Gamma.PosDef ∧ LoewnerLE M_comp (fLᵀ * C⁻¹ * fL) := by
  sorry

/-- Theorem 5(d)(ii): exact holohedral cubic (`m3̄m`) Saint-Venant compatibility gap Eq. (7.5)
from the full `6 × 6` cubic stiffness and `[100]` coupling tensor. -/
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
    0 ≤ gap := by
  sorry

end FerroelectricLimits
end
