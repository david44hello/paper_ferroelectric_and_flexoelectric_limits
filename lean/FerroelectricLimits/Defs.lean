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
# Core Definitions and Typed Input Interfaces for `FerroelectricLimits`

Canonical mathematical definitions and typed classical PDE/analysis interfaces
(keyed as `EXT-01..EXT-13` in `WHAT_TO_READ.md`) shared across the formalization of
*No Shape or Composite of Stable Centrosymmetric Solids Can Beat the Flexoelectric
Coupling of Its Best Material* (version 1).

All proofs rely solely on standard Lean foundations; every external classical theorem is passed as an explicit
named typed hypothesis.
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
`sup_{η ≠ 0} (M η)ᵀ A⁻¹ (M η) / (ηᵀ B η)`,
proved in `Theorem5Flexo.kappaSq_eq_max_eigenvalue` to equal
`λ_max(A⁻¹/² M B⁻¹ Mᵀ A⁻¹/²)` whenever `A` and `B` are symmetric positive definite. -/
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

/-- Maximum eigenvalue of a real symmetric `n × n` matrix (for `n > 0`). -/
noncomputable def maxEigenvalue {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  ⨆ i : Fin n, hA.eigenvalues i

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
  /-- Elastic stiffness tensor `C ≻ 0` on symmetric strains `S³ ≅ ℝ⁶`. -/
  C : Matrix (Fin 6) (Fin 6) ℝ
  /-- Constant-polarization strain-gradient stiffness `H ≻ 0` on `T³ ≅ ℝ¹⁸`. -/
  H : Matrix (Fin 18) (Fin 18) ℝ
  /-- Background permittivity tensor `ε₀ ε_b ≻ 0` on `ℝ³`. -/
  eps_b : Matrix (Fin 3) (Fin 3) ℝ
  /-- Dielectric susceptibility tensor `χ ≻ 0` on `ℝ³`. -/
  chi : Matrix (Fin 3) (Fin 3) ℝ
  /-- Flexocoupling tensor `f : T³ → ℝ³`. -/
  f : Matrix (Fin 3) (Fin 18) ℝ
  hC : C.PosDef
  hH : H.PosDef
  hEps_b : eps_b.PosDef
  hChi : chi.PosDef

namespace FlexoMaterialPoint

/-- Total permittivity `ε_tot = ε₀ ε_b + χ`. -/
def epsTot (m : FlexoMaterialPoint) : Matrix (Fin 3) (Fin 3) ℝ :=
  m.eps_b + m.chi

/-- Direct flexoelectric tensor `μ = χ f`. -/
def mu (m : FlexoMaterialPoint) : Matrix (Fin 3) (Fin 18) ℝ :=
  m.chi * m.f

/-- Constant-electric-field strain-gradient stiffness `H_E = H - fᵀ χ f`. -/
def H_E (m : FlexoMaterialPoint) : Matrix (Fin 18) (Fin 18) ℝ :=
  m.H - m.fᵀ * m.chi * m.f

/-- Constant-electric-displacement strain-gradient stiffness `H_D = H_E + μᵀ ε_tot⁻¹ μ`. -/
noncomputable def H_D (m : FlexoMaterialPoint) : Matrix (Fin 18) (Fin 18) ℝ :=
  m.H_E + m.muᵀ * m.epsTot⁻¹ * m.mu

/-- Local `(ε, η, P)` internal energy density at `E = 0`:
`½ ε:C:ε + ½ η⋮H⋮η - P·f⋮η + ½ P·χ⁻¹·P`. -/
noncomputable def internalEnergyDensity (m : FlexoMaterialPoint)
    (ε : Fin 6 → ℝ) (η : Fin 18 → ℝ) (P : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * quadForm m.C ε + (1 / 2) * quadForm m.H η -
    dotProduct P (m.f.mulVec η) + (1 / 2) * quadForm m.chi⁻¹ P

/-- Local Helmholtz energy density `u(ε, η, D)` (Section 7 / Appendix A.5):
`½ ε:C:ε + ½ η⋮H_D⋮η + ½ D·ε_tot⁻¹·D - D·ε_tot⁻¹·μ⋮η`. -/
noncomputable def helmholtzDensity (m : FlexoMaterialPoint)
    (ε : Fin 6 → ℝ) (η : Fin 18 → ℝ) (D : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * quadForm m.C ε + (1 / 2) * quadForm m.H_D η +
    (1 / 2) * quadForm m.epsTot⁻¹ D - dotProduct D (m.epsTot⁻¹.mulVec (m.mu.mulVec η))

/-- Local polarization-coupling factor `κ_P² = λ_max(χ^{1/2} f H⁻¹ fᵀ χ^{1/2})`. -/
noncomputable def kappaPSq (m : FlexoMaterialPoint) : ℝ :=
  kappaSq m.chi⁻¹ m.H m.f

/-- Local electric-displacement coupling factor `κ_D² = λ_max(ε_tot⁻¹/² μ H_D⁻¹ μᵀ ε_tot⁻¹/²)`. -/
noncomputable def kappaDSq (m : FlexoMaterialPoint) : ℝ :=
  kappaSq m.epsTot m.H_D m.mu

end FlexoMaterialPoint

/-! ## 4. Theorem 5(b) — 3D Heterogeneous / Curved Flexoelectric Body -/

/-- A 3D heterogeneous centrosymmetric Mindlin flexoelectric body on a bounded connected
domain `Ω ⊂ ℝ³`, with spatially varying material tensors, admissible displacement fields `u`
(carrying strain `ε(u)` and strain gradient `η(u) = ∇ε(u)`), and admissible electric
displacement fields `D_OC ⊆ D_SC` containing `0 ∈ D_OC`. -/
structure FlexoBody where
  domain : BoundedDomain
  /-- Spatially varying pointwise material tensors on `Ω`. -/
  mat : (Fin 3 → ℝ) → FlexoMaterialPoint
  /-- Type of admissible displacement fields (e.g., `A_g = {u ∈ H²(Ω; ℝ³) : u|_{Γ_u} = g}`). -/
  Disp : Type
  /-- Symmetric strain field `ε(u) : Ω → ℝ⁶`. -/
  eps : Disp → (Fin 3 → ℝ) → (Fin 6 → ℝ)
  /-- Strain-gradient field `η(u) = ∇ε(u) : Ω → ℝ¹⁸`. -/
  eta : Disp → (Fin 3 → ℝ) → (Fin 18 → ℝ)
  /-- Fundamental differential relation: zero strain a.e. implies zero strain gradient a.e. -/
  eta_zero_of_eps_zero : ∀ u : Disp,
    (∀ᵐ x ∂(volume.restrict domain.Ω), eps u x = 0) →
    (∀ᵐ x ∂(volume.restrict domain.Ω), eta u x = 0)
  /-- Admissible short-circuit electric displacements `D_SC ⊆ H(div; Ω)`. -/
  D_SC : Set ((Fin 3 → ℝ) → (Fin 3 → ℝ))
  /-- Admissible open-circuit electric displacements `D_OC ⊆ D_SC`. -/
  D_OC : Set ((Fin 3 → ℝ) → (Fin 3 → ℝ))
  D_OC_sub_SC : D_OC ⊆ D_SC
  zero_mem_D_OC : (fun _ => (0 : Fin 3 → ℝ)) ∈ D_OC
  /-- Integrability of local energy terms on `Ω` for all admissible `(u, D)`. -/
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

/-- Elastic energy `E_el[u] = ½ ∫_Ω ε(u):C:ε(u) dV`. -/
noncomputable def E_el (B : FlexoBody) (u : B.Disp) : ℝ :=
  ∫ x in B.domain.Ω, (1 / 2 : ℝ) * quadForm (B.mat x).C (B.eps u x)

/-- Constant-D strain-gradient energy `E_SG^D[u] = ½ ∫_Ω η(u)⋮H_D⋮η(u) dV`. -/
noncomputable def E_SG_D (B : FlexoBody) (u : B.Disp) : ℝ :=
  ∫ x in B.domain.Ω, (1 / 2 : ℝ) * quadForm (B.mat x).H_D (B.eta u x)

/-- Spatially weighted flexoelectric coupling energy
`S_κ[u] = ½ ∫_Ω κ_D²(x) η(u)⋮H_D(x)⋮η(u) dV`. -/
noncomputable def S_kappa (B : FlexoBody) (u : B.Disp) : ℝ :=
  ∫ x in B.domain.Ω, (1 / 2 : ℝ) * (B.mat x).kappaDSq * quadForm (B.mat x).H_D (B.eta u x)

/-- Total Helmholtz energy `U[u, D]` on `Ω`, plus optional nonnegative exterior field energy. -/
noncomputable def U_helm (B : FlexoBody) (u : B.Disp) (D : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : ℝ :=
  ∫ x in B.domain.Ω, (B.mat x).helmholtzDensity (B.eps u x) (B.eta u x) (D x)

/-- Supremum coupling factor `κ_max² = ess sup_{x ∈ Ω} κ_D²(x)`. -/
noncomputable def kappaMaxSq (B : FlexoBody) : ℝ :=
  essSupOn B.domain.Ω (fun x => (B.mat x).kappaDSq)

/-- Strain-gradient energy share `θ_SG(u) = E_SG^D[u] / (E_el[u] + E_SG^D[u])`. -/
noncomputable def thetaSG (B : FlexoBody) (u : B.Disp) : ℝ :=
  B.E_SG_D u / (B.E_el u + B.E_SG_D u)

/-- Strain-gradient-to-elastic ratio `R[u] = E_SG^D[u] / (ℓ_SG² E_el[u])`. -/
noncomputable def ratioR (B : FlexoBody) (l_SG : ℝ) (u : B.Disp) : ℝ :=
  B.E_SG_D u / (l_SG ^ 2 * B.E_el u)

/-- Uniform coupled material stability on `Ω` (Theorem 5(a) hypotheses):
`H_D(x) ⪰ δ' I > 0` a.e. and `κ_max² < 1`, plus uniform positivity of `C(x)` a.e. -/
def UniformlyStable (B : FlexoBody) : Prop :=
  (∃ δC : ℝ, ∀ᵐ x ∂(volume.restrict B.domain.Ω), MatrixUniformPosDef (B.mat x).C δC) ∧
  (∃ δD : ℝ, ∀ᵐ x ∂(volume.restrict B.domain.Ω), MatrixUniformPosDef (B.mat x).H_D δD) ∧
  (∀ᵐ x ∂(volume.restrict B.domain.Ω), (B.mat x).kappaDSq ≤ B.kappaMaxSq) ∧
  B.kappaMaxSq < 1

end FlexoBody

/-- Attainment hypothesis (motivated by `EXT-03` Lax–Milgram + `EXT-13` Second Korn inequality;
extra assumption on an abstract `FlexoBody`): existence/attainment of SC and OC energy minimizers
for a uniformly stable body, allowing a nonnegative exterior stray-field energy `E_ext(D)`
vanishing at `D = 0`. -/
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
`FlexoBody`) for load-controlled flexoelectric coupling: homogeneous displacement scaling,
homogeneous mechanical load `ℓ : B.Disp → ℝ`, and attainment of
`W_SC = sup (ℓ(u) - U[u, D] - E_ext(D))` and `W_OC`. -/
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

/-! ## 5. Theorem 5(d) — Christoffel–Lifshitz Stability & Holohedral Cubic Gap -/

/-- Directional Christoffel–Lifshitz data at unit wavevector `n̂` in homogeneous `ℝ³`. -/
structure ChristoffelData where
  /-- Voigt elastic stiffness `C` (`6 × 6`, symmetric positive definite). -/
  C : Matrix (Fin 6) (Fin 6) ℝ
  hC : C.PosDef
  /-- Directional Lifshitz coupling matrix `f_L(n̂) : ℝ³ → ℝ⁶`. -/
  fL : Matrix (Fin 6) (Fin 3) ℝ
  /-- Kinematic strain-compatibility injection `S(n̂) : ℝ³ → ℝ⁶` mapping displacement
  amplitude `û` to compatible strain `sym(n̂ ⊗ û)`. -/
  S : Matrix (Fin 6) (Fin 3) ℝ
  /-- Acoustic injectivity `S(n̂)` has full column rank (so `Γ(n̂) = Sᵀ C S ≻ 0`). -/
  hS_inj : Function.Injective S.mulVec

namespace ChristoffelData

/-- Christoffel acoustic tensor `Γ(n̂) = S(n̂)ᵀ C S(n̂)`. -/
def Gamma (d : ChristoffelData) : Matrix (Fin 3) (Fin 3) ℝ :=
  d.Sᵀ * d.C * d.S

/-- Compatible directional coupling matrix `B(n̂) = S(n̂)ᵀ f_L(n̂)`. -/
def Bmat (d : ChristoffelData) : Matrix (Fin 3) (Fin 3) ℝ :=
  d.Sᵀ * d.fL

/-- Unconstrained elastic-relaxation softening `f_L(n̂)ᵀ C⁻¹ f_L(n̂)`. -/
noncomputable def M_unconstrained (d : ChristoffelData) : Matrix (Fin 3) (Fin 3) ℝ :=
  d.fLᵀ * d.C⁻¹ * d.fL

/-- Compatibility-constrained softening `M_comp(n̂) = B(n̂)ᵀ Γ(n̂)⁻¹ B(n̂)`. -/
noncomputable def M_comp (d : ChristoffelData) : Matrix (Fin 3) (Fin 3) ℝ :=
  d.Bmatᵀ * d.Gamma⁻¹ * d.Bmat

end ChristoffelData

/-- Holohedral cubic (`m3̄m`) longitudinal `3 × 3` stiffness block `C_3` with moduli `c₁₁, c₁₂`. -/
def cubicC3 (c11 c12 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c11, c12, c12; c12, c11, c12; c12, c12, c11]

/-- Holohedral cubic (`m3̄m`) longitudinal flexocoupling vector `(f₁₁, f₁₂, f₁₂)ᵀ` along `[100]`. -/
def cubicFVec (f11 f12 : ℝ) : Fin 3 → ℝ :=
  ![f11, f12, f12]

/-- 3D Saint-Venant symmetric-gradient compatibility matrix `S(n) : ℝ³ → ℝ⁶` in Voigt order
`(ε₁₁, ε₂₂, ε₃₃, 2ε₂₃, 2ε₁₃, 2ε₁₂)`: `(S(n) u)` encodes `sym(n ⊗ u)`. -/
def strainCompatMatrix (n : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  !![n 0, 0,   0;
     0,   n 1, 0;
     0,   0,   n 2;
     0,   n 2, n 1;
     n 2, 0,   n 0;
     n 1, n 0, 0]

/-- Holohedral cubic (`m3̄m`) `6 × 6` elastic stiffness matrix in Voigt order
`(11, 22, 33, 23, 13, 12)`. -/
def cubicC6 (c11 c12 c44 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![c11, c12, c12, 0,   0,   0;
     c12, c11, c12, 0,   0,   0;
     c12, c12, c11, 0,   0,   0;
     0,   0,   0,   c44, 0,   0;
     0,   0,   0,   0,   c44, 0;
     0,   0,   0,   0,   0,   c44]

/-- Holohedral cubic (`m3̄m`) `6 × 3` flexoelectric Lifshitz coupling matrix `f_L(ê₁)` along `[100]`
in Voigt order `(11, 22, 33, 23, 13, 12)`. -/
def cubicFL6 (f11 f12 f44 : ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  !![f11, 0,   0;
     f12, 0,   0;
     f12, 0,   0;
     0,   0,   0;
     0,   0,   f44;
     0,   f44, 0]

/-- Quartic axial potential with uniform depolarization `λ₀` and flexoelectric curvature `K`:
`W(p) = (β/4)(p² - P_s²)² + (λ₀/2) p² - f_eff K p`. -/
noncomputable def axialFlexoPotential (β P_s lam0 f_eff K p : ℝ) : ℝ :=
  (β / 4) * (p ^ 2 - P_s ^ 2) ^ 2 + (lam0 / 2) * p ^ 2 - f_eff * K * p

/-! ## 6. Theorem 1 — 3D Depolarization Extinction, Ball Vortex, and Slab Spectral Bounds -/

/-- Spherical Bessel function `j₁(x) = sin(x)/x² - cos(x)/x`. -/
noncomputable def sphericalBesselJ1 (x : ℝ) : ℝ :=
  Real.sin x / x ^ 2 - Real.cos x / x

/-- Explicit derivative `j₁'(x) = ((x² - 2) sin x + 2 x cos x) / x³`. -/
noncomputable def sphericalBesselJ1Deriv (x : ℝ) : ℝ :=
  ((x ^ 2 - 2) * Real.sin x + 2 * x * Real.cos x) / x ^ 3

/-- Exterior modified spherical Bessel function `k₁(s) = s⁻¹ e⁻ˢ (1 + s⁻¹)`. -/
noncomputable def modSphericalBesselK1 (s : ℝ) : ℝ :=
  Real.exp (-s) * (1 + 1 / s) / s

/-- Uniform monodomain Thomas–Fermi depolarization eigenvalue on a ball of radius `R`
in a screening medium `(ε_e, λ_s)`: `λ_unif^TF(R, λ_s)` in Eq. (3.2) / `eq:thm1_ball`. -/
noncomputable def lambdaUnifTF (eps0 eps_b eps_e R lam_s : ℝ) : ℝ :=
  1 / (eps0 * (eps_b + eps_e * (2 + (R / lam_s) ^ 2 / (1 + R / lam_s))))

/-- Unscreened (`λ_s = ∞`) uniform ball depolarization eigenvalue `1 / (ε₀ (ε_b + 2 ε_m))`. -/
noncomputable def lambdaUnifUnscreened (eps0 eps_b eps_m : ℝ) : ℝ :=
  1 / (eps0 * (eps_b + 2 * eps_m))

/-- General bounded connected Lipschitz domain Young-inequality lower bound (Eq. (3.3) / `eq:thm1_lipschitz`). -/
noncomputable def lipschitzLowerBound (a b c : ℝ) : ℝ :=
  2 * a * b / (a + b + c + Real.sqrt ((a + b + c) ^ 2 - 4 * a * b))

/-- Unscreened ellipsoid depolarization–gradient lower bound (Eq. (3.4) / `eq:thm1_ellipsoid`). -/
noncomputable def ellipsoidLowerBound (eps0 eps_b eps_m N1 g_min mu1_Neu : ℝ) : ℝ :=
  min (N1 / (eps0 * (eps_m + N1 * (eps_b - eps_m)))) (g_min * mu1_Neu)

/-- Effective transverse permittivity `ε_⊥(k) = ε_b + [ε₀ (α_⊥ + g_in k²)]⁻¹`. -/
noncomputable def epsPerpK (eps0 eps_b alpha_perp g_in k : ℝ) : ℝ :=
  eps_b + 1 / (eps0 * (alpha_perp + g_in * k ^ 2))

/-- Screened inverse decay length `κ_s(k) = √(k² + λ_s⁻²)`. -/
noncomputable def kappaS (lam_s k : ℝ) : ℝ :=
  Real.sqrt (k ^ 2 + 1 / lam_s ^ 2)

/-- Elementary Euler-product lower bound for `μ_min(k; h)` in Eq. (3.7). -/
noncomputable def muMinSlabClosed (eps_b eps_e eps_p_k kappa_s_k h k : ℝ) : ℝ :=
  1 / (eps_b + (1 / 2) * h * eps_e * kappa_s_k + eps_p_k * h ^ 2 * k ^ 2 / Real.pi ^ 2)

/-- Finite-`g_in` slab transverse relaxation factor `Θ_slab(s) = 1 - (12/s²)(1 - (2/s) tanh(s/2))`. -/
noncomputable def thetaSlab (s : ℝ) : ℝ :=
  1 - (12 / s ^ 2) * (1 - (2 / s) * Real.tanh (s / 2))

/-- Exact `O(k²)` slab dispersion-curvature undercut threshold `g_*(λ_s, h)` in Eq. (3.8) / `eq:thm1_gstar`. -/
noncomputable def gStarSlab (eps0 eps_b eps_e alpha_perp g_in lam_s h : ℝ) : ℝ :=
  let eps_p_slab :=
    if g_in = 0 then eps_b + 1 / (eps0 * alpha_perp)
    else eps_b + thetaSlab (h * Real.sqrt (alpha_perp / g_in)) / (eps0 * alpha_perp)
  h * lam_s ^ 2 * (3 * eps_e * lam_s + eps_p_slab * h) /
    (3 * eps0 * (2 * eps_b * lam_s + eps_e * h) ^ 2)

/-- One-dimensional Mehta–Silverman–Jacobs critical thickness `h_c^{1D} = 2 λ_eff ((ε₀ |α_z|)⁻¹ - ε_b)`. -/
noncomputable def hc1D (eps0 eps_b eps_e lam_s alpha_z : ℝ) : ℝ :=
  2 * (lam_s / eps_e) * (1 / (eps0 * |alpha_z|) - eps_b)

/-- Named classical PDE/spectral interface for Theorem 1(a) on `B_R` (`EXT-01`, `EXT-03`, `EXT-11`, `EXT-12`):
mean–fluctuation `H¹` splitting, Maxwell/TF uniform eigenmode orthogonality, scalar Neumann
Poincaré floor `μ₁^Neu(B_R) = β₁₁² / R²`, and attainment of the constant and toroidal vortex branches. -/
structure BallSpectralSetup (g R lam_unif beta11 : ℝ) where
  Field : Type
  zeroField : Field
  normSq : Field → ℝ
  gradSq : Field → ℝ
  depEnergy : Field → ℝ
  meanPart : Field → Field
  fluctPart : Field → Field
  normSq_nonneg : ∀ P, 0 ≤ normSq P
  gradSq_nonneg : ∀ P, 0 ≤ gradSq P
  depEnergy_nonneg : ∀ P, 0 ≤ depEnergy P
  normSq_split : ∀ P, normSq P = normSq (meanPart P) + normSq (fluctPart P)
  gradSq_split : ∀ P, gradSq P = gradSq (fluctPart P)
  depEnergy_split : ∀ P, 2 * depEnergy P = lam_unif * normSq (meanPart P) + 2 * depEnergy (fluctPart P)
  neumann_poincare : ∀ P, (beta11 ^ 2 / R ^ 2) * normSq (fluctPart P) ≤ gradSq (fluctPart P)
  unifMode : Field
  unif_normSq_pos : 0 < normSq unifMode
  unif_gradSq : gradSq unifMode = 0
  unif_dep : 2 * depEnergy unifMode = lam_unif * normSq unifMode
  vortMode : Field
  vort_normSq_pos : 0 < normSq vortMode
  vort_dep : depEnergy vortMode = 0
  vort_gradSq : gradSq vortMode = (beta11 ^ 2 / R ^ 2) * normSq vortMode

/-- Named classical PDE interface for Theorem 1(b) on a bounded connected Lipschitz domain (`EXT-01`, `EXT-03`):
mean–fluctuation split with bilinear symmetric depolarization operator bounded by `c = (ε₀ ε_b)⁻¹`. -/
structure LipschitzDepolSetup (a b c : ℝ) where
  Field : Type
  normSq : Field → ℝ
  gradEnergy : Field → ℝ
  depBilin : Field → Field → ℝ
  meanPart : Field → Field
  fluctPart : Field → Field
  normSq_nonneg : ∀ P, 0 ≤ normSq P
  normSq_split : ∀ P, normSq P = normSq (meanPart P) + normSq (fluctPart P)
  grad_lower : ∀ P, b * normSq (fluctPart P) ≤ gradEnergy P
  dep_symm : ∀ P Q, depBilin P Q = depBilin Q P
  dep_nonneg : ∀ P, 0 ≤ depBilin P P
  dep_split : ∀ P, depBilin P P =
    depBilin (meanPart P) (meanPart P) + 2 * depBilin (meanPart P) (fluctPart P) +
      depBilin (fluctPart P) (fluctPart P)
  dep_cauchy_schwarz : ∀ P Q, (depBilin P Q) ^ 2 ≤ depBilin P P * depBilin Q Q
  dep_mean_lower : ∀ P, a * normSq (meanPart P) ≤ depBilin (meanPart P) (meanPart P)
  dep_upper : ∀ Q, depBilin Q Q ≤ c * normSq Q

/-! ## 7. Theorem 2 — 3D Negative-Capacitance Regime Trichotomy & Multidomain Ceiling -/

/-- One-dimensional Salahuddin–Datta critical dielectric thickness `t_{D,c}^{1D}(t_F)`. -/
noncomputable def tDc1D (eps0 eps_b eps_D alpha_z t_F : ℝ) : ℝ :=
  (eps0 * |alpha_z| * eps_D / (1 - eps0 * eps_b * |alpha_z|)) * t_F

/-- Elementary Euler-product lower bound for `μ_min^NC(k; t_F, t_D)` (Eq. (4.3) / `eq:thm2_euler`). -/
noncomputable def muMinNCClosed (eps_b eps_D eps_p_k t_F t_D k : ℝ) : ℝ :=
  1 / (eps_b + t_F * eps_D * k * (Real.cosh (k * t_D) / Real.sinh (k * t_D)) +
    4 * eps_p_k * t_F ^ 2 * k ^ 2 / Real.pi ^ 2)

/-- Infinite-dielectric (`t_D = ∞`) Euler-product lower bound for `μ_min^NC(k; t_F, ∞)`. -/
noncomputable def muMinNCClosedInf (eps_b eps_D eps_p_k t_F k : ℝ) : ℝ :=
  1 / (eps_b + t_F * eps_D * k + 4 * eps_p_k * t_F ^ 2 * k ^ 2 / Real.pi ^ 2)

/-- Bilayer finite-`g_in` transverse relaxation factor `Θ(s) = 1 - (3/s²)(1 - (2/s) tanh(s/2))`. -/
noncomputable def thetaNC (s : ℝ) : ℝ :=
  1 - (3 / s ^ 2) * (1 - (2 / s) * Real.tanh (s / 2))

/-- Universal critical background factor `η_b^crit = 1 - (1 - 4√3/π + 12/π²) / (1 - π²/16) = 0.97249...`. -/
noncomputable def etaBCrit : ℝ :=
  1 - (1 - 4 * Real.sqrt 3 / Real.pi + 12 / Real.pi ^ 2) / (1 - Real.pi ^ 2 / 16)

/-- Domain-free capacitance amplification `A_DF = (1 - t_{D,c}^{1D} / t_D)⁻¹`. -/
noncomputable def ampDF (t_D t_Dc : ℝ) : ℝ :=
  1 / (1 - t_Dc / t_D)

/-- Sine-ramp wall energy `σ_sin = (π √6 / 8) √(g_∥ β_wall) P_s³`. -/
noncomputable def sigmaSin (g_par beta_wall P_s : ℝ) : ℝ :=
  (Real.pi * Real.sqrt 6 / 8) * Real.sqrt (g_par * beta_wall) * P_s ^ 3

/-- Optimal sine-ramp wall half-width `δ_* = (π √6 / 3) √(g_∥ / (β_wall P_s²))`. -/
noncomputable def deltaStar (g_par beta_wall P_s : ℝ) : ℝ :=
  (Real.pi * Real.sqrt 6 / 3) * Real.sqrt (g_par / (beta_wall * P_s ^ 2))

/-- Sine-ramp Kittel upper bound `e_Kittel^upper(t_F)` in Eq. (4.9) / `eq:thm2_kittel`. -/
noncomputable def kittelUpper (sigma_sin delta_star c_K P_s t_F : ℝ) : ℝ :=
  let d_star := Real.sqrt (sigma_sin * t_F / (c_K * P_s ^ 2))
  if 2 * delta_star ≤ d_star then 2 * Real.sqrt (c_K * sigma_sin * P_s ^ 2 * t_F)
  else sigma_sin * t_F / (2 * delta_star) + 2 * c_K * P_s ^ 2 * delta_star

/-- Voigt block-partitioned stiffness and electrostriction data for 2D-clamped intra-wall stiffness
`Δ_el^wall = vᵀ C_ff v`, `v = q_f + C_ff⁻¹ C_fc q_c` (Theorem 2(b)). -/
structure VoigtClampedData where
  C_cc : Matrix (Fin 3) (Fin 3) ℝ
  C_fc : Matrix (Fin 3) (Fin 3) ℝ
  C_ff : Matrix (Fin 3) (Fin 3) ℝ
  hC_ff : C_ff.PosDef
  q_c : Fin 3 → ℝ
  q_f : Fin 3 → ℝ

namespace VoigtClampedData

noncomputable def wallVector (d : VoigtClampedData) : Fin 3 → ℝ :=
  d.q_f + d.C_ff⁻¹.mulVec (d.C_fc.mulVec d.q_c)

noncomputable def deltaElWall (d : VoigtClampedData) : ℝ :=
  quadForm d.C_ff d.wallVector

/-- Full 2D-clamped elastic energy density `½ (e_c - q_c P_z², e_f - q_f P_z²)ᵀ C (...)`. -/
noncomputable def elasticDensity (d : VoigtClampedData) (e_c e_f : Fin 3 → ℝ) (Pz : ℝ) : ℝ :=
  let dc := e_c - (Pz ^ 2) • d.q_c
  let df := e_f - (Pz ^ 2) • d.q_f
  (1 / 2) * (quadForm d.C_cc dc + 2 * dotProduct df (d.C_fc.mulVec dc) + quadForm d.C_ff df)

end VoigtClampedData

/-! ## 8. Theorem 3 — Diffuse-`H¹` 3D Switching Lower Bounds & 3D Kittel Antiferroelectrics -/

/-- Explicit Gaussian-shift constant `κ₁ = √π / (2 (1 - e⁻¹)) = 1.40199...`. -/
noncomputable def kappa1Const : ℝ :=
  Real.sqrt Real.pi / (2 * (1 - Real.exp (-1)))

/-- Explicit Fourier–BV–`H⁻¹` constant `c₀ = 2¹² π⁴ / (3¹² κ₁⁶) = 0.098863...`. -/
noncomputable def c0Const : ℝ :=
  (2 : ℝ) ^ 12 * Real.pi ^ 4 / ((3 : ℝ) ^ 12 * kappa1Const ^ 6)

/-- Explicit weighted-AM-GM constant `K₁ = c₀⁻¹/⁹ 6²/³ / 7⁷/⁹ = 0.940008...`. -/
noncomputable def K1Const : ℝ :=
  c0Const ^ (-(1 : ℝ) / 9) * (6 : ℝ) ^ ((2 : ℝ) / 3) / (7 : ℝ) ^ ((7 : ℝ) / 9)

/-- Universal sharp-interface 3D Landauer constant `c_{3D}^sharp = 5⁵/² / (2 · 7⁷/² K₁⁹/²) = 0.040687...`. -/
noncomputable def c3DSharpConst : ℝ :=
  (5 : ℝ) ^ ((5 : ℝ) / 2) / (2 * (7 : ℝ) ^ ((7 : ℝ) / 2) * K1Const ^ ((9 : ℝ) / 2))

/-- Local bulk Kittel two-sublattice antiferroelectric energy density `w_AFE(P, Q_AF)`. -/
noncomputable def wAFE (alpha_P alpha_Q beta1 beta2 : ℝ) (P Q : Fin 3 → ℝ) : ℝ :=
  (alpha_P / 2) * dotProduct P P + (alpha_Q / 2) * dotProduct Q Q +
    (beta1 / 4) * ((dotProduct P P) ^ 2 + (dotProduct Q Q) ^ 2) +
    (beta2 / 2) * dotProduct P P * dotProduct Q Q

/-- Antipolar ground-state energy density `e_AFE(0) = -α_Q² / (4 β₁)`. -/
noncomputable def eAFE0 (alpha_Q beta1 : ℝ) : ℝ :=
  -(alpha_Q ^ 2) / (4 * beta1)

/-- Uniform-axial AFE tricritical depolarization threshold `λ₀^tricrit`. -/
noncomputable def lambda0Tricrit (alpha_P alpha_Q beta1 beta2 : ℝ) : ℝ :=
  ((2 * beta2 ^ 2 - 3 * beta1 ^ 2) / (beta1 * beta2)) * |alpha_Q| - alpha_P

/-- Pure axial FE branch Helmholtz energy `e_FE(P; λ₀) = ((α_P + λ₀)/2) P² + (β₁/4) P⁴`. -/
noncomputable def eAxialFE (alpha_P beta1 lam0 P : ℝ) : ℝ :=
  ((alpha_P + lam0) / 2) * P ^ 2 + (beta1 / 4) * P ^ 4

/-- Reduced canted axial AFE branch Helmholtz energy `e_AFE^red(P; λ₀)` (after eliminating `Q²`). -/
noncomputable def eAxialAFERed (alpha_P alpha_Q beta1 beta2 lam0 P : ℝ) : ℝ :=
  -(alpha_Q ^ 2) / (4 * beta1) +
    (1 / 2) * (alpha_P + lam0 + (beta2 / beta1) * |alpha_Q|) * P ^ 2 -
    ((beta2 ^ 2 - beta1 ^ 2) / (4 * beta1)) * P ^ 4

/-! ## 9. Theorem 4 — Polar Skyrmions, Lateral Derrick–Pohozaev Virial & Variational Bounds -/

/-- Exact shorted-slab (`λ_s = 0`) Fourier mode lateral-virial integrand in Eq. (6.3) / `eq:thm4_shorted`. -/
noncomputable def shortedModeVirial (k kz : ℝ) (u v : ℂ) : ℝ :=
  2 * (((starRingEnd ℂ (u + v)) *
    ((k ^ 2 : ℂ) * u + (((2 * k ^ 2 + kz ^ 2 : ℝ) : ℂ) * v))).re) / (k ^ 2 + kz ^ 2) ^ 2

/-- Mode-dependent `z`-uniform slab depolarization eigenvalue `λ_dep^{unif-z}(k; h)` in Theorem 4(b). -/
noncomputable def lambdaDepUnifZ (eps0 eps_b eps_e lam_s h k : ℝ) : ℝ :=
  1 / (eps0 * (eps_b * (k * h / 2) * (Real.cosh (k * h / 2) / Real.sinh (k * h / 2)) +
    eps_e * (Real.sqrt (k ^ 2 + 1 / lam_s ^ 2) * h / 2)))

/-- Uniform monodomain energy density `e_mono(h, λ_s) = -(|α_z| - λ₀)_+² / (4 β)`. -/
noncomputable def eMonoSlab (alpha_z_abs lam0 beta : ℝ) : ℝ :=
  -(max (alpha_z_abs - lam0) 0) ^ 2 / (4 * beta)

/-- Polar-vortex array condensation discriminant `Δ(d)` in Eq. (6.6) / `eq:thm4_vort`. -/
noncomputable def vortexDelta (alpha_z_abs alpha_perp g d h : ℝ) : ℝ :=
  alpha_z_abs * h ^ 2 - alpha_perp * d ^ 2 - g * Real.pi ^ 2 * (d ^ 2 + h ^ 2) ^ 2 / (d ^ 2 * h ^ 2)

/-- Polar-vortex condensation transverse threshold `α_⊥^onset(h) = |α_z| (h² / (4 π² ξ_z²) - 1)`. -/
noncomputable def alphaPerpOnset (alpha_z_abs g h : ℝ) : ℝ :=
  alpha_z_abs * (h ^ 2 / (4 * Real.pi ^ 2 * (g / alpha_z_abs)) - 1)

/-- Two-surface Kittel-stripe excess energy `e_Kittel^slab(h)` in Eq. (6.8). -/
noncomputable def eKittelSlab (sigma_sin delta_star c_K_slab P_s h : ℝ) : ℝ :=
  let d_star := Real.sqrt (sigma_sin * h / (2 * c_K_slab * P_s ^ 2))
  if 2 * delta_star ≤ d_star then 2 * Real.sqrt (2 * c_K_slab * sigma_sin * P_s ^ 2 / h)
  else sigma_sin / (2 * delta_star) + 4 * c_K_slab * P_s ^ 2 * delta_star / h

end FerroelectricLimits
