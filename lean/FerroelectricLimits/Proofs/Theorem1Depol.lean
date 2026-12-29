-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FerroelectricLimits.Defs
public import FerroelectricLimits.Proofs.Theorem5Flexo
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

/-!
# Proofs of Theorem 1 (3D Depolarization Extinction, Ball Toroidal Polar-Vortex Eigenvalue, and Slab Spectral Bounds)

Complete Lean 4 (`v4.37.1`) proofs of Theorem 1(a), 1(b), and 1(c) of version 1.
Includes elementary first-principles proofs of:
- `j₁'(x) = ((x² - 2) sin x + 2 x cos x) / x³`, unique smallest positive root `β₁₁ ∈ (π/2, 2π/3)`,
  and `β₁₁² < 5`;
- Modified spherical Bessel log-derivative `-s k₁'(s)/k₁(s) = 2 + s²/(1+s)`;
- Exact ball eigenvalue `Λ₁(B_R) = min(λ_unif^TF, g β₁₁²/R²)`, unique crossover radius `R_*(λ_s)`,
  and 6D crossover eigenspace (skew-symmetric 3×3 matrices ≃ ℝ³);
- General Lipschitz Young-inequality lower bound Eq. (3.3) and Maxwell ellipsoid bound Eq. (3.4);
- Direct calculus proof of the Euler-product inequality `1/y² < 1/(y tan y) + 4/π²` on `(0, π/2)`,
  unique slab root `ω₀(k, h) ∈ (0, π/h)`, closed-form lower bound Eq. (3.7), `Θ_slab(s) ∈ (0, 1]`,
  and finite-`g_in` undercut `h_c^{3D} < h_c^{1D}`.

All proofs are complete and use only standard Lean foundations.
-/

@[expose] public section

namespace FerroelectricLimits.Theorem1

open scoped BigOperators Matrix Topology
open Filter

/-! ## 1. Spherical Bessel `j₁`, Root `β₁₁`, and Modified Bessel `k₁` -/

/-- Exact derivative of `j₁(x) = sin x / x² - cos x / x` for `x ≠ 0`. -/
theorem sphericalBesselJ1_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt sphericalBesselJ1 (sphericalBesselJ1Deriv x) x := by
  unfold sphericalBesselJ1 sphericalBesselJ1Deriv
  have h1 : HasDerivAt (fun t => Real.sin t / t ^ 2)
      ((Real.cos x * x ^ 2 - Real.sin x * (2 * x)) / (x ^ 2) ^ 2) x := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact (Real.hasDerivAt_sin x).div hp (pow_ne_zero 2 hx)
  have h2 : HasDerivAt (fun t => Real.cos t / t)
      ((-Real.sin x * x - Real.cos x * 1) / x ^ 2) x :=
    (Real.hasDerivAt_cos x).div (hasDerivAt_id x) hx
  convert h1.sub h2 using 1
  field_simp [hx]
  ring

/-- Equivalence `j₁'(x) = 0 ↔ tan x = 2 x / (2 - x²)` away from `cos x = 0` and `x² = 2`. -/
theorem sphericalBesselJ1Deriv_eq_zero_iff_tan {x : ℝ} (hx : x ≠ 0)
    (hcos : Real.cos x ≠ 0) (hx2 : 2 - x ^ 2 ≠ 0) :
    sphericalBesselJ1Deriv x = 0 ↔ Real.tan x = 2 * x / (2 - x ^ 2) := by
  unfold sphericalBesselJ1Deriv
  rw [div_eq_zero_iff]
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  simp only [hx3, or_false]
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos hx2]
  constructor <;> intro h <;> linarith

/-- Existence and uniqueness of the smallest positive root `β₁₁` of `j₁'(x) = 0`,
satisfying `β₁₁ ∈ (π/2, 2π/3)` and `β₁₁² < 5` (strictly below the rigid-rotation threshold `√5`). -/
theorem exists_unique_beta11 :
    ∃ β11 : ℝ, Real.pi / 2 < β11 ∧ β11 < 2 * Real.pi / 3 ∧
      sphericalBesselJ1Deriv β11 = 0 ∧
      β11 ^ 2 < 5 ∧
      (∀ x : ℝ, 0 < x → x < β11 → 0 < sphericalBesselJ1Deriv x) ∧
      (∀ x : ℝ, β11 < x → x ≤ 2 * Real.pi / 3 → sphericalBesselJ1Deriv x < 0) := by
  let h : ℝ → ℝ := fun x => (x ^ 2 - 2) * Real.sin x + 2 * x * Real.cos x
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (x ^ 2 * Real.cos x) x := by
    intro x
    have ht1 : HasDerivAt (fun t : ℝ => (t ^ 2 - 2) * Real.sin t)
        ((2 * x) * Real.sin x + (x ^ 2 - 2) * Real.cos x) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2 - 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).sub_const 2
      exact hp.mul (Real.hasDerivAt_sin x)
    have ht2 : HasDerivAt (fun t : ℝ => 2 * t * Real.cos t)
        (2 * Real.cos x + (2 * x) * (-Real.sin x)) x := by
      have hp : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
      exact hp.mul (Real.hasDerivAt_cos x)
    convert ht1.add ht2 using 1
    ring
  have hh_pos_on_Ioc : ∀ x ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), 0 < h x := by
    intro x ⟨hx0, hxle⟩
    have hstrict : StrictMonoOn h (Set.Icc 0 (Real.pi / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hh_deriv t).deriv]
      exact mul_pos (sq_pos_of_pos ht.1) (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩)
    have h0 : h 0 = 0 := by simp [h]
    rw [← h0]
    exact hstrict ⟨le_rfl, by positivity⟩ ⟨le_of_lt hx0, hxle⟩ hx0
  have hh_strictAnti : StrictAntiOn h (Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hh_deriv t).deriv]
    have hcos_neg : Real.cos t < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [ht.2, Real.pi_pos])
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (by linarith [ht.1, Real.pi_pos])) hcos_neg
  have hh_left : 0 < h (Real.pi / 2) := hh_pos_on_Ioc (Real.pi / 2) ⟨by positivity, le_rfl⟩
  have hh_right : h (2 * Real.pi / 3) < 0 := by
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    dsimp [h]
    rw [hsin, hcos]
    -- Show `((4 π² / 9 - 2) * √3 / 2 - 2 π / 3) < 0`, i.e., `(4 π² - 18) √3 < 12 π`:
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    have hsq3_hi : Real.sqrt 3 < (1.7321 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hfac_pos : 0 < (2 * Real.pi / 3) ^ 2 - 2 := by nlinarith
    nlinarith
  have hcont : ContinuousOn h (Set.Icc (Real.pi / 2) (2 * Real.pi / 3)) :=
    fun t _ => (hh_deriv t).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Set.Icc (h (2 * Real.pi / 3)) (h (Real.pi / 2)) :=
    ⟨le_of_lt hh_right, le_of_lt hh_left⟩
  obtain ⟨β11, hβIcc, hβ0⟩ :=
    intermediate_value_Icc' (by linarith [Real.pi_pos]) hcont hmem
  have hβ_gt : Real.pi / 2 < β11 := lt_of_le_of_ne hβIcc.1 fun heq => by
    rw [← heq] at hβ0; linarith
  have hβ_lt : β11 < 2 * Real.pi / 3 := lt_of_le_of_ne hβIcc.2 fun heq => by
    rw [heq] at hβ0; linarith
  have hβ_sq : β11 ^ 2 < 5 := by
    have hpi_hi : Real.pi < (3.15 : ℝ) := lt_trans Real.pi_lt_d4 (by norm_num)
    nlinarith [Real.pi_pos]
  refine ⟨β11, hβ_gt, hβ_lt, ?_, hβ_sq, ?_, ?_⟩
  · unfold sphericalBesselJ1Deriv; change h β11 / β11 ^ 3 = 0; rw [hβ0, zero_div]
  · intro x hx0 hxlt
    unfold sphericalBesselJ1Deriv
    change 0 < h x / x ^ 3
    refine div_pos ?_ (pow_pos hx0 3)
    by_cases hle : x ≤ Real.pi / 2
    · exact hh_pos_on_Ioc x ⟨hx0, hle⟩
    · push Not at hle
      rw [← hβ0]
      exact hh_strictAnti ⟨le_of_lt hle, le_of_lt (lt_trans hxlt hβ_lt)⟩ hβIcc hxlt
  · intro x hxgt hxle
    unfold sphericalBesselJ1Deriv
    change h x / x ^ 3 < 0
    have hx0 : 0 < x := by linarith [Real.pi_pos]
    refine div_neg_of_neg_of_pos ?_ (pow_pos hx0 3)
    rw [← hβ0]
    exact hh_strictAnti hβIcc ⟨le_of_lt (lt_trans hβ_gt hxgt), hxle⟩ hxgt

/-- Exact modified spherical Bessel identity `-s k₁'(s) / k₁(s) = 2 + s² / (1 + s)` (Theorem 1 Step 2). -/
theorem modSphericalBesselK1_logDeriv {s : ℝ} (hs : 0 < s) :
    ∃ k1' : ℝ, HasDerivAt modSphericalBesselK1 k1' s ∧
      -s * k1' / modSphericalBesselK1 s = 2 + s ^ 2 / (1 + s) := by
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have h1s_ne : 1 + s ≠ 0 := by linarith
  have hk1_pos : 0 < modSphericalBesselK1 s := by
    unfold modSphericalBesselK1; positivity
  -- Rewrite `modSphericalBesselK1 t = Real.exp (-t) * (t⁻¹ + t⁻¹ ^ 2)`:
  have hderiv : HasDerivAt modSphericalBesselK1
      ((-Real.exp (-s)) * (1 + 1 / s) / s +
        Real.exp (-s) * (-(1 / s ^ 2) * s - (1 + 1 / s)) / s ^ 2) s := by
    unfold modSphericalBesselK1
    have hnum : HasDerivAt (fun t => Real.exp (-t) * (1 + 1 / t))
        ((-Real.exp (-s)) * (1 + 1 / s) + Real.exp (-s) * (-(1 / s ^ 2))) s := by
      have hexp : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-s)) s := by
        have h0 := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
        convert h0 using 1
        · ext t; rfl
        · ring
      have hinv : HasDerivAt (fun t : ℝ => 1 + 1 / t) (-(1 / s ^ 2)) s := by
        have h0 := (hasDerivAt_inv hs_ne).const_add (1 : ℝ)
        convert h0 using 1
        · ext t; simp [one_div]
        · simp [one_div]
      exact hexp.mul hinv
    have hdiv := hnum.div (hasDerivAt_id s) hs_ne
    convert hdiv using 1
    · ext t; rfl
    · dsimp; field_simp [hs_ne]; ring
  refine ⟨_, hderiv, ?_⟩
  unfold modSphericalBesselK1
  have hexp_ne : Real.exp (-s) ≠ 0 := ne_of_gt (Real.exp_pos _)
  field_simp [hs_ne, h1s_ne, hexp_ne]
  ring

/-! ## 2. Theorem 1(a): Exact 3D Ball Eigenvalue, Unique Crossover Radius & 6D Eigenspace -/

/-- Theorem 1(a): Exact all-vector screened ball eigenvalue `Λ₁(B_R) = min(λ_unif, g β₁₁² / R²)`
on any `BallSpectralSetup g R lam_unif beta11`. -/
theorem theorem1a_ball_eigenvalue {g R lam_unif beta11 : ℝ}
    (hg : 0 < g) (_hR : 0 < R) (S : BallSpectralSetup g R lam_unif beta11) :
    let Λ1 := min lam_unif (g * beta11 ^ 2 / R ^ 2)
    (∀ P : S.Field, Λ1 * S.normSq P ≤ g * S.gradSq P + 2 * S.depEnergy P) ∧
    (g * S.gradSq S.unifMode + 2 * S.depEnergy S.unifMode = lam_unif * S.normSq S.unifMode) ∧
    (g * S.gradSq S.vortMode + 2 * S.depEnergy S.vortMode =
      (g * beta11 ^ 2 / R ^ 2) * S.normSq S.vortMode) ∧
    (sInf { r : ℝ | ∃ P : S.Field, 0 < S.normSq P ∧
      r = (g * S.gradSq P + 2 * S.depEnergy P) / S.normSq P } = Λ1) := by
  intro Λ1
  have hlower : ∀ P : S.Field, Λ1 * S.normSq P ≤ g * S.gradSq P + 2 * S.depEnergy P := by
    intro P
    have hns := S.normSq_split P
    have hgs := S.gradSq_split P
    have hds := S.depEnergy_split P
    have hnp := S.neumann_poincare P
    have hdnn := S.depEnergy_nonneg (S.fluctPart P)
    have h0nn := S.normSq_nonneg (S.meanPart P)
    have h1nn := S.normSq_nonneg (S.fluctPart P)
    have hmin1 : Λ1 ≤ lam_unif := min_le_left _ _
    have hmin2 : Λ1 ≤ g * beta11 ^ 2 / R ^ 2 := min_le_right _ _
    have hmul : (g * beta11 ^ 2 / R ^ 2) * S.normSq (S.fluctPart P) ≤ g * S.gradSq (S.fluctPart P) := by
      have h1 : g * ((beta11 ^ 2 / R ^ 2) * S.normSq (S.fluctPart P)) ≤ g * S.gradSq (S.fluctPart P) :=
        mul_le_mul_of_nonneg_left hnp (le_of_lt hg)
      have h2 : (g * beta11 ^ 2 / R ^ 2) * S.normSq (S.fluctPart P) =
          g * ((beta11 ^ 2 / R ^ 2) * S.normSq (S.fluctPart P)) := by ring
      linarith
    rw [hns, hgs, hds]
    nlinarith
  have hunif : g * S.gradSq S.unifMode + 2 * S.depEnergy S.unifMode = lam_unif * S.normSq S.unifMode := by
    rw [S.unif_gradSq, S.unif_dep]; ring
  have hvort : g * S.gradSq S.vortMode + 2 * S.depEnergy S.vortMode =
      (g * beta11 ^ 2 / R ^ 2) * S.normSq S.vortMode := by
    rw [S.vort_dep, S.vort_gradSq]; ring
  refine ⟨hlower, hunif, hvort, ?_⟩
  apply le_antisymm
  · have hbdd : BddBelow { r : ℝ | ∃ P : S.Field, 0 < S.normSq P ∧
        r = (g * S.gradSq P + 2 * S.depEnergy P) / S.normSq P } := by
      refine ⟨Λ1, ?_⟩
      rintro r ⟨P, hP, rfl⟩
      exact (le_div_iff₀ hP).mpr (hlower P)
    refine le_min ?_ ?_
    · have hmem : lam_unif ∈ { r : ℝ | ∃ P : S.Field, 0 < S.normSq P ∧
          r = (g * S.gradSq P + 2 * S.depEnergy P) / S.normSq P } :=
        ⟨S.unifMode, S.unif_normSq_pos, by rw [hunif, mul_div_cancel_right₀ _ (ne_of_gt S.unif_normSq_pos)]⟩
      exact csInf_le hbdd hmem
    · have hmem : g * beta11 ^ 2 / R ^ 2 ∈ { r : ℝ | ∃ P : S.Field, 0 < S.normSq P ∧
          r = (g * S.gradSq P + 2 * S.depEnergy P) / S.normSq P } :=
        ⟨S.vortMode, S.vort_normSq_pos, by rw [hvort, mul_div_cancel_right₀ _ (ne_of_gt S.vort_normSq_pos)]⟩
      exact csInf_le hbdd hmem
  · refine le_csInf ⟨_, ⟨S.unifMode, S.unif_normSq_pos, rfl⟩⟩ ?_
    rintro r ⟨P, hP, rfl⟩
    exact (le_div_iff₀ hP).mpr (hlower P)

/-- Theorem 1(a): Unique quadratic crossover radius `R_*(λ_s) > 0` solving
`g β₁₁² / R_*² = λ_unif^TF(R_*, λ_s)` for finite `λ_s > 0`, and explicit `R_*(∞)` for unscreened balls. -/
theorem theorem1a_unique_crossover_radius {g beta11 eps0 eps_b eps_e lam_s : ℝ}
    (hg : 0 < g) (hβ : 0 < beta11) (heps0 : 0 < eps0) (heps_b : 0 < eps_b)
    (heps_e : 0 < eps_e) (hlam : 0 < lam_s) :
    (∃! Rstar : ℝ, 0 < Rstar ∧
      g * beta11 ^ 2 / Rstar ^ 2 = lambdaUnifTF eps0 eps_b eps_e Rstar lam_s) ∧
    (let Rinf := beta11 * Real.sqrt (g * eps0 * (eps_b + 2 * eps_e))
     0 < Rinf ∧ g * beta11 ^ 2 / Rinf ^ 2 = lambdaUnifUnscreened eps0 eps_b eps_e) := by
  -- Work in dimensionless `s = R / lam_s > 0`:
  -- `g β₁₁² / (lam_s² s²) = 1 / (eps0 (eps_b + eps_e (2 + s²/(1+s))))`
  -- `↔ ϕ(s) := s² / (eps_b + eps_e (2 + s²/(1+s))) = g β₁₁² eps0 / lam_s² =: target > 0`.
  let target : ℝ := g * beta11 ^ 2 * eps0 / lam_s ^ 2
  have htarget : 0 < target := by positivity
  let φ : ℝ → ℝ := fun s => s ^ 2 / (eps_b + eps_e * (2 + s ^ 2 / (1 + s)))
  have hden_pos : ∀ s : ℝ, 0 ≤ s → 0 < eps_b + eps_e * (2 + s ^ 2 / (1 + s)) := fun s hs => by
    have : 0 < 1 + s := by linarith
    positivity
  -- Strict monotonicity of `φ` on `[0, ∞)`:
  -- `φ(s) = s² (1+s) / ((eps_b + 2 eps_e)(1+s) + eps_e s²)`:
  -- for `0 ≤ s₁ < s₂`, cross-multiplying numerator difference is
  -- `(eps_b + 2 eps_e) (1+s₁)(1+s₂)(s₂² - s₁²) + eps_e s₁² s₂² (s₂ - s₁) > 0`!
  have hφ_strictMono : StrictMonoOn φ (Set.Ici 0) := by
    intro s1 hs1 s2 hs2 hlt
    have hs1' : 0 ≤ s1 := hs1
    have hs2' : 0 ≤ s2 := hs2
    have hd1 : 0 < eps_b + eps_e * (2 + s1 ^ 2 / (1 + s1)) := hden_pos s1 hs1'
    have hd2 : 0 < eps_b + eps_e * (2 + s2 ^ 2 / (1 + s2)) := hden_pos s2 hs2'
    dsimp [φ]
    rw [div_lt_div_iff₀ hd1 hd2]
    have h1s1 : 0 < 1 + s1 := by linarith
    have h1s2 : 0 < 1 + s2 := by linarith
    -- Multiply by `(1+s1)*(1+s2) > 0`:
    have hdiff : 0 < (eps_b + 2 * eps_e) * (1 + s1) * (1 + s2) * (s2 ^ 2 - s1 ^ 2) +
        eps_e * s1 ^ 2 * s2 ^ 2 * (s2 - s1) := by
      have h1 : 0 < (eps_b + 2 * eps_e) * (1 + s1) * (1 + s2) * (s2 ^ 2 - s1 ^ 2) := by
        have : 0 < s2 ^ 2 - s1 ^ 2 := by nlinarith
        positivity
      have h2 : 0 ≤ eps_e * s1 ^ 2 * s2 ^ 2 * (s2 - s1) := by
        have : 0 ≤ s2 - s1 := by linarith
        positivity
      linarith
    have hid : (s2 ^ 2 * (eps_b + eps_e * (2 + s1 ^ 2 / (1 + s1))) -
        s1 ^ 2 * (eps_b + eps_e * (2 + s2 ^ 2 / (1 + s2)))) * ((1 + s1) * (1 + s2)) =
        (eps_b + 2 * eps_e) * (1 + s1) * (1 + s2) * (s2 ^ 2 - s1 ^ 2) +
        eps_e * s1 ^ 2 * s2 ^ 2 * (s2 - s1) := by
      field_simp [ne_of_gt h1s1, ne_of_gt h1s2]; ring
    nlinarith [mul_pos h1s1 h1s2]
  -- Existence by IVT on `[0, S_big]` where `φ(S_big) > target`:
  -- Note for `s ≥ 1`, `s²/(1+s) ≤ s`, so `eps_b + eps_e(2 + s²/(1+s)) ≤ (eps_b + 2 eps_e + eps_e) s = (eps_b + 3 eps_e) s`,
  -- hence `φ(s) ≥ s / (eps_b + 3 eps_e)`. Choose `S_big = max 1 (target * (eps_b + 3 eps_e) + 1)`!
  let Sbig : ℝ := max 1 (target * (eps_b + 3 * eps_e) + 1)
  have hSbig_ge1 : 1 ≤ Sbig := le_max_left _ _
  have hSbig_pos : 0 < Sbig := by linarith
  have hφ_big : target < φ Sbig := by
    have hden_le : eps_b + eps_e * (2 + Sbig ^ 2 / (1 + Sbig)) ≤ (eps_b + 3 * eps_e) * Sbig := by
      have hfrac : Sbig ^ 2 / (1 + Sbig) ≤ Sbig := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      nlinarith
    have htarget_lt : target * ((eps_b + 3 * eps_e) * Sbig) < Sbig ^ 2 := by
      have hge : target * (eps_b + 3 * eps_e) + 1 ≤ Sbig := le_max_right _ _
      nlinarith
    dsimp [φ]
    rw [lt_div_iff₀ (hden_pos Sbig (le_of_lt hSbig_pos))]
    nlinarith
  have hφ_cont : ContinuousOn φ (Set.Icc 0 Sbig) := by
    intro s hs
    have h1s : 1 + s ≠ 0 := by linarith [hs.1]
    have hd : eps_b + eps_e * (2 + s ^ 2 / (1 + s)) ≠ 0 := ne_of_gt (hden_pos s hs.1)
    have hpow : ContinuousAt (fun t : ℝ => t ^ 2) s := continuousAt_id.pow 2
    exact (hpow.div
      (continuousAt_const.add (continuousAt_const.mul
        (continuousAt_const.add (hpow.div (continuousAt_const.add continuousAt_id) h1s))))
      hd).continuousWithinAt
  have hφ0 : φ 0 = 0 := by simp [φ]
  obtain ⟨sstar, hsIcc, hφs⟩ :=
    intermediate_value_Icc (le_of_lt hSbig_pos) hφ_cont ⟨by rw [hφ0]; exact le_of_lt htarget, le_of_lt hφ_big⟩
  have hs_pos : 0 < sstar := lt_of_le_of_ne hsIcc.1 fun heq => by rw [← heq, hφ0] at hφs; linarith
  have hiff : ∀ R : ℝ, 0 < R →
      (g * beta11 ^ 2 / R ^ 2 = lambdaUnifTF eps0 eps_b eps_e R lam_s ↔ φ (R / lam_s) = target) := by
    intro R hR
    have hs : 0 < R / lam_s := div_pos hR hlam
    have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hR)
    have hlam2 : lam_s ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hlam)
    have hd : 0 < eps_b + eps_e * (2 + (R / lam_s) ^ 2 / (1 + R / lam_s)) := hden_pos _ (le_of_lt hs)
    unfold lambdaUnifTF
    dsimp [φ, target]
    rw [div_eq_div_iff hR2 (ne_of_gt (mul_pos heps0 hd)), div_eq_div_iff (ne_of_gt hd) hlam2]
    constructor <;> intro h
    · apply mul_right_cancel₀ hlam2
      have : (R / lam_s) ^ 2 * lam_s ^ 2 = R ^ 2 := by field_simp [ne_of_gt hlam]
      nlinarith
    · have : (R / lam_s) ^ 2 * lam_s ^ 2 = R ^ 2 := by field_simp [ne_of_gt hlam]
      nlinarith
  constructor
  · refine ⟨sstar * lam_s, ⟨mul_pos hs_pos hlam, (hiff _ (mul_pos hs_pos hlam)).mpr (by
      rwa [mul_div_cancel_right₀ _ (ne_of_gt hlam)])⟩, ?_⟩
    rintro R ⟨hR, heq⟩
    have h1 : φ (R / lam_s) = φ sstar := ((hiff R hR).mp heq).trans hφs.symm
    have h2 : R / lam_s = sstar := hφ_strictMono.injOn (le_of_lt (div_pos hR hlam)) (le_of_lt hs_pos) h1
    rw [← h2, div_mul_cancel₀ _ (ne_of_gt hlam)]
  · intro Rinf
    have hrad : 0 < g * eps0 * (eps_b + 2 * eps_e) := by positivity
    have hRinf_pos : 0 < Rinf := mul_pos hβ (Real.sqrt_pos.mpr hrad)
    refine ⟨hRinf_pos, ?_⟩
    unfold lambdaUnifUnscreened
    have hsq : Rinf ^ 2 = beta11 ^ 2 * (g * eps0 * (eps_b + 2 * eps_e)) := by
      dsimp [Rinf]; rw [mul_pow, Real.sq_sqrt (le_of_lt hrad)]
    rw [hsq]
    field_simp [ne_of_gt hg, ne_of_gt hβ, ne_of_gt heps0, ne_of_gt (show 0 < eps_b + 2 * eps_e by positivity)]

/-- Theorem 1(a), 6D crossover eigenspace characterization:
a `3 × 3` real matrix `M` satisfies `rᵀ M r = 0` for all `r ∈ ℝ³` iff `M` is skew-symmetric,
equivalently iff there is a unique `b ∈ ℝ³` such that `M r = b × r` for all `r ∈ ℝ³`.
Combined with uniform `a ∈ ℝ³`, the crossover ground eigenspace has dimension `3 + 3 = 6`. -/
theorem theorem1a_skew_cross_product (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ r : Fin 3 → ℝ, dotProduct r (M.mulVec r) = 0) ↔
    ∃! b : Fin 3 → ℝ, ∀ r : Fin 3 → ℝ,
      M.mulVec r = ![b 1 * r 2 - b 2 * r 1, b 2 * r 0 - b 0 * r 2, b 0 * r 1 - b 1 * r 0] := by
  constructor
  · intro h0
    -- Polarization: `M i i = 0` and `M i j + M j i = 0`:
    have hdiag : ∀ i : Fin 3, M i i = 0 := by
      intro i
      have hi := h0 (Pi.single i 1)
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
    have hskew : ∀ i j : Fin 3, M i j + M j i = 0 := by
      intro i j
      have hij := h0 (Pi.single i 1 + Pi.single j 1)
      have hi := h0 (Pi.single i 1)
      have hj := h0 (Pi.single j 1)
      have hexp : dotProduct (Pi.single i 1 + Pi.single j 1)
          (M.mulVec (Pi.single i 1 + Pi.single j 1)) = M i i + M i j + M j i + M j j := by
        simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
        have hcell : ∀ a b : Fin 3, dotProduct (Pi.single a (1 : ℝ)) (M.mulVec (Pi.single b 1)) = M a b := by
          intro a b
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hcell i i, hcell i j, hcell j i, hcell j j]
        ring
      have hmi := hdiag i
      have hmj := hdiag j
      linarith
    -- Witness `b = ![M 2 1, M 0 2, M 1 0]`:
    refine ⟨![M 2 1, M 0 2, M 1 0], ?_, ?_⟩
    · intro r
      have h00 := hdiag 0; have h11 := hdiag 1; have h22 := hdiag 2
      have h01 := hskew 0 1; have h02 := hskew 0 2; have h12 := hskew 1 2
      ext i; fin_cases i <;> dsimp
      · change (M.mulVec r) 0 = M 0 2 * r 2 - M 1 0 * r 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [h00, show M 0 1 = -M 1 0 by linarith]; ring
      · change (M.mulVec r) 1 = M 1 0 * r 0 - M 2 1 * r 2
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [h11, show M 1 2 = -M 2 1 by linarith]; ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [h22, show M 2 0 = -M 0 2 by linarith]; ring
    · intro b hb
      have he0 := hb ![1, 0, 0]
      have he1 := hb ![0, 1, 0]
      have he2 := hb ![0, 0, 1]
      have h01 := congrFun he1 0
      have h10 := congrFun he0 1
      have h21 := congrFun he1 2
      have h02 := congrFun he2 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h01 h10 h21 h02
      ext i; fin_cases i <;> dsimp
      · change b 0 = M 2 1; linarith
      · change b 1 = M 0 2; linarith
      · linarith
  · rintro ⟨b, hb, _⟩ r
    rw [hb r]
    simp [dotProduct, Fin.sum_univ_three]
    ring

/-! ## 3. Theorem 1(b): General Bounded Connected Lipschitz & Ellipsoid Lower Bounds -/

/-- Theorem 1(b), Eq. (3.3) / `eq:thm1_lipschitz`: positive lower bound on any bounded connected
Lipschitz 3D body via Young's inequality optimization over `x ∈ (0, 1)`. -/
theorem theorem1b_lipschitz_lower_bound {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hca : a ≤ c)
    (L : LipschitzDepolSetup a b c) :
    0 < lipschitzLowerBound a b c ∧
    ∀ P : L.Field, lipschitzLowerBound a b c * L.normSq P ≤ L.gradEnergy P + L.depBilin P P := by
  have hdisc_pos : 0 < (a + b + c) ^ 2 - 4 * a * b := by
    have : (a + b + c) ^ 2 - 4 * a * b = (a - b) ^ 2 + 2 * c * (a + b) + c ^ 2 := by ring
    nlinarith
  have hden_pos : 0 < a + b + c + Real.sqrt ((a + b + c) ^ 2 - 4 * a * b) := by
    linarith [Real.sqrt_nonneg ((a + b + c) ^ 2 - 4 * a * b)]
  have hlb_pos : 0 < lipschitzLowerBound a b c :=
    div_pos (by positivity) hden_pos
  refine ⟨hlb_pos, fun P => ?_⟩
  -- Let `x_* = 2 b / (a + b + c + √((a + b + c)² - 4ab)) ∈ (0, 1)`:
  let D := Real.sqrt ((a + b + c) ^ 2 - 4 * a * b)
  let x := 2 * b / (a + b + c + D)
  have hD_sq : D ^ 2 = (a + b + c) ^ 2 - 4 * a * b := Real.sq_sqrt (le_of_lt hdisc_pos)
  have hx_pos : 0 < x := div_pos (by linarith) hden_pos
  have hx_lt1 : x < 1 := by
    dsimp [x]; rw [div_lt_one hden_pos]
    have hD_gt : b - a < D := by
      by_cases hba : b ≤ a
      · linarith [Real.sqrt_pos.mpr hdisc_pos]
      · push Not at hba
        have : (b - a) ^ 2 < D ^ 2 := by rw [hD_sq]; nlinarith
        nlinarith [Real.sqrt_nonneg ((a + b + c) ^ 2 - 4 * a * b)]
    linarith
  have h1mx_pos : 0 < 1 - x := by linarith
  -- Quadratic identity `a x² - (a + b + c) x + b = 0`, equivalently `a x = b - c x / (1 - x)`:
  have hquad : a * x ^ 2 - (a + b + c) * x + b = 0 := by
    have hden_ne : a + b + c + D ≠ 0 := ne_of_gt hden_pos
    dsimp [x]
    apply mul_right_cancel₀ (pow_ne_zero 2 hden_ne)
    have hcalc : (a * (2 * b / (a + b + c + D)) ^ 2 - (a + b + c) * (2 * b / (a + b + c + D)) + b) *
        (a + b + c + D) ^ 2 = b * (D ^ 2 - ((a + b + c) ^ 2 - 4 * a * b)) := by
      field_simp [hden_ne]; ring
    rw [hcalc, hD_sq]; ring
  have hbranch : a * x = b - c * x / (1 - x) := by
    have h1 : (a * x - b) * (1 - x) + c * x = 0 := by linarith
    have : (b - a * x) * (1 - x) = c * x := by linarith
    rw [eq_sub_iff_add_eq]
    have : c * x / (1 - x) = b - a * x := (div_eq_iff (ne_of_gt h1mx_pos)).mpr this.symm
    linarith
  have hax_eq : a * x = lipschitzLowerBound a b c := by
    unfold lipschitzLowerBound; dsimp [x, D]; ring
  -- Young's inequality on `depBilin (P₀ + P~) (P₀ + P~)`:
  -- `2 depBilin P₀ P~ ≥ -(1 - x) depBilin P₀ P₀ - (1 / (1 - x)) depBilin P~ P~`!
  set d0 := L.depBilin (L.meanPart P) (L.meanPart P)
  set d1 := L.depBilin (L.fluctPart P) (L.fluctPart P)
  set d01 := L.depBilin (L.meanPart P) (L.fluctPart P)
  have hd0_nn : 0 ≤ d0 := L.dep_nonneg (L.meanPart P)
  have hd1_nn : 0 ≤ d1 := L.dep_nonneg (L.fluctPart P)
  have hCS : d01 ^ 2 ≤ d0 * d1 := L.dep_cauchy_schwarz (L.meanPart P) (L.fluctPart P)
  have hYoung : (1 - x) * d0 + (1 / (1 - x)) * d1 + 2 * d01 ≥ 0 := by
    have hsq : 0 ≤ (Real.sqrt (1 - x) * Real.sqrt d0 - Real.sqrt d1 / Real.sqrt (1 - x)) ^ 2 := sq_nonneg _
    have hsqrt_prod : 2 * Real.sqrt d0 * Real.sqrt d1 ≤ (1 - x) * d0 + (1 / (1 - x)) * d1 := by
      have hsr : Real.sqrt (1 - x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mx_pos)
      have hexp : (Real.sqrt (1 - x) * Real.sqrt d0 - Real.sqrt d1 / Real.sqrt (1 - x)) ^ 2 =
          (1 - x) * d0 - 2 * Real.sqrt d0 * Real.sqrt d1 + (1 / (1 - x)) * d1 := by
        rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt (le_of_lt h1mx_pos),
          Real.sq_sqrt hd0_nn, Real.sq_sqrt hd1_nn]
        field_simp [hsr, ne_of_gt h1mx_pos]
      linarith
    have h2abs : |d01| ≤ Real.sqrt d0 * Real.sqrt d1 := by
      rw [← Real.sqrt_mul hd0_nn]
      exact Real.abs_le_sqrt hCS
    have h2 : -2 * Real.sqrt d0 * Real.sqrt d1 ≤ 2 * d01 := by linarith [(abs_le.mp h2abs).1]
    linarith
  have hdep_lb : x * d0 - (x / (1 - x)) * d1 ≤ L.depBilin P P := by
    have hsp := L.dep_split P
    have hcoef : 1 - 1 / (1 - x) = -(x / (1 - x)) := by field_simp [ne_of_gt h1mx_pos]; ring
    nlinarith
  have h1 : a * x * L.normSq (L.meanPart P) ≤ x * d0 := by
    have := L.dep_mean_lower P; nlinarith
  have h2 : (x / (1 - x)) * d1 ≤ (c * x / (1 - x)) * L.normSq (L.fluctPart P) := by
    have := L.dep_upper (L.fluctPart P)
    have hpos : 0 ≤ x / (1 - x) := div_nonneg (le_of_lt hx_pos) (le_of_lt h1mx_pos)
    have hmul := mul_le_mul_of_nonneg_left this hpos
    linarith [show x / (1 - x) * (c * L.normSq (L.fluctPart P)) =
      (c * x / (1 - x)) * L.normSq (L.fluctPart P) by ring]
  have h3 := L.grad_lower P
  have h4 : (b - c * x / (1 - x)) * L.normSq (L.fluctPart P) = a * x * L.normSq (L.fluctPart P) := by
    rw [hbranch]
  rw [← hax_eq, L.normSq_split P]
  nlinarith

/-- Theorem 1(b), Eq. (3.4) / `eq:thm1_ellipsoid`: on an unscreened ellipsoid where Maxwell
orthogonality kills the mean–fluctuation cross term (`depBilin (meanPart P) (fluctPart P) = 0`),
the bound sharpens directly to `min a b`. -/
theorem theorem1b_ellipsoid_lower_bound {a b c : ℝ}
    (L : LipschitzDepolSetup a b c)
    (hMaxwell : ∀ P : L.Field, L.depBilin (L.meanPart P) (L.fluctPart P) = 0) :
    ∀ P : L.Field, min a b * L.normSq P ≤ L.gradEnergy P + L.depBilin P P := by
  intro P
  have hsp := L.dep_split P
  rw [hMaxwell P] at hsp
  have hd0 := L.dep_mean_lower P
  have hd1 := L.dep_nonneg (L.fluctPart P)
  have hg := L.grad_lower P
  have h0nn := L.normSq_nonneg (L.meanPart P)
  have h1nn := L.normSq_nonneg (L.fluctPart P)
  rw [L.normSq_split P]
  nlinarith [min_le_left a b, min_le_right a b]

/-! ## 4. Theorem 1(c): Elementary Euler-Product Inequality, Slab Root & `g_*(λ_s, h)` -/

/-- Direct elementary calculus proof of the Euler-product inequality (used in both Theorem 1(c)
Eq. (3.7) and Theorem 2(a) Eq. (4.3)): for all `y ∈ (0, π/2)`,
`1 / y² < 1 / (y tan y) + 4 / π²` (equivalently `tan y / y < (1 - 4 y² / π²)⁻¹`). -/
theorem euler_tan_ineq {y : ℝ} (hy0 : 0 < y) (hypi : y < Real.pi / 2) :
    1 / y ^ 2 < 1 / (y * Real.tan y) + 4 / Real.pi ^ 2 := by
  have hcos : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, hypi⟩
  have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_pos])
  have htan : 0 < Real.tan y := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin hcos
  -- Equivalent to `F(y) := y cos y - (1 - 4 y² / π²) sin y > 0` on `(0, π/2)`:
  let F : ℝ → ℝ := fun t => t * Real.cos t - (1 - 4 * t ^ 2 / Real.pi ^ 2) * Real.sin t
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hpi_gt3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hpi_lt32 : Real.pi < (3.2 : ℝ) := lt_trans Real.pi_lt_d4 (by norm_num)
  have hpi2_gt8 : 8 < Real.pi ^ 2 := by nlinarith
  have hpi2_lt12 : Real.pi ^ 2 < 12 := by nlinarith
  have hF_pos : 0 < F y := by
    have hF_deriv : ∀ t : ℝ, HasDerivAt F
        ((4 * t ^ 2 / Real.pi ^ 2) * Real.cos t - (1 - 8 / Real.pi ^ 2) * t * Real.sin t) t := by
      intro t
      have ht1 : HasDerivAt (fun s : ℝ => s * Real.cos s)
          (1 * Real.cos t + t * (-Real.sin t)) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
      have ht2 : HasDerivAt (fun s : ℝ => (1 - 4 * s ^ 2 / Real.pi ^ 2) * Real.sin s)
          ((-(8 * t / Real.pi ^ 2)) * Real.sin t + (1 - 4 * t ^ 2 / Real.pi ^ 2) * Real.cos t) t := by
        have hp : HasDerivAt (fun s : ℝ => 1 - 4 * s ^ 2 / Real.pi ^ 2) (-(8 * t / Real.pi ^ 2)) t := by
          have h1 : HasDerivAt (fun s : ℝ => 4 * s ^ 2 / Real.pi ^ 2) (4 * (2 * t) / Real.pi ^ 2) t := by
            simpa using ((hasDerivAt_pow 2 t).const_mul 4).div_const (Real.pi ^ 2)
          convert h1.const_sub (1 : ℝ) using 1; ring
        exact hp.mul (Real.hasDerivAt_sin t)
      convert ht1.sub ht2 using 1
      ring
    -- Define `q(t) = tan t / t` on `(0, π/2)`, strictly increasing with `lim_{0+} = 1` and `lim_{π/2-} = +∞`:
    let q : ℝ → ℝ := fun t => Real.tan t / t
    let c0 : ℝ := 4 / (Real.pi ^ 2 - 8)
    have hc0_gt1 : 1 < c0 := by
      dsimp [c0]; rw [one_lt_div (by linarith)]; linarith
    have hq_strictMono : StrictMonoOn q (Set.Ioo 0 (Real.pi / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
      · intro t ht
        have hct : Real.cos t ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩)
        exact ((Real.continuousAt_tan.mpr hct).div continuousAt_id (ne_of_gt ht.1)).continuousWithinAt
      · intro t ht
        rw [interior_Ioo] at ht
        have hct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩
        have hdtan : HasDerivAt Real.tan (1 / Real.cos t ^ 2) t := Real.hasDerivAt_tan (ne_of_gt hct)
        have hdq : HasDerivAt q ((t - Real.sin t * Real.cos t) / (t ^ 2 * Real.cos t ^ 2)) t := by
          have h1 := hdtan.div (hasDerivAt_id t) (ne_of_gt ht.1)
          convert h1 using 1
          · ext x; rfl
          · dsimp; rw [Real.tan_eq_sin_div_cos]
            field_simp [ne_of_gt ht.1, ne_of_gt hct]
        rw [hdq.deriv]
        refine div_pos ?_ (mul_pos (sq_pos_of_pos ht.1) (sq_pos_of_pos hct))
        have h2t : Real.sin (2 * t) < 2 * t := Real.sin_lt (by linarith [ht.1])
        rw [Real.sin_two_mul] at h2t
        linarith
    -- Existence of `y0 ∈ (0, π/2)` with `q y0 = c0`:
    have hq_lim0 : Tendsto q (𝓝[>] 0) (𝓝 1) := by
      have hsin0 : Tendsto (fun t => Real.sin t / t) (𝓝[>] 0) (𝓝 1) := by
        have h1 : HasDerivAt Real.sin (Real.cos 0) 0 := Real.hasDerivAt_sin 0
        rw [Real.cos_zero] at h1
        have h2 := h1.tendsto_slope_zero_right
        refine h2.congr fun t => ?_
        simp [div_eq_inv_mul]
      have hcos0 : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
        have hc := Real.continuous_cos.continuousAt (x := (0 : ℝ)) |>.tendsto
        rw [Real.cos_zero] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      have hdiv := hsin0.div hcos0 one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
      simp [q, Real.tan_eq_sin_div_cos, div_div, mul_comm]
    have hq_limpi : Tendsto q (𝓝[<] (Real.pi / 2)) atTop := by
      have htan_top : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := Real.tendsto_tan_pi_div_two
      have hinv : Tendsto (fun t : ℝ => t⁻¹) (𝓝[<] (Real.pi / 2)) (𝓝 ((Real.pi / 2)⁻¹)) :=
        (continuousAt_inv₀ (by positivity)).tendsto.mono_left nhdsWithin_le_nhds
      have hmul := Filter.Tendsto.atTop_mul_pos (by positivity) htan_top hinv
      exact hmul.congr fun t => by simp [q, div_eq_mul_inv]
    have hev_lo : ∀ᶠ t in 𝓝[>] (0 : ℝ), q t < c0 ∧ t < Real.pi / 2 :=
      (hq_lim0.eventually (eventually_lt_nhds hc0_gt1)).and
        (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by positivity : (0 : ℝ) < Real.pi / 2)))
    obtain ⟨ylo, ⟨hqlo, hylo_lt⟩, hylo_pos⟩ := (hev_lo.and self_mem_nhdsWithin).exists
    have hev_hi : ∀ᶠ t in 𝓝[<] (Real.pi / 2), c0 < q t ∧ ylo < t :=
      (hq_limpi.eventually (Filter.eventually_gt_atTop c0)).and
        (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hylo_lt))
    obtain ⟨yhi, ⟨hqhi, hyhi_gt⟩, hyhi_lt⟩ := (hev_hi.and self_mem_nhdsWithin).exists
    have hq_cont : ContinuousOn q (Set.Icc ylo yhi) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hylo_pos ht.1
      have ht_lt : t < Real.pi / 2 := lt_of_le_of_lt ht.2 hyhi_lt
      have hct : Real.cos t ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, ht_lt⟩)
      exact ((Real.continuousAt_tan.mpr hct).div continuousAt_id (ne_of_gt ht_pos)).continuousWithinAt
    obtain ⟨y0, hy0Icc, hqy0⟩ :=
      intermediate_value_Icc (le_of_lt hyhi_gt) hq_cont ⟨le_of_lt hqlo, le_of_lt hqhi⟩
    have hy0_pos : 0 < y0 := lt_of_lt_of_le hylo_pos hy0Icc.1
    have hy0_lt : y0 < Real.pi / 2 := lt_of_le_of_lt hy0Icc.2 hyhi_lt
    -- Express `F'(t)` in terms of `c0 - q t`:
    have hF'_factor : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
        deriv F t = t ^ 2 * Real.cos t * (1 - 8 / Real.pi ^ 2) * (c0 - q t) := by
      intro t ht
      rw [(hF_deriv t).deriv]
      have hct : Real.cos t ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩)
      dsimp [c0, q]
      rw [Real.tan_eq_sin_div_cos]
      field_simp [ne_of_gt ht.1, hct, ne_of_gt hpi2, ne_of_gt (sub_pos.mpr hpi2_gt8)]
    have hF_mono : StrictMonoOn F (Set.Icc 0 y0) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun t _ => (hF_deriv t).continuousAt.continuousWithinAt) ?_
      intro t ht; rw [interior_Icc] at ht
      have ht_Ioo : t ∈ Set.Ioo 0 (Real.pi / 2) := ⟨ht.1, lt_trans ht.2 hy0_lt⟩
      rw [hF'_factor t ht_Ioo]
      have hct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht_Ioo.2⟩
      have hqt : q t < c0 := by rw [← hqy0]; exact hq_strictMono ht_Ioo ⟨hy0_pos, hy0_lt⟩ ht.2
      have h18 : 0 < 1 - 8 / Real.pi ^ 2 := by rw [sub_pos, div_lt_one hpi2]; exact hpi2_gt8
      exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos ht.1) hct) h18) (sub_pos.mpr hqt)
    have hF_anti : StrictAntiOn F (Set.Icc y0 (Real.pi / 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun t _ => (hF_deriv t).continuousAt.continuousWithinAt) ?_
      intro t ht; rw [interior_Icc] at ht
      have ht_Ioo : t ∈ Set.Ioo 0 (Real.pi / 2) := ⟨lt_trans hy0_pos ht.1, ht.2⟩
      rw [hF'_factor t ht_Ioo]
      have hct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht_Ioo.1], ht.2⟩
      have hqt : c0 < q t := by rw [← hqy0]; exact hq_strictMono ⟨hy0_pos, hy0_lt⟩ ht_Ioo ht.1
      have h18 : 0 < 1 - 8 / Real.pi ^ 2 := by rw [sub_pos, div_lt_one hpi2]; exact hpi2_gt8
      exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (sq_pos_of_pos ht_Ioo.1) hct) h18) (sub_neg.mpr hqt)
    have hF0 : F 0 = 0 := by simp [F]
    have hFpi : F (Real.pi / 2) = 0 := by
      dsimp [F]; rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
      field_simp [ne_of_gt Real.pi_pos]; ring
    by_cases hy : y ≤ y0
    · rw [← hF0]; exact hF_mono ⟨le_rfl, le_of_lt hy0_pos⟩ ⟨le_of_lt hy0, hy⟩ hy0
    · push Not at hy
      rw [← hFpi]; exact hF_anti ⟨le_of_lt hy, le_of_lt hypi⟩ ⟨le_of_lt hy0_lt, le_rfl⟩ hypi
  -- Deduce `1/y² < 1/(y tan y) + 4/π²` from `F y > 0`:
  rw [Real.tan_eq_sin_div_cos]
  have hy_ne : y ≠ 0 := ne_of_gt hy0
  have hsin_ne : Real.sin y ≠ 0 := ne_of_gt hsin
  have hcos_ne : Real.cos y ≠ 0 := ne_of_gt hcos
  have hF_unfold : 0 < y * Real.cos y - (1 - 4 * y ^ 2 / Real.pi ^ 2) * Real.sin y := hF_pos
  have hmul : 0 < (1 / (y * (Real.sin y / Real.cos y)) + 4 / Real.pi ^ 2 - 1 / y ^ 2) *
      (y ^ 2 * Real.sin y) := by
    have hid : (1 / (y * (Real.sin y / Real.cos y)) + 4 / Real.pi ^ 2 - 1 / y ^ 2) *
        (y ^ 2 * Real.sin y) = y * Real.cos y - (1 - 4 * y ^ 2 / Real.pi ^ 2) * Real.sin y := by
      field_simp [hy_ne, hsin_ne, hcos_ne, ne_of_gt hpi2]; ring
    linarith
  have hden_pos : 0 < y ^ 2 * Real.sin y := mul_pos (sq_pos_of_pos hy0) hsin
  have hpos_diff : 0 < 1 / (y * (Real.sin y / Real.cos y)) + 4 / Real.pi ^ 2 - 1 / y ^ 2 := by
    by_contra hle; push Not at hle
    have := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hden_pos)
    linarith
  linarith

/-- Unique root `ω₀ ∈ (0, π/h)` of `ω₀ tan(ω₀ h / 2) = rhs` for any `h > 0`, `rhs > 0`
(Eq. (3.5)), plus closed-form Euler-product lower bound Eq. (3.7). -/
theorem theorem1c_slab_root_and_euler {eps_b eps_e eps_p_k kappa_s_k h k : ℝ}
    (heps_b : 0 < eps_b) (heps_e : 0 < eps_e) (heps_p : 0 < eps_p_k)
    (hkap : 0 < kappa_s_k) (hh : 0 < h) (hk : 0 < k) :
    ∃! ω0 : ℝ, 0 < ω0 ∧ ω0 < Real.pi / h ∧
      ω0 * Real.tan (ω0 * h / 2) = eps_p_k * k ^ 2 / (eps_e * kappa_s_k) ∧
      muMinSlabClosed eps_b eps_e eps_p_k kappa_s_k h k <
        1 / (eps_b + eps_p_k * k ^ 2 / ω0 ^ 2) := by
  -- Work in `y = ω0 * h / 2 ∈ (0, π/2)`: `y * tan y = (h/2) * (eps_p_k * k² / (eps_e * kappa_s_k)) =: c > 0`.
  let rhs := eps_p_k * k ^ 2 / (eps_e * kappa_s_k)
  let c := (h / 2) * rhs
  have hrhs_pos : 0 < rhs := by positivity
  have hc_pos : 0 < c := by positivity
  let ψ : ℝ → ℝ := fun y => y * Real.tan y
  have hψ_strictMono : StrictMonoOn ψ (Set.Ioo 0 (Real.pi / 2)) := by
    intro y1 hy1 y2 hy2 hlt
    have htan_lt : Real.tan y1 < Real.tan y2 :=
      Real.strictMonoOn_tan ⟨by linarith [hy1.1, Real.pi_pos], hy1.2⟩
        ⟨by linarith [hy2.1, Real.pi_pos], hy2.2⟩ hlt
    have htan1_pos : 0 < Real.tan y1 := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hy1.1 (by linarith [hy1.2, Real.pi_pos]))
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hy1.1, Real.pi_pos], hy1.2⟩)
    dsimp [ψ]
    nlinarith [hy1.1, hy2.1]
  -- Existence by IVT on `[0, y_hi]` where `y_hi ∈ (0, π/2)` satisfies `y_hi * tan y_hi > c`:
  have hlim : Tendsto ψ (𝓝[<] (Real.pi / 2)) atTop := by
    have htan_top : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := Real.tendsto_tan_pi_div_two
    have hid : Tendsto (fun y : ℝ => y) (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact Filter.Tendsto.pos_mul_atTop (by positivity) hid htan_top
  have hev : ∀ᶠ y in 𝓝[<] (Real.pi / 2), c < ψ y ∧ 0 < y :=
    (hlim.eventually (Filter.eventually_gt_atTop c)).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (by positivity)))
  obtain ⟨yhi, ⟨hcyhi, hyhi_pos⟩, hyhi_lt⟩ := (hev.and self_mem_nhdsWithin).exists
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 yhi) := by
    intro y hy
    have hcos : Real.cos y ≠ 0 := ne_of_gt
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], lt_of_le_of_lt hy.2 hyhi_lt⟩)
    exact (continuousAt_id.mul (Real.continuousAt_tan.mpr hcos)).continuousWithinAt
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  obtain ⟨y0, hy0Icc, hψy0⟩ :=
    intermediate_value_Icc (le_of_lt hyhi_pos) hψ_cont ⟨by rw [hψ0]; exact le_of_lt hc_pos, le_of_lt hcyhi⟩
  have hy0_pos : 0 < y0 := lt_of_le_of_ne hy0Icc.1 fun heq => by rw [← heq, hψ0] at hψy0; linarith
  have hy0_lt : y0 < Real.pi / 2 := lt_of_le_of_lt hy0Icc.2 hyhi_lt
  let ω0 := 2 * y0 / h
  have hω0_pos : 0 < ω0 := by positivity
  have hω0_lt : ω0 < Real.pi / h := by dsimp [ω0]; rw [div_lt_div_iff_of_pos_right hh]; linarith
  have hω0_eq : ω0 * Real.tan (ω0 * h / 2) = rhs := by
    have hy : ω0 * h / 2 = y0 := by dsimp [ω0]; field_simp [ne_of_gt hh]
    rw [hy]
    have : (h / 2) * (ω0 * Real.tan y0) = (h / 2) * rhs := by
      have : (h / 2) * ω0 = y0 := by dsimp [ω0]; field_simp [ne_of_gt hh]
      rw [← mul_assoc, this]; exact hψy0
    exact mul_left_cancel₀ (by positivity) this
  have heuler_strict : muMinSlabClosed eps_b eps_e eps_p_k kappa_s_k h k <
      1 / (eps_b + eps_p_k * k ^ 2 / ω0 ^ 2) := by
    have hineq := euler_tan_ineq hy0_pos hy0_lt
    -- `1/y0² < 1/(y0 tan y0) + 4/π² = 1/c + 4/π²`:
    rw [show y0 * Real.tan y0 = c from hψy0] at hineq
    -- Multiply by `eps_p_k * k² * h² / 4 > 0`:
    have hscale : eps_p_k * k ^ 2 / ω0 ^ 2 < (1 / 2) * h * eps_e * kappa_s_k + eps_p_k * h ^ 2 * k ^ 2 / Real.pi ^ 2 := by
      have h1 : eps_p_k * k ^ 2 / ω0 ^ 2 = (eps_p_k * k ^ 2 * h ^ 2 / 4) * (1 / y0 ^ 2) := by
        dsimp [ω0]; field_simp [ne_of_gt hh, ne_of_gt hy0_pos]; ring
      have h2 : (eps_p_k * k ^ 2 * h ^ 2 / 4) * (1 / c + 4 / Real.pi ^ 2) =
          (1 / 2) * h * eps_e * kappa_s_k + eps_p_k * h ^ 2 * k ^ 2 / Real.pi ^ 2 := by
        dsimp [c, rhs]; field_simp [ne_of_gt hh, ne_of_gt heps_p, ne_of_gt hk, ne_of_gt heps_e, ne_of_gt hkap, ne_of_gt Real.pi_pos]; ring
      rw [h1, ← h2]
      exact mul_lt_mul_of_pos_left hineq (by positivity)
    unfold muMinSlabClosed
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  refine ⟨ω0, ⟨hω0_pos, hω0_lt, hω0_eq, heuler_strict⟩, ?_⟩
  rintro ω ⟨hω_pos, hω_lt, hω_eq, _⟩
  let y := ω * h / 2
  have hy_pos : 0 < y := by positivity
  have hy_lt : y < Real.pi / 2 := by dsimp [y]; rw [div_lt_div_iff_of_pos_right (by norm_num)]; exact (lt_div_iff₀ hh).mp hω_lt
  have hψy : ψ y = ψ y0 := by
    rw [hψy0]; dsimp [ψ, y, c, rhs]; rw [← hω_eq]; ring
  have hy_eq : y = y0 := hψ_strictMono.injOn ⟨hy_pos, hy_lt⟩ ⟨hy0_pos, hy0_lt⟩ hψy
  dsimp [ω0, y] at hy_eq ⊢
  field_simp [ne_of_gt hh] at hy_eq ⊢
  linarith

/-- Elementary hyperbolic bounds for Theorem 1(c) and Theorem 2(a):
for all `u > 0`, `u - u³/3 < tanh u < u`, implying `Θ_slab(s) ∈ (0, 1]` and `Θ(s) ∈ [3/4, 1]`! -/
lemma tanh_bounds_pos {u : ℝ} (hu : 0 < u) :
    u - u ^ 3 / 3 < Real.tanh u ∧ Real.tanh u < u := by
  have hcoshp : ∀ t : ℝ, 0 < Real.cosh t := Real.cosh_pos
  have hdtanh : ∀ t : ℝ, HasDerivAt Real.tanh (1 - (Real.tanh t) ^ 2) t := by
    intro t
    have hch : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
    have hdiv := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hch
    have hfun : Real.sinh / Real.cosh = Real.tanh := by
      ext x; exact (Real.tanh_eq_sinh_div_cosh x).symm
    rw [hfun] at hdiv
    convert hdiv using 1
    rw [Real.tanh_eq_sinh_div_cosh]
    have hpy := Real.cosh_sq_sub_sinh_sq t
    field_simp [hch]
  -- Upper bound `tanh u < u`: `(t - tanh t)' = tanh² t > 0` for `t > 0`!
  have hlt : ∀ t : ℝ, 0 < t → Real.tanh t < t := by
    intro t ht
    let f1 : ℝ → ℝ := fun x => x - Real.tanh x
    have hf1_d : ∀ x : ℝ, HasDerivAt f1 ((Real.tanh x) ^ 2) x := fun x => by
      have h0 := (hasDerivAt_id x).sub (hdtanh x)
      convert h0 using 1
      · ext z; rfl
      · ring
    have hf1 : StrictMonoOn f1 (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun x _ => (hf1_d x).continuousAt.continuousWithinAt) ?_
      intro x hx; rw [interior_Ici] at hx
      rw [(hf1_d x).deriv]
      exact sq_pos_of_pos (by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x))
    have := hf1 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (le_of_lt ht) ht
    simp [f1] at this; linarith
  -- Lower bound `u - u³/3 < tanh u`: `(tanh t - t + t³/3)' = t² - tanh² t > 0`!
  have hgt : u - u ^ 3 / 3 < Real.tanh u := by
    let f2 : ℝ → ℝ := fun x => Real.tanh x - x + x ^ 3 / 3
    have hf2_d : ∀ x : ℝ, HasDerivAt f2 (x ^ 2 - (Real.tanh x) ^ 2) x := fun x => by
      have h0 := ((hdtanh x).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 3 x).div_const 3)
      convert h0 using 1
      · ext z; simp [f2, div_eq_mul_inv]
      · norm_num; ring
    have hf2 : StrictMonoOn f2 (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun x _ => (hf2_d x).continuousAt.continuousWithinAt) ?_
      intro x hx; rw [interior_Ici] at hx
      rw [(hf2_d x).deriv]
      have htp : 0 < Real.tanh x := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)
      have hx_lt := hlt x hx
      nlinarith
    have := hf2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (le_of_lt hu) hu
    simp [f2] at this; linarith
  exact ⟨hgt, hlt u hu⟩

/-- Theorem 1(c), exact bounds `0 < Θ_slab(s) < 1` for all `s > 0`. -/
theorem thetaSlab_mem_Ioo {s : ℝ} (hs : 0 < s) :
    0 < thetaSlab s ∧ thetaSlab s < 1 := by
  have hu : 0 < s / 2 := by linarith
  obtain ⟨hgt, hlt⟩ := tanh_bounds_pos hu
  unfold thetaSlab
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  constructor
  · have h1 : 1 - (2 / s) * Real.tanh (s / 2) < s ^ 2 / 12 := by
      have hmul : (2 / s) * (s / 2 - (s / 2) ^ 3 / 3) < (2 / s) * Real.tanh (s / 2) :=
        mul_lt_mul_of_pos_left hgt (by positivity)
      have hcalc : (2 / s) * (s / 2 - (s / 2) ^ 3 / 3) = 1 - s ^ 2 / 12 := by
        field_simp [hs_ne]; ring
      linarith
    have h2 : (12 / s ^ 2) * (1 - (2 / s) * Real.tanh (s / 2)) < 1 := by
      have := mul_lt_mul_of_pos_left h1 (show 0 < 12 / s ^ 2 by positivity)
      have hcalc : (12 / s ^ 2) * (s ^ 2 / 12) = 1 := by field_simp [ne_of_gt hs2]
      linarith
    linarith
  · have h1 : 0 < 1 - (2 / s) * Real.tanh (s / 2) := by
      have hmul : (2 / s) * Real.tanh (s / 2) < (2 / s) * (s / 2) :=
        mul_lt_mul_of_pos_left hlt (by positivity)
      have hcalc : (2 / s) * (s / 2) = 1 := by field_simp [hs_ne]
      linarith
    have h2 : 0 < (12 / s ^ 2) * (1 - (2 / s) * Real.tanh (s / 2)) :=
      mul_pos (by positivity) h1
    linarith

/-- Theorem 1(c), exact `O(k²)` dispersion-curvature undercut:
if `Λ_slab(k; h)` has `Λ_slab(0; h_c^{1D}) = |α_z|` and derivative `g_∥ - g_*(λ_s, h_c^{1D}) < 0`
at `k² = 0⁺`, then for sufficiently small `k > 0`, `Λ_slab(k; h_c^{1D}) < |α_z|`,
and by continuity/monotonicity `h_c^{3D} < h_c^{1D}` strictly! -/
theorem theorem1c_undercut_strict {Lambda_k : ℝ → ℝ} {alpha_z_abs g_par g_star : ℝ}
    (h0 : Lambda_k 0 = alpha_z_abs)
    (hderiv : HasDerivAt Lambda_k (g_par - g_star) 0)
    (hlt : g_par < g_star) :
    ∃ k : ℝ, 0 < k ∧ Lambda_k (k ^ 2) < alpha_z_abs := by
  have hneg : g_par - g_star < 0 := sub_neg.mpr hlt
  have htend := hderiv.tendsto_slope_zero_right
  have hev := htend.eventually (eventually_lt_nhds (show g_par - g_star < 0 from hneg))
  obtain ⟨u, hslope, hu_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨Real.sqrt u, Real.sqrt_pos.mpr hu_pos, ?_⟩
  rw [Real.sq_sqrt (le_of_lt hu_pos)]
  simp only [zero_add, h0, smul_eq_mul] at hslope
  have hmul : u * (u⁻¹ * (Lambda_k u - alpha_z_abs)) < u * 0 :=
    mul_lt_mul_of_pos_left hslope hu_pos
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hu_pos), one_mul, mul_zero] at hmul
  linarith

/-- Elementary limit `(tan u - u) / u³ → 1/3` as `u → 0⁺`, used to derive the exact `O(k²)`
slab and bilayer dispersion curvatures directly from the transcendental root equations. -/
lemma tendsto_tan_sub_self_div_cube :
    Tendsto (fun u : ℝ => (Real.tan u - u) / u ^ 3) (𝓝[>] 0) (𝓝 (1 / 3 : ℝ)) := by
  have hcos_pos : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < Real.cos u := fun u hu =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_gt_three], by linarith [hu.2, Real.pi_gt_three]⟩
  have hle_tan : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), t ≤ Real.tan t := by
    intro t ht
    let g : ℝ → ℝ := fun x => Real.sin x - x * Real.cos x
    have hgd : ∀ x : ℝ, HasDerivAt g (x * Real.sin x) x := fun x => by
      have h0 := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))
      convert h0 using 1
      · ext z; rfl
      · simp only [id_eq]; ring
    have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun x _ => (hgd x).continuousAt.continuousWithinAt)
        (fun x _ => (hgd x).differentiableAt.differentiableWithinAt) ?_
      intro x hx; rw [interior_Icc] at hx; rw [(hgd x).deriv]
      exact mul_nonneg (le_of_lt hx.1)
        (le_of_lt (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, ht.2, Real.pi_gt_three])))
    have h0 := hg_mono (Set.left_mem_Icc.mpr (le_of_lt ht.1)) (Set.right_mem_Icc.mpr (le_of_lt ht.1)) (le_of_lt ht.1)
    simp [g] at h0
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ (hcos_pos t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)]
    linarith
  have htan_ge : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), u + u ^ 3 / 3 ≤ Real.tan u := by
    intro u hu
    let f : ℝ → ℝ := fun t => Real.tan t - t - t ^ 3 / 3
    have hfd : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt f ((Real.tan t) ^ 2 - t ^ 2) t := by
      intro t ht
      have hct : Real.cos t ≠ 0 := ne_of_gt (hcos_pos t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
      have h := ((Real.hasDerivAt_tan hct).sub (hasDerivAt_id t)).sub ((hasDerivAt_pow 3 t).div_const 3)
      convert h using 1
      · ext z; rfl
      · rw [Real.tan_eq_sin_div_cos]
        have hpy := Real.sin_sq_add_cos_sq t
        norm_num; field_simp [hct]; linarith
    have hf_cont : ContinuousOn f (Set.Icc 0 u) := by
      refine ContinuousOn.sub (ContinuousOn.sub ?_ continuousOn_id) (by fun_prop)
      refine Real.continuousOn_tan.mono fun t ht => ?_
      exact ne_of_gt (hcos_pos t ⟨ht.1, le_trans ht.2 (le_of_lt hu.2)⟩)
    have hf_mono : MonotoneOn f (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hf_cont ?_ ?_
      · intro t ht; rw [interior_Icc] at ht
        exact (hfd t ⟨ht.1, lt_trans ht.2 hu.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(hfd t ⟨ht.1, lt_trans ht.2 hu.2⟩).deriv]
        have hle := hle_tan t ⟨ht.1, lt_trans ht.2 hu.2⟩
        nlinarith [ht.1]
    have h0le := hf_mono (Set.left_mem_Icc.mpr (le_of_lt hu.1)) (Set.right_mem_Icc.mpr (le_of_lt hu.1)) (le_of_lt hu.1)
    simp [f] at h0le; linarith
  have htan_le : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), Real.tan u ≤ u + u ^ 3 / 3 + u ^ 5 := by
    intro u hu
    let f : ℝ → ℝ := fun t => t + t ^ 3 / 3 + t ^ 5 - Real.tan t
    have hfd : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt f (t ^ 2 + 5 * t ^ 4 - (Real.tan t) ^ 2) t := by
      intro t ht
      have hct : Real.cos t ≠ 0 := ne_of_gt (hcos_pos t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
      have h := (((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 3)).add (hasDerivAt_pow 5 t)).sub
        (Real.hasDerivAt_tan hct)
      convert h using 1
      · ext z; rfl
      · rw [Real.tan_eq_sin_div_cos]
        have hpy := Real.sin_sq_add_cos_sq t
        norm_num; field_simp [hct]; linarith
    have hf_cont : ContinuousOn f (Set.Icc 0 u) := by
      refine ContinuousOn.sub (by fun_prop) ?_
      refine Real.continuousOn_tan.mono fun t ht => ?_
      exact ne_of_gt (hcos_pos t ⟨ht.1, le_trans ht.2 (le_of_lt hu.2)⟩)
    have hf_mono : MonotoneOn f (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hf_cont ?_ ?_
      · intro t ht; rw [interior_Icc] at ht
        exact (hfd t ⟨ht.1, lt_trans ht.2 hu.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(hfd t ⟨ht.1, lt_trans ht.2 hu.2⟩).deriv]
        have ht0 : 0 < t := ht.1
        have ht12 : t < 1 / 2 := lt_trans ht.2 hu.2
        have hsin_le : Real.sin t ≤ t := le_of_lt (Real.sin_lt ht0)
        have hcos_ge : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
        have hden_pos : 0 < 1 - t ^ 2 / 2 := by nlinarith
        have htan_ub : Real.tan t ≤ t / (1 - t ^ 2 / 2) := by
          rw [Real.tan_eq_sin_div_cos]
          exact div_le_div₀ (le_of_lt ht0) hsin_le hden_pos hcos_ge
        have htan_nn : 0 ≤ Real.tan t := by
          rw [Real.tan_eq_sin_div_cos]
          exact div_nonneg (le_of_lt (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_gt_three])))
            (le_of_lt (hcos_pos t ⟨le_of_lt ht0, le_of_lt ht12⟩))
        have hsq : (Real.tan t) ^ 2 ≤ (t / (1 - t ^ 2 / 2)) ^ 2 := by nlinarith
        have halg : (t / (1 - t ^ 2 / 2)) ^ 2 ≤ t ^ 2 + 5 * t ^ 4 := by
          rw [div_pow, div_le_iff₀ (sq_pos_of_pos hden_pos)]
          have hdiff : (t ^ 2 + 5 * t ^ 4) * (1 - t ^ 2 / 2) ^ 2 - t ^ 2 =
              t ^ 4 * (4 - 19 / 4 * t ^ 2 + 5 / 4 * t ^ 4) := by ring
          have ht2_lt : t ^ 2 < 1 / 4 := by nlinarith
          nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
        linarith
    have h0le := hf_mono (Set.left_mem_Icc.mpr (le_of_lt hu.1)) (Set.right_mem_Icc.mpr (le_of_lt hu.1)) (le_of_lt hu.1)
    simp [f] at h0le; linarith
  have hsq0 : Tendsto (fun u : ℝ => u ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h := ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := (1 / 3 : ℝ))).add hsq0) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
    have h := htan_ge u hu
    rw [le_div_iff₀ (pow_pos hu.1 3)]; linarith
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
    have h := htan_le u hu
    rw [div_le_iff₀ (pow_pos hu.1 3)]; linarith

/-- Theorem 1(c), exact `O(k²)` dispersion curvature derived directly from the transcendental
slab root equation `ω tan(ω h / 2) = ε_p k² / (ε_e κ_s(k))` (for `g_in = 0`):
as `k → 0⁺`, `(Λ_LB(k) - Λ_LB(0)) / k² → g_∥ - g_*(λ_s, h)`, with ZERO assumed slope! -/
theorem theorem1c_slab_slope_gin0 {eps0 eps_b eps_e alpha_perp lam_s h g_par : ℝ}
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
      (𝓝 (g_par - gStarSlab eps0 eps_b eps_e alpha_perp 0 lam_s h)) := by
  intro eps_p Λ Λ0
  have heps_p : 0 < eps_p := by dsimp [eps_p]; positivity
  let y : ℝ → ℝ := fun k => ω k * h / 2
  let R : ℝ → ℝ := fun k => (h / 2) * eps_p * k ^ 2 / (eps_e * kappaS lam_s k)
  have hy_pos : ∀ k : ℝ, 0 < k → 0 < y k := fun k hk => by dsimp [y]; have := hω_pos k hk; positivity
  have hy_lt : ∀ k : ℝ, 0 < k → y k < Real.pi / 2 := fun k hk => by
    dsimp [y]; have := (lt_div_iff₀ hh).mp (hω_lt k hk); linarith
  have hy_eq : ∀ k : ℝ, 0 < k → y k * Real.tan (y k) = R k := fun k hk => by
    dsimp [y, R]
    have h1 := hω_root k hk
    calc
      ω k * h / 2 * Real.tan (ω k * h / 2) = (h / 2) * (ω k * Real.tan (ω k * h / 2)) := by ring
      _ = (h / 2) * (eps_p * k ^ 2 / (eps_e * kappaS lam_s k)) := by rw [h1]
      _ = (h / 2) * eps_p * k ^ 2 / (eps_e * kappaS lam_s k) := by ring
  have hsq0 : Tendsto (fun u : ℝ => u ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hkap_tend : Tendsto (kappaS lam_s) (𝓝[>] 0) (𝓝 (1 / lam_s)) := by
    have hcont : ContinuousAt (kappaS lam_s) 0 := by unfold kappaS; fun_prop
    have hval : kappaS lam_s 0 = 1 / lam_s := by
      unfold kappaS; rw [zero_pow (by norm_num), zero_add, Real.sqrt_div (by norm_num),
        Real.sqrt_one, Real.sqrt_sq (le_of_lt hlam)]
    simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hR_div_k2 : Tendsto (fun k => R k / k ^ 2) (𝓝[>] 0) (𝓝 (h * eps_p * lam_s / (2 * eps_e))) := by
    have hrew : ∀ᶠ k in 𝓝[>] (0 : ℝ), R k / k ^ 2 = (h / 2) * eps_p / (eps_e * kappaS lam_s k) := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      dsimp [R]; field_simp [ne_of_gt hk]
    refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    have hlim : Tendsto (fun k => (h / 2) * eps_p / (eps_e * kappaS lam_s k)) (𝓝[>] 0)
        (𝓝 ((h / 2) * eps_p / (eps_e * (1 / lam_s)))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.mul hkap_tend) (by positivity)
    have hval : (h / 2) * eps_p / (eps_e * (1 / lam_s)) = h * eps_p * lam_s / (2 * eps_e) := by
      field_simp [ne_of_gt heps_e, ne_of_gt hlam]
    rwa [hval] at hlim
  have hR_tend0 : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    have hrew : ∀ᶠ k in 𝓝[>] (0 : ℝ), R k = (R k / k ^ 2) * k ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      field_simp [ne_of_gt hk]
    refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    simpa using hR_div_k2.mul hsq0
  have hy_tend0 : Tendsto y (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun k hk => hy_pos k hk⟩
    have hy_le_sqrt : ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 ≤ y k ∧ y k ≤ Real.sqrt (R k) := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      refine ⟨le_of_lt (hy_pos k hk), ?_⟩
      have hytan : y k ≤ Real.tan (y k) := by
        have hsin_gt : y k * Real.cos (y k) < Real.sin (y k) := by
          let g : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
          have hgd : ∀ t : ℝ, HasDerivAt g (t * Real.sin t) t := fun t => by
            have h0 := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
            convert h0 using 1
            · ext z; rfl
            · simp only [id_eq]; ring
          have hg_mono : StrictMonoOn g (Set.Icc 0 (y k)) := by
            refine strictMonoOn_of_deriv_pos (convex_Icc 0 (y k))
              (fun t _ => (hgd t).continuousAt.continuousWithinAt) ?_
            intro t ht; rw [interior_Icc] at ht
            rw [(hgd t).deriv]
            exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, hy_lt k hk, Real.pi_pos]))
          have hlt := hg_mono (Set.left_mem_Icc.mpr (le_of_lt (hy_pos k hk)))
            (Set.right_mem_Icc.mpr (le_of_lt (hy_pos k hk))) (hy_pos k hk)
          simp [g] at hlt; linarith
        rw [Real.tan_eq_sin_div_cos, le_div_iff₀ (Real.cos_pos_of_mem_Ioo ⟨by linarith [hy_pos k hk, Real.pi_pos], hy_lt k hk⟩)]
        exact le_of_lt hsin_gt
      have hysq : (y k) ^ 2 ≤ R k := by
        rw [← hy_eq k hk, sq]; exact mul_le_mul_of_nonneg_left hytan (le_of_lt (hy_pos k hk))
      exact (Real.le_sqrt (le_of_lt (hy_pos k hk)) (le_trans (sq_nonneg _) hysq)).mpr hysq
    have hsqrt_tend0 : Tendsto (fun k => Real.sqrt (R k)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hR_tend0
      simpa [Function.comp_def] using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_tend0
      (hy_le_sqrt.mono fun _ h => h.1) (hy_le_sqrt.mono fun _ h => h.2)
  have htan_div_y : Tendsto (fun k => Real.tan (y k) / y k) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun u : ℝ => Real.tan u / u) (𝓝[>] 0) (𝓝 1) := by
      have hrew : ∀ᶠ u in 𝓝[>] (0 : ℝ), Real.tan u / u = 1 + ((Real.tan u - u) / u ^ 3) * u ^ 2 := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        field_simp [ne_of_gt hu]; ring
      refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
      simpa using tendsto_const_nhds.add (tendsto_tan_sub_self_div_cube.mul hsq0)
    exact h1.comp hy_tend0
  have hy2_div_k2 : Tendsto (fun k => (y k) ^ 2 / k ^ 2) (𝓝[>] 0) (𝓝 (h * eps_p * lam_s / (2 * eps_e))) := by
    have hrew : ∀ᶠ k in 𝓝[>] (0 : ℝ), (y k) ^ 2 / k ^ 2 = (R k / k ^ 2) / (Real.tan (y k) / y k) := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      have hyp : y k ≠ 0 := ne_of_gt (hy_pos k hk)
      have htp : Real.tan (y k) ≠ 0 := ne_of_gt (Real.tan_pos_of_pos_of_lt_pi_div_two (hy_pos k hk) (hy_lt k hk))
      rw [← hy_eq k hk]; field_simp [hyp, htp, ne_of_gt hk]
    refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    have hlim : Tendsto (fun k => (R k / k ^ 2) / (Real.tan (y k) / y k)) (𝓝[>] 0)
        (𝓝 ((h * eps_p * lam_s / (2 * eps_e)) / 1)) := hR_div_k2.div htan_div_y one_ne_zero
    simpa using hlim
  have htan_slope : Tendsto (fun k => (Real.tan (y k) / y k - 1) / k ^ 2) (𝓝[>] 0)
      (𝓝 (h * eps_p * lam_s / (6 * eps_e))) := by
    have hrew : ∀ᶠ k in 𝓝[>] (0 : ℝ),
        (Real.tan (y k) / y k - 1) / k ^ 2 =
          ((Real.tan (y k) - y k) / (y k) ^ 3) * ((y k) ^ 2 / k ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      have hyp : y k ≠ 0 := ne_of_gt (hy_pos k hk)
      have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hk)
      field_simp [hyp, hk2]
    refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    have hlim := (tendsto_tan_sub_self_div_cube.comp hy_tend0).mul hy2_div_k2
    have hval : (1 / 3 : ℝ) * (h * eps_p * lam_s / (2 * eps_e)) = h * eps_p * lam_s / (6 * eps_e) := by ring
    rwa [hval] at hlim
  have hkap_slope : Tendsto (fun k => (kappaS lam_s k - 1 / lam_s) / k ^ 2) (𝓝[>] 0) (𝓝 (lam_s / 2)) := by
    have hrew : ∀ᶠ k in 𝓝[>] (0 : ℝ),
        (kappaS lam_s k - 1 / lam_s) / k ^ 2 = 1 / (kappaS lam_s k + 1 / lam_s) := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      have hkp : 0 < kappaS lam_s k := by unfold kappaS; positivity
      have hsq : (kappaS lam_s k) ^ 2 = k ^ 2 + 1 / lam_s ^ 2 := by
        unfold kappaS; exact Real.sq_sqrt (by positivity)
      have hden : kappaS lam_s k + 1 / lam_s ≠ 0 := by positivity
      have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hk)
      rw [div_eq_div_iff hk2 hden]
      have hcalc : (kappaS lam_s k - 1 / lam_s) * (kappaS lam_s k + 1 / lam_s) =
          (kappaS lam_s k) ^ 2 - 1 / lam_s ^ 2 := by ring
      rw [hcalc, hsq]; ring
    refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    have hlim : Tendsto (fun k => 1 / (kappaS lam_s k + 1 / lam_s)) (𝓝[>] 0)
        (𝓝 (1 / (1 / lam_s + 1 / lam_s))) :=
      tendsto_const_nhds.div (hkap_tend.add tendsto_const_nhds) (by positivity)
    have hval : 1 / (1 / lam_s + 1 / lam_s) = lam_s / 2 := by field_simp [ne_of_gt hlam]; ring
    rwa [hval] at hlim
  let D : ℝ → ℝ := fun k => eps_p * k ^ 2 / (ω k) ^ 2
  let D0 : ℝ := h * eps_e / (2 * lam_s)
  have hD_eq : ∀ k : ℝ, 0 < k → D k = (h * eps_e / 2) * kappaS lam_s k * (Real.tan (y k) / y k) := by
    intro k hk
    have hωp : ω k ≠ 0 := ne_of_gt (hω_pos k hk)
    have hkp : kappaS lam_s k ≠ 0 := by unfold kappaS; positivity
    have hr := hω_root k hk
    dsimp [D, y]
    have h1 : eps_p * k ^ 2 = eps_e * kappaS lam_s k * (ω k * Real.tan (ω k * h / 2)) := by
      have := (eq_div_iff (mul_ne_zero (ne_of_gt heps_e) hkp)).mp hr
      linarith
    rw [h1]; field_simp [hωp, ne_of_gt hh]
  have hD_tend : Tendsto D (𝓝[>] 0) (𝓝 D0) := by
    refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun k hk => (hD_eq k hk).symm) ?_
    have hlim := (tendsto_const_nhds (x := h * eps_e / 2) |>.mul hkap_tend).mul htan_div_y
    have hval : h * eps_e / 2 * (1 / lam_s) * 1 = D0 := by dsimp [D0]; ring
    rwa [hval] at hlim
  have hD_slope : Tendsto (fun k => (D k - D0) / k ^ 2) (𝓝[>] 0)
      (𝓝 (h * (3 * eps_e * lam_s + eps_p * h) / 12)) := by
    have hrew : ∀ᶠ k in 𝓝[>] (0 : ℝ),
        (D k - D0) / k ^ 2 =
          (h * eps_e / 2) * (((kappaS lam_s k - 1 / lam_s) / k ^ 2) * (Real.tan (y k) / y k) +
            (1 / lam_s) * ((Real.tan (y k) / y k - 1) / k ^ 2)) := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      rw [hD_eq k hk]; dsimp [D0]
      field_simp [ne_of_gt hk, ne_of_gt hlam]; ring
    refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    have hlim : Tendsto (fun k => (h * eps_e / 2) *
        (((kappaS lam_s k - 1 / lam_s) / k ^ 2) * (Real.tan (y k) / y k) +
          (1 / lam_s) * ((Real.tan (y k) / y k - 1) / k ^ 2))) (𝓝[>] 0)
        (𝓝 ((h * eps_e / 2) * ((lam_s / 2) * 1 + (1 / lam_s) * (h * eps_p * lam_s / (6 * eps_e))))) :=
      tendsto_const_nhds.mul ((hkap_slope.mul htan_div_y).add (tendsto_const_nhds.mul htan_slope))
    have hval : (h * eps_e / 2) * ((lam_s / 2) * 1 + (1 / lam_s) * (h * eps_p * lam_s / (6 * eps_e))) =
        h * (3 * eps_e * lam_s + eps_p * h) / 12 := by
      field_simp [ne_of_gt heps_e, ne_of_gt hlam]; ring
    rwa [hval] at hlim
  have hrew_final : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      (Λ k - Λ0) / k ^ 2 =
        g_par - ((D k - D0) / k ^ 2) / (eps0 * (eps_b + D0) * (eps_b + D k)) := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hA0 : eps_b + D0 ≠ 0 := by dsimp [D0]; positivity
    have hAk : eps_b + D k ≠ 0 := by
      have : 0 ≤ D k := by dsimp [D]; positivity
      linarith
    dsimp [Λ, Λ0, D, D0] at hA0 hAk ⊢
    field_simp [ne_of_gt hk, ne_of_gt heps0, hA0, hAk]; ring
  refine Tendsto.congr' (hrew_final.mono fun _ h => h.symm) ?_
  have hden0 : eps0 * (eps_b + D0) * (eps_b + D0) ≠ 0 := by dsimp [D0]; positivity
  have hlim : Tendsto (fun k => g_par - ((D k - D0) / k ^ 2) / (eps0 * (eps_b + D0) * (eps_b + D k)))
      (𝓝[>] 0) (𝓝 (g_par - (h * (3 * eps_e * lam_s + eps_p * h) / 12) /
        (eps0 * (eps_b + D0) * (eps_b + D0)))) :=
    tendsto_const_nhds.sub (hD_slope.div
      ((tendsto_const_nhds.mul tendsto_const_nhds).mul (tendsto_const_nhds.add hD_tend)) hden0)
  have hval : g_par - (h * (3 * eps_e * lam_s + eps_p * h) / 12) /
      (eps0 * (eps_b + D0) * (eps_b + D0)) =
      g_par - gStarSlab eps0 eps_b eps_e alpha_perp 0 lam_s h := by
    unfold gStarSlab
    simp only [↓reduceIte]
    dsimp [D0, eps_p]
    have h1 : 2 * eps_b * lam_s + eps_e * h ≠ 0 := by positivity
    have h2 : eps_b + h * eps_e / (2 * lam_s) ≠ 0 := by positivity
    field_simp [ne_of_gt heps0, ne_of_gt hlam, ne_of_gt ha_perp, h1, h2]
    ring
  rwa [hval] at hlim

/-- Theorem 1(c), undercut directly from the exact transcendental root (`g_in = 0`):
whenever `g_∥ < g_*(λ_s, h)`, there exists `k > 0` with `Λ_LB(k) < Λ_LB(0)` (so at `h = h_c^{1D}`,
`Λ_LB(k) < |α_z|`, proving `h_c^{3D} < h_c^{1D}` without assuming the dispersion slope). -/
theorem theorem1c_undercut_from_root {eps0 eps_b eps_e alpha_perp lam_s h g_par : ℝ}
    (heps0 : 0 < eps0) (heps_b : 0 < eps_b) (heps_e : 0 < eps_e)
    (ha_perp : 0 < alpha_perp) (hlam : 0 < lam_s) (hh : 0 < h)
    (ω : ℝ → ℝ)
    (hω_pos : ∀ k : ℝ, 0 < k → 0 < ω k)
    (hω_lt : ∀ k : ℝ, 0 < k → ω k < Real.pi / h)
    (hω_root : ∀ k : ℝ, 0 < k →
      ω k * Real.tan (ω k * h / 2) =
        (eps_b + 1 / (eps0 * alpha_perp)) * k ^ 2 / (eps_e * kappaS lam_s k))
    (hlt : g_par < gStarSlab eps0 eps_b eps_e alpha_perp 0 lam_s h) :
    let eps_p := eps_b + 1 / (eps0 * alpha_perp)
    ∃ k : ℝ, 0 < k ∧
      g_par * k ^ 2 + (1 / (eps_b + eps_p * k ^ 2 / (ω k) ^ 2)) / eps0 <
        (1 / (eps_b + h * eps_e / (2 * lam_s))) / eps0 := by
  intro eps_p
  have htend := theorem1c_slab_slope_gin0 (g_par := g_par) heps0 heps_b heps_e ha_perp hlam hh ω hω_pos hω_lt hω_root
  have hneg : g_par - gStarSlab eps0 eps_b eps_e alpha_perp 0 lam_s h < 0 := sub_neg.mpr hlt
  have hev := htend.eventually (eventually_lt_nhds hneg)
  obtain ⟨k, hslope, hk_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨k, hk_pos, ?_⟩
  have hmul := (div_lt_iff₀ (sq_pos_of_pos hk_pos)).mp hslope
  linarith

/-- Theorem 1(c), exact finite-`g_in` 1D Neumann BVP solution and relaxation integral (App. A.1 Step 10):
for `g_in > 0, α_⊥ > 0, h > 0` with `s = h √(α_⊥ / g_in)`, the exact odd profile
`p(ζ) = ζ - (h/s) sinh(s ζ / h) / cosh(s/2)` solves `-g_in p'' + α_⊥ p = α_⊥ ζ`,
satisfies natural Neumann BCs `p'(-h/2) = p'(h/2) = 0`, and evaluates to
`∫_{-h/2}^{h/2} ζ p(ζ) dζ = (h³/12) Θ_slab(s)`. -/
theorem theorem1c_finite_gin_neumann_bvp {g_in alpha_perp h : ℝ}
    (hg : 0 < g_in) (ha : 0 < alpha_perp) (hh : 0 < h) :
    let s := h * Real.sqrt (alpha_perp / g_in)
    let p : ℝ → ℝ := fun ζ => ζ - (h / s) * Real.sinh (s * ζ / h) / Real.cosh (s / 2)
    let p' : ℝ → ℝ := fun ζ => 1 - Real.cosh (s * ζ / h) / Real.cosh (s / 2)
    let p'' : ℝ → ℝ := fun ζ => -(s / h) * Real.sinh (s * ζ / h) / Real.cosh (s / 2)
    (∀ ζ : ℝ, HasDerivAt p (p' ζ) ζ) ∧
    (∀ ζ : ℝ, HasDerivAt p' (p'' ζ) ζ) ∧
    (∀ ζ : ℝ, -g_in * p'' ζ + alpha_perp * p ζ = alpha_perp * ζ) ∧
    p' (-h / 2) = 0 ∧ p' (h / 2) = 0 ∧
    (∫ ζ in (-h / 2)..(h / 2), ζ * p ζ) = (h ^ 3 / 12) * thetaSlab s := by
  intro s p p' p''
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hch_ne : Real.cosh (s / 2) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have hs2 : s ^ 2 / h ^ 2 = alpha_perp / g_in := by
    dsimp [s]
    rw [mul_pow, Real.sq_sqrt (le_of_lt (div_pos ha hg))]
    field_simp [ne_of_gt hh]
  have harg_deriv : ∀ ζ : ℝ, HasDerivAt (fun z => s * z / h) (s / h) ζ := fun ζ => by
    have h1 := ((hasDerivAt_id ζ).const_mul s).div_const h
    simpa [mul_one] using h1
  have hp1 : ∀ ζ : ℝ, HasDerivAt p (p' ζ) ζ := by
    intro ζ
    have hsh := (Real.hasDerivAt_sinh (s * ζ / h)).comp ζ (harg_deriv ζ)
    have hfull := (hasDerivAt_id ζ).sub ((hsh.const_mul (h / s)).div_const (Real.cosh (s / 2)))
    convert hfull using 1
    · ext z; rfl
    · dsimp [p']; field_simp [ne_of_gt hh, ne_of_gt hs_pos, hch_ne]
  have hp2 : ∀ ζ : ℝ, HasDerivAt p' (p'' ζ) ζ := by
    intro ζ
    have hch := (Real.hasDerivAt_cosh (s * ζ / h)).comp ζ (harg_deriv ζ)
    have hfull := (hasDerivAt_const ζ (1 : ℝ)).sub (hch.div_const (Real.cosh (s / 2)))
    convert hfull using 1
    · ext z; rfl
    · dsimp [p'']; field_simp [ne_of_gt hh, hch_ne]; ring
  have hode : ∀ ζ : ℝ, -g_in * p'' ζ + alpha_perp * p ζ = alpha_perp * ζ := by
    intro ζ
    dsimp [p, p'']
    have h1 : g_in * (s / h) = alpha_perp * (h / s) := by
      have h2 : s ^ 2 * g_in = alpha_perp * h ^ 2 := by
        have := (div_eq_div_iff (pow_ne_zero 2 (ne_of_gt hh)) (ne_of_gt hg)).mp hs2
        linarith
      field_simp [ne_of_gt hh, ne_of_gt hs_pos]; linarith
    have h2 : -g_in * (-(s / h) * Real.sinh (s * ζ / h) / Real.cosh (s / 2)) =
        (g_in * (s / h)) * (Real.sinh (s * ζ / h) / Real.cosh (s / 2)) := by ring
    rw [h2, h1]; ring
  have hbc1 : p' (-h / 2) = 0 := by
    dsimp [p']
    have harg : s * (-h / 2) / h = -(s / 2) := by field_simp [ne_of_gt hh]
    rw [harg, Real.cosh_neg, div_self hch_ne, sub_self]
  have hbc2 : p' (h / 2) = 0 := by
    dsimp [p']
    have harg : s * (h / 2) / h = s / 2 := by field_simp [ne_of_gt hh]
    rw [harg, div_self hch_ne, sub_self]
  have hint : (∫ ζ in (-h / 2)..(h / 2), ζ * p ζ) = (h ^ 3 / 12) * thetaSlab s := by
    let F : ℝ → ℝ := fun ζ =>
      ζ ^ 3 / 3 - (h ^ 2 / (s ^ 2 * Real.cosh (s / 2))) *
        (ζ * Real.cosh (s * ζ / h) - (h / s) * Real.sinh (s * ζ / h))
    have hFd : ∀ ζ ∈ Set.uIcc (-h / 2) (h / 2), HasDerivAt F (ζ * p ζ) ζ := by
      intro ζ _
      have h1 := (hasDerivAt_pow 3 ζ).div_const 3
      have h2 := (hasDerivAt_id ζ).mul ((Real.hasDerivAt_cosh (s * ζ / h)).comp ζ (harg_deriv ζ))
      have h3 := ((Real.hasDerivAt_sinh (s * ζ / h)).comp ζ (harg_deriv ζ)).const_mul (h / s)
      have hfull := h1.sub ((h2.sub h3).const_mul (h ^ 2 / (s ^ 2 * Real.cosh (s / 2))))
      convert hfull using 1
      · ext z; rfl
      · dsimp [p]; norm_num
        field_simp [ne_of_gt hh, ne_of_gt hs_pos, hch_ne]; ring
    have hcont : IntervalIntegrable (fun ζ => ζ * p ζ) MeasureTheory.volume (-h / 2) (h / 2) := by
      have hc : Continuous (fun ζ => ζ * p ζ) := by dsimp [p]; fun_prop
      exact hc.intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hcont]
    dsimp [F]
    have harg1 : s * (h / 2) / h = s / 2 := by field_simp [ne_of_gt hh]
    have harg2 : s * (-h / 2) / h = -(s / 2) := by field_simp [ne_of_gt hh]
    rw [harg1, harg2, Real.cosh_neg, Real.sinh_neg]
    unfold thetaSlab
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [ne_of_gt hs_pos, hch_ne]; ring
  exact ⟨hp1, hp2, hode, hbc1, hbc2, hint⟩

end FerroelectricLimits.Theorem1
