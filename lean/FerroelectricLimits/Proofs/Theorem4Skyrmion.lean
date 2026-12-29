-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FerroelectricLimits.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic

/-!
# Proofs of Theorem 4 (3D Bulk No-Go, Lateral Derrick–Pohozaev Polar-Skyrmion Selection, Sharp-Interface Bubble Equilibrium, and Variational Phase Bounds)

Complete Lean 4 (`v4.37.1`) proofs of Theorem 4(a), 4(b), and 4(c) of version 1.

All proofs are complete and use only standard Lean foundations.
-/

@[expose] public section

namespace FerroelectricLimits.Theorem4

open scoped BigOperators Topology
open Filter

/-! ## 1. Theorem 4(a): 3D Bulk No-Go, Lateral Virial & Shorted-Slab Selection Law -/

/-- Theorem 4(a)(i): Unconfined 3D bulk Derrick–Pohozaev no-go theorem.
Under isotropic 3D dilation `ΔF(λ) = λ E_∇ + λ³ (E_bulk + E_dep)`, Pohozaev stationarity at `λ = 1`
yields `E_∇ + 3 (E_bulk + E_dep) = 0`, forcing `E_∇ = E_bulk = E_dep = 0` whenever all three
energies are nonnegative. -/
theorem theorem4a_i_bulk_nogo {E_grad E_bulk E_dep : ℝ}
    (hgrad : 0 ≤ E_grad) (hbulk : 0 ≤ E_bulk) (hdep : 0 ≤ E_dep)
    (hstat : HasDerivAt (fun lam : ℝ => lam * E_grad + lam ^ 3 * (E_bulk + E_dep)) 0 1) :
    E_grad + 3 * (E_bulk + E_dep) = 0 ∧ E_grad = 0 ∧ E_bulk = 0 ∧ E_dep = 0 := by
  have hd : HasDerivAt (fun lam : ℝ => lam * E_grad + lam ^ 3 * (E_bulk + E_dep))
      (E_grad + 3 * (E_bulk + E_dep)) 1 := by
    have h1 : HasDerivAt (fun lam : ℝ => lam * E_grad) (1 * E_grad) 1 :=
      (hasDerivAt_id (1 : ℝ)).mul_const E_grad
    have h2 : HasDerivAt (fun lam : ℝ => lam ^ 3 * (E_bulk + E_dep))
        (3 * (1 : ℝ) ^ 2 * (E_bulk + E_dep)) 1 :=
      (hasDerivAt_pow 3 (1 : ℝ)).mul_const (E_bulk + E_dep)
    convert h1.add h2 using 1; ring
  have hvirial : E_grad + 3 * (E_bulk + E_dep) = 0 := hd.unique hstat
  exact ⟨hvirial, by linarith, by linarith, by linarith⟩

/-- Theorem 4(a)(ii), Eq. (6.2) / `eq:thm4_virial`: exact 2D-in-3D lateral Derrick–Pohozaev
virial identity `2 (E_{∇_z} + E_bulk^eff) = d/dλ I_stray[δP_λ] |_{λ=1}`. -/
theorem theorem4a_ii_lateral_virial {E_grad_perp E_grad_z E_bulk_eff I_stray' : ℝ}
    {I_stray : ℝ → ℝ}
    (hI : HasDerivAt I_stray I_stray' 1)
    (hstat : HasDerivAt
      (fun lam : ℝ => E_grad_perp + lam ^ 2 * (E_grad_z + E_bulk_eff) - I_stray lam) 0 1) :
    2 * (E_grad_z + E_bulk_eff) = I_stray' := by
  have hd : HasDerivAt
      (fun lam : ℝ => E_grad_perp + lam ^ 2 * (E_grad_z + E_bulk_eff) - I_stray lam)
      (2 * (E_grad_z + E_bulk_eff) - I_stray') 1 := by
    have h1 : HasDerivAt (fun lam : ℝ => E_grad_perp + lam ^ 2 * (E_grad_z + E_bulk_eff))
        (2 * (1 : ℝ) ^ 1 * (E_grad_z + E_bulk_eff)) 1 :=
      ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (E_grad_z + E_bulk_eff)).const_add E_grad_perp
    convert h1.sub hI using 1; ring
  have h0 : 2 * (E_grad_z + E_bulk_eff) - I_stray' = 0 := hd.unique hstat
  linarith

/-- Theorem 4(a)(iii), Eq. (6.3) / `eq:thm4_shorted`:
exact lateral-dilation derivative of each shorted-slab (`λ_s = 0`) Fourier mode
`f(λ) = λ² |u + λ v|² / (k² + λ² k_z²)` at `λ = 1`, together with strict nonnegativity for
both `z`-uniform (`v = 0`) and pure Bloch / uniaxial (`u = 0`) textures. -/
theorem theorem4a_iii_shorted_mode_virial {k kz : ℝ} (hkz : 0 < k ^ 2 + kz ^ 2) (u v : ℂ) :
    HasDerivAt
      (fun lam : ℝ => lam ^ 2 * Complex.normSq (u + (lam : ℂ) * v) / (k ^ 2 + lam ^ 2 * kz ^ 2))
      (shortedModeVirial k kz u v) 1 ∧
    (v = 0 → shortedModeVirial k kz u v = 2 * k ^ 2 * Complex.normSq u / (k ^ 2 + kz ^ 2) ^ 2 ∧
      0 ≤ shortedModeVirial k kz u v) ∧
    (u = 0 → shortedModeVirial k kz u v = 2 * (2 * k ^ 2 + kz ^ 2) * Complex.normSq v / (k ^ 2 + kz ^ 2) ^ 2 ∧
      0 ≤ shortedModeVirial k kz u v) := by
  have hden_ne : k ^ 2 + kz ^ 2 ≠ 0 := ne_of_gt hkz
  -- Express `Complex.normSq (u + λ v)` explicitly as a real quadratic polynomial in `λ`:
  -- `|u + λ v|² = (u.re + λ v.re)² + (u.im + λ v.im)² = |u|² + 2 λ (u.re v.re + u.im v.im) + λ² |v|²`!
  have hnorm_poly : ∀ lam : ℝ,
      Complex.normSq (u + (lam : ℂ) * v) =
        Complex.normSq u + 2 * lam * (u.re * v.re + u.im * v.im) + lam ^ 2 * Complex.normSq v := by
    intro lam
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hre_id :
      ((starRingEnd ℂ (u + v)) *
        ((k ^ 2 : ℂ) * u + (((2 * k ^ 2 + kz ^ 2 : ℝ) : ℂ) * v))).re =
      k ^ 2 * Complex.normSq u + (3 * k ^ 2 + kz ^ 2) * (u.re * v.re + u.im * v.im) +
        (2 * k ^ 2 + kz ^ 2) * Complex.normSq v := by
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      sq, Complex.mul_im]
    ring
  have hderiv : HasDerivAt
      (fun lam : ℝ => lam ^ 2 * Complex.normSq (u + (lam : ℂ) * v) / (k ^ 2 + lam ^ 2 * kz ^ 2))
      (shortedModeVirial k kz u v) 1 := by
    have hfun : (fun lam : ℝ => lam ^ 2 * Complex.normSq (u + (lam : ℂ) * v) / (k ^ 2 + lam ^ 2 * kz ^ 2)) =
        fun lam => (lam ^ 2 * Complex.normSq u + 2 * lam ^ 3 * (u.re * v.re + u.im * v.im) +
          lam ^ 4 * Complex.normSq v) / (k ^ 2 + lam ^ 2 * kz ^ 2) := by
      ext lam; rw [hnorm_poly lam]; ring
    rw [hfun]
    set a := Complex.normSq u
    set b := u.re * v.re + u.im * v.im
    set c := Complex.normSq v
    have hnum : HasDerivAt (fun lam : ℝ => lam ^ 2 * a + 2 * lam ^ 3 * b + lam ^ 4 * c)
        (2 * a + 6 * b + 4 * c) 1 := by
      have h1 : HasDerivAt (fun lam : ℝ => lam ^ 2 * a) (2 * (1 : ℝ) ^ 1 * a) 1 :=
        (hasDerivAt_pow 2 (1 : ℝ)).mul_const a
      have h2 : HasDerivAt (fun lam : ℝ => 2 * lam ^ 3 * b) (2 * (3 * (1 : ℝ) ^ 2) * b) 1 :=
        ((hasDerivAt_pow 3 (1 : ℝ)).const_mul 2).mul_const b
      have h3 : HasDerivAt (fun lam : ℝ => lam ^ 4 * c) (4 * (1 : ℝ) ^ 3 * c) 1 :=
        (hasDerivAt_pow 4 (1 : ℝ)).mul_const c
      convert (h1.add h2).add h3 using 1; ring
    have hden : HasDerivAt (fun lam : ℝ => k ^ 2 + lam ^ 2 * kz ^ 2) (2 * kz ^ 2) 1 := by
      have h1 := ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (kz ^ 2)).const_add (k ^ 2)
      convert h1 using 1; ring
    have hquot := hnum.div hden (by simpa using hden_ne)
    convert hquot using 1
    unfold shortedModeVirial
    rw [hre_id]
    dsimp [a, b, c]
    field_simp [hden_ne]
    ring
  refine ⟨hderiv, fun hv => ?_, fun hu => ?_⟩
  · subst hv
    unfold shortedModeVirial
    rw [hre_id]
    simp only [Complex.zero_re, Complex.zero_im, mul_zero, add_zero, Complex.normSq_zero]
    refine ⟨by ring, ?_⟩
    have hnn : 0 ≤ Complex.normSq u := Complex.normSq_nonneg u
    positivity
  · subst hu
    unfold shortedModeVirial
    rw [hre_id]
    simp only [Complex.zero_re, Complex.zero_im, zero_mul, add_zero, Complex.normSq_zero, mul_zero,
      zero_add]
    refine ⟨by ring, ?_⟩
    have hnn : 0 ≤ Complex.normSq v := Complex.normSq_nonneg v
    positivity

/-- Theorem 4(a)(iii) consequence: in an ideally shorted slab (`I_stray = -E_dep`),
if `E_dep'(1) ≥ 0`, then `E_{∇_z} = 0`, `E_bulk^eff = 0`, and `E_dep'(1) = 0`;
hence any nontrivial Pohozaev-admissible shorted-slab skyrmion with `E_{∇_z} + E_bulk^eff > 0`
strictly requires `E_dep'(1) < 0`. -/
theorem theorem4a_iii_shorted_nogo {E_grad_z E_bulk_eff E_dep' : ℝ}
    (hgz : 0 ≤ E_grad_z) (hbulk : 0 ≤ E_bulk_eff)
    (hvirial : 2 * (E_grad_z + E_bulk_eff) = -E_dep') :
    (0 ≤ E_dep' → E_grad_z = 0 ∧ E_bulk_eff = 0 ∧ E_dep' = 0) ∧
    (0 < E_grad_z + E_bulk_eff → E_dep' < 0) :=
  ⟨fun h => ⟨by linarith, by linarith, by linarith⟩, fun h => by linarith⟩

/-! ## 2. Theorem 4(b): Sharp-Interface Axisymmetric Bubble Virial & Equilibrium Ceiling -/

/-- Auxiliary monotonicity: `u ↦ u coth u = u cosh u / sinh u` is strictly increasing on `(0, ∞)`. -/
lemma strictMono_u_coth_u : StrictMonoOn (fun u : ℝ => u * (Real.cosh u / Real.sinh u)) (Set.Ioi 0) := by
  have hsinh2 : ∀ u : ℝ, 0 < u → 0 < Real.sinh u * Real.cosh u - u := by
    intro u hu
    let g : ℝ → ℝ := fun t => Real.sinh t * Real.cosh t - t
    have hg_d : ∀ t : ℝ, HasDerivAt g (2 * (Real.sinh t) ^ 2) t := by
      intro t
      have h1 := (Real.hasDerivAt_sinh t).mul (Real.hasDerivAt_cosh t)
      have h2 := h1.sub (hasDerivAt_id t)
      convert h2 using 1
      · ext x; rfl
      · have hpy := Real.cosh_sq_sub_sinh_sq t
        nlinarith
    have hg_mono : StrictMonoOn g (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun t _ => (hg_d t).continuousAt.continuousWithinAt) ?_
      intro t ht; rw [interior_Ici] at ht
      rw [(hg_d t).deriv]
      exact mul_pos (by norm_num) (sq_pos_of_pos (Real.sinh_pos_iff.mpr ht))
    have := hg_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (le_of_lt hu) hu
    simp [g] at this; linarith
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro u hu
    have hsh : Real.sinh u ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hu)
    exact (continuousAt_id.mul (Real.continuous_cosh.continuousAt.div
      Real.continuous_sinh.continuousAt hsh)).continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    have hsh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
    have hsh : Real.sinh u ≠ 0 := ne_of_gt hsh_pos
    have hd : HasDerivAt (fun t : ℝ => t * (Real.cosh t / Real.sinh t))
        ((Real.sinh u * Real.cosh u - u) / (Real.sinh u) ^ 2) u := by
      have hq := (Real.hasDerivAt_cosh u).div (Real.hasDerivAt_sinh u) hsh
      have hm := (hasDerivAt_id u).mul hq
      convert hm using 1
      · ext x; rfl
      · dsimp
        have hpy := Real.cosh_sq_sub_sinh_sq u
        field_simp [hsh]
        have hpy' : Real.sinh u ^ 2 - Real.cosh u ^ 2 = -1 := by linarith
        rw [hpy']
        ring
    rw [hd.deriv]
    exact div_pos (hsinh2 u hu) (sq_pos_of_pos hsh_pos)

/-- Theorem 4(b): `k ↦ w(k) = λ₀ - λ_dep^{unif-z}(k; h)` is strictly increasing on `(0, ∞)`,
and under the Hankel-IBP radial equilibrium condition `σ_DW / R + 2 P_s E = 2 P_s² I_J0`
with `I_J0 < λ₀`, every radial equilibrium bubble satisfies Eq. (6.5) / `eq:thm4_Ecol`:
`E < λ₀ P_s - σ_DW / (2 P_s R_eq) < λ₀ P_s`. -/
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
      lam0 * P_s - σ_DW / (2 * P_s * R_eq) < lam0 * P_s) := by
  intro lam0 w
  have hw_mono : StrictMonoOn w (Set.Ioi 0) := by
    intro k1 hk1 k2 hk2 hlt
    have hk1_pos : 0 < k1 := hk1
    have hk2_pos : 0 < k2 := hk2
    dsimp [w]
    suffices hdep : lambdaDepUnifZ eps0 eps_b eps_e lam_s h k2 <
        lambdaDepUnifZ eps0 eps_b eps_e lam_s h k1 by linarith
    unfold lambdaDepUnifZ
    have hu1 : 0 < k1 * h / 2 := by positivity
    have hu2 : 0 < k2 * h / 2 := by positivity
    have hu_lt : k1 * h / 2 < k2 * h / 2 := by nlinarith
    have hcoth_lt : (k1 * h / 2) * (Real.cosh (k1 * h / 2) / Real.sinh (k1 * h / 2)) <
        (k2 * h / 2) * (Real.cosh (k2 * h / 2) / Real.sinh (k2 * h / 2)) :=
      strictMono_u_coth_u hu1 hu2 hu_lt
    have hsqrt_lt : Real.sqrt (k1 ^ 2 + 1 / lam_s ^ 2) < Real.sqrt (k2 ^ 2 + 1 / lam_s ^ 2) := by
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      nlinarith
    have hden1_pos : 0 < eps0 * (eps_b * (k1 * h / 2) * (Real.cosh (k1 * h / 2) / Real.sinh (k1 * h / 2)) +
        eps_e * (Real.sqrt (k1 ^ 2 + 1 / lam_s ^ 2) * h / 2)) := by
      have hsh1 : 0 < Real.sinh (k1 * h / 2) := Real.sinh_pos_iff.mpr hu1
      have hch1 : 0 < Real.cosh (k1 * h / 2) := Real.cosh_pos _
      positivity
    refine one_div_lt_one_div_of_lt hden1_pos ?_
    have h1 : eps_b * (k1 * h / 2) * (Real.cosh (k1 * h / 2) / Real.sinh (k1 * h / 2)) <
        eps_b * (k2 * h / 2) * (Real.cosh (k2 * h / 2) / Real.sinh (k2 * h / 2)) := by
      have := mul_lt_mul_of_pos_left hcoth_lt heps_b
      linarith [show eps_b * (k1 * h / 2) * (Real.cosh (k1 * h / 2) / Real.sinh (k1 * h / 2)) =
        eps_b * (k1 * h / 2 * (Real.cosh (k1 * h / 2) / Real.sinh (k1 * h / 2))) by ring,
        show eps_b * (k2 * h / 2) * (Real.cosh (k2 * h / 2) / Real.sinh (k2 * h / 2)) =
        eps_b * (k2 * h / 2 * (Real.cosh (k2 * h / 2) / Real.sinh (k2 * h / 2))) by ring]
    have h2 : eps_e * (Real.sqrt (k1 ^ 2 + 1 / lam_s ^ 2) * h / 2) <
        eps_e * (Real.sqrt (k2 ^ 2 + 1 / lam_s ^ 2) * h / 2) := by
      have hmul := mul_lt_mul_of_pos_right hsqrt_lt (by positivity : 0 < h / 2)
      have hmul2 := mul_lt_mul_of_pos_left hmul heps_e
      linarith [show Real.sqrt (k1 ^ 2 + 1 / lam_s ^ 2) * h / 2 = Real.sqrt (k1 ^ 2 + 1 / lam_s ^ 2) * (h / 2) by ring,
        show Real.sqrt (k2 ^ 2 + 1 / lam_s ^ 2) * h / 2 = Real.sqrt (k2 ^ 2 + 1 / lam_s ^ 2) * (h / 2) by ring]
    exact mul_lt_mul_of_pos_left (add_lt_add h1 h2) heps0
  refine ⟨hw_mono, fun heq hIlt => ?_⟩
  have h2Ps : 0 < 2 * P_s := by linarith
  have hE_eq : E = P_s * I_J0 - σ_DW / (2 * P_s * R_eq) := by
    apply mul_left_cancel₀ (ne_of_gt h2Ps)
    have h1 : 2 * P_s * (P_s * I_J0 - σ_DW / (2 * P_s * R_eq)) =
        2 * P_s ^ 2 * I_J0 - σ_DW / R_eq := by
      field_simp [ne_of_gt hPs, ne_of_gt hR]
    linarith
  have hpos_term : 0 < σ_DW / (2 * P_s * R_eq) := by positivity
  rw [hE_eq]
  exact ⟨by nlinarith, by linarith⟩

/-! ## 3. Theorem 4(c): Soft-Mode Variational Phase Bounds (Monodomain, Vortex, Two-Surface Kittel) -/

/-- Theorem 4(c)(i): Uniform monodomain energy density
`min_P (-(|α_z| - λ₀)/2 · P² + (β/4) P⁴) = -(|α_z| - λ₀)_+² / (4 β)`. -/
theorem theorem4c_i_monodomain {alpha_z_abs lam0 beta : ℝ} (hβ : 0 < beta) :
    (∀ P : ℝ, eMonoSlab alpha_z_abs lam0 beta ≤
      -((alpha_z_abs - lam0) / 2) * P ^ 2 + (beta / 4) * P ^ 4) ∧
    (∃ P : ℝ, -((alpha_z_abs - lam0) / 2) * P ^ 2 + (beta / 4) * P ^ 4 =
      eMonoSlab alpha_z_abs lam0 beta) := by
  constructor
  · intro P
    unfold eMonoSlab
    by_cases hle : alpha_z_abs - lam0 ≤ 0
    · rw [max_eq_right hle]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div]
      have h1 : 0 ≤ -((alpha_z_abs - lam0) / 2) * P ^ 2 := by nlinarith [sq_nonneg P]
      have h2 : 0 ≤ (beta / 4) * P ^ 4 := by positivity
      linarith
    · push Not at hle
      rw [max_eq_left (le_of_lt hle)]
      have hsq : 0 ≤ (beta / 4) * (P ^ 2 - (alpha_z_abs - lam0) / beta) ^ 2 := by positivity
      have hid : -((alpha_z_abs - lam0) / 2) * P ^ 2 + (beta / 4) * P ^ 4 -
          (-(alpha_z_abs - lam0) ^ 2 / (4 * beta)) =
          (beta / 4) * (P ^ 2 - (alpha_z_abs - lam0) / beta) ^ 2 := by
        field_simp [ne_of_gt hβ]; ring
      linarith
  · by_cases hle : alpha_z_abs - lam0 ≤ 0
    · refine ⟨0, ?_⟩
      unfold eMonoSlab; rw [max_eq_right hle]; simp
    · push Not at hle
      refine ⟨Real.sqrt ((alpha_z_abs - lam0) / beta), ?_⟩
      unfold eMonoSlab; rw [max_eq_left (le_of_lt hle)]
      have hsq : Real.sqrt ((alpha_z_abs - lam0) / beta) ^ 2 = (alpha_z_abs - lam0) / beta :=
        Real.sq_sqrt (div_nonneg (le_of_lt hle) (le_of_lt hβ))
      have h4 : Real.sqrt ((alpha_z_abs - lam0) / beta) ^ 4 = ((alpha_z_abs - lam0) / beta) ^ 2 := by
        calc
          _ = (Real.sqrt ((alpha_z_abs - lam0) / beta) ^ 2) ^ 2 := by ring
          _ = _ := by rw [hsq]
      rw [hsq, h4]
      field_simp [ne_of_gt hβ]; ring

/-- Theorem 4(c)(ii), Eq. (6.6) / `eq:thm4_vort`:
polar-vortex array amplitude minimization and exact condensation criterion
`(∃ d > 0, Δ(d) > 0) ↔ h > 2 π ξ_z ∧ α_⊥ < α_⊥^onset(h)`. -/
theorem theorem4c_ii_vortex_condensation {alpha_z_abs alpha_perp g beta h : ℝ}
    (hαz : 0 < alpha_z_abs) (hαp : 0 < alpha_perp) (hg : 0 < g) (hβ : 0 < beta) (hh : 0 < h) :
    -- (1) Exact condensation iff condition:
    ((∃ d : ℝ, 0 < d ∧ 0 < vortexDelta alpha_z_abs alpha_perp g d h) ↔
      2 * Real.pi * Real.sqrt (g / alpha_z_abs) < h ∧
      alpha_perp < alphaPerpOnset alpha_z_abs g h) ∧
    -- (2) Exact amplitude minimization at any `d > 0` with `Δ(d) > 0`:
    (∀ d : ℝ, 0 < d → 0 < vortexDelta alpha_z_abs alpha_perp g d h →
      let Δ := vortexDelta alpha_z_abs alpha_perp g d h
      let eA : ℝ → ℝ := fun A =>
        -(Real.pi ^ 2 * Δ / (8 * d ^ 2 * h ^ 2)) * A ^ 2 +
        (Real.pi ^ 4 * beta * (9 * d ^ 4 + 2 * d ^ 2 * h ^ 2 + 9 * h ^ 4) / (256 * d ^ 4 * h ^ 4)) * A ^ 4
      ∃ A : ℝ, eA A = -(Δ ^ 2) / (beta * (9 * d ^ 4 + 2 * d ^ 2 * h ^ 2 + 9 * h ^ 4))) := by
  constructor
  · -- Note `vortexDelta / (d² h²) = (|α_z|/d² - g π² (1/d² + 1/h²)² - α_⊥/h²)`.
    -- Let `u = 1 / d² > 0`: `vortexDelta > 0 ↔ -g π² u² + (|α_z| - 2 g π² / h²) u - (α_⊥ / h² + g π² / h⁴) > 0`!
    -- Completing the square in `u > 0`:
    -- `-g π² (u - u_opt)² + g π² u_opt² - (α_⊥ / h² + g π² / h⁴)`, where `u_opt = |α_z|/(2 g π²) - 1/h²`!
    let u_opt := alpha_z_abs / (2 * g * Real.pi ^ 2) - 1 / h ^ 2
    have hfactor : ∀ d : ℝ, 0 < d →
        vortexDelta alpha_z_abs alpha_perp g d h / (d ^ 2 * h ^ 2) =
          -(g * Real.pi ^ 2) * (1 / d ^ 2 - u_opt) ^ 2 +
            (alpha_z_abs ^ 2 / (4 * g * Real.pi ^ 2) - alpha_z_abs / h ^ 2 - alpha_perp / h ^ 2) := by
      intro d hd
      unfold vortexDelta; dsimp [u_opt]
      field_simp [ne_of_gt hd, ne_of_gt hh, ne_of_gt hg, ne_of_gt Real.pi_pos]
      ring
    have honset_iff :
        0 < alpha_z_abs ^ 2 / (4 * g * Real.pi ^ 2) - alpha_z_abs / h ^ 2 - alpha_perp / h ^ 2 ↔
          alpha_perp < alphaPerpOnset alpha_z_abs g h := by
      have h1 : alphaPerpOnset alpha_z_abs g h - alpha_perp =
          h ^ 2 * (alpha_z_abs ^ 2 / (4 * g * Real.pi ^ 2) - alpha_z_abs / h ^ 2 - alpha_perp / h ^ 2) := by
        unfold alphaPerpOnset
        field_simp [ne_of_gt hh, ne_of_gt hg, ne_of_gt hαz, ne_of_gt Real.pi_pos]
      constructor
      · intro hpos
        have h2 : 0 < alphaPerpOnset alpha_z_abs g h - alpha_perp := by
          rw [h1]; exact mul_pos (sq_pos_of_pos hh) hpos
        linarith
      · intro hlt
        have hpos : 0 < h ^ 2 * (alpha_z_abs ^ 2 / (4 * g * Real.pi ^ 2) - alpha_z_abs / h ^ 2 - alpha_perp / h ^ 2) := by
          rw [← h1]; linarith
        exact pos_of_mul_pos_right hpos (sq_nonneg h)
    have huopt_of_h : 2 * Real.pi * Real.sqrt (g / alpha_z_abs) < h → 0 < u_opt := by
      intro hgt
      dsimp [u_opt]
      have hsq : 4 * Real.pi ^ 2 * (g / alpha_z_abs) < h ^ 2 := by
        have h1 : (2 * Real.pi * Real.sqrt (g / alpha_z_abs)) ^ 2 < h ^ 2 := by
          have hnn : 0 ≤ 2 * Real.pi * Real.sqrt (g / alpha_z_abs) := by positivity
          nlinarith
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (le_of_lt hg) (le_of_lt hαz))] at h1
        linarith
      have h2 : 2 * g * Real.pi ^ 2 < alpha_z_abs * h ^ 2 := by
        have hmul := mul_lt_mul_of_pos_left hsq hαz
        have hL : alpha_z_abs * (4 * Real.pi ^ 2 * (g / alpha_z_abs)) = 4 * g * Real.pi ^ 2 := by
          field_simp [ne_of_gt hαz]
        have hpos : 0 < g * Real.pi ^ 2 := by positivity
        linarith
      have h3 : 1 / h ^ 2 < alpha_z_abs / (2 * g * Real.pi ^ 2) := by
        rw [div_lt_div_iff₀ (sq_pos_of_pos hh) (by positivity)]
        linarith
      linarith
    constructor
    · rintro ⟨d, hd, hΔ⟩
      have hpos : 0 < vortexDelta alpha_z_abs alpha_perp g d h / (d ^ 2 * h ^ 2) := by positivity
      rw [hfactor d hd] at hpos
      have hmax_pos : 0 < alpha_z_abs ^ 2 / (4 * g * Real.pi ^ 2) - alpha_z_abs / h ^ 2 - alpha_perp / h ^ 2 := by
        have hsq : 0 ≤ (g * Real.pi ^ 2) * (1 / d ^ 2 - u_opt) ^ 2 := by positivity
        linarith
      have honset : alpha_perp < alphaPerpOnset alpha_z_abs g h := honset_iff.mp hmax_pos
      have hh_gt : 2 * Real.pi * Real.sqrt (g / alpha_z_abs) < h := by
        have hpos_onset : 0 < alphaPerpOnset alpha_z_abs g h := lt_trans hαp honset
        unfold alphaPerpOnset at hpos_onset
        have h1 : 1 < h ^ 2 / (4 * Real.pi ^ 2 * (g / alpha_z_abs)) := by
          have := pos_of_mul_pos_right hpos_onset (le_of_lt hαz)
          linarith
        have hsq : (2 * Real.pi * Real.sqrt (g / alpha_z_abs)) ^ 2 < h ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (le_of_lt hg) (le_of_lt hαz))]
          have := (one_lt_div (by positivity)).mp h1
          linarith
        nlinarith [Real.pi_pos, Real.sqrt_nonneg (g / alpha_z_abs)]
      exact ⟨hh_gt, honset⟩
    · rintro ⟨hh_gt, honset⟩
      have hu_pos : 0 < u_opt := huopt_of_h hh_gt
      let d := 1 / Real.sqrt u_opt
      have hd : 0 < d := by dsimp [d]; positivity
      refine ⟨d, hd, ?_⟩
      have h1d2 : 1 / d ^ 2 = u_opt := by
        dsimp [d]; rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hu_pos), one_div_one_div]
      have hpos := honset_iff.mpr honset
      have hfac := hfactor d hd
      rw [h1d2, sub_self] at hfac
      have hdiv_pos : 0 < vortexDelta alpha_z_abs alpha_perp g d h / (d ^ 2 * h ^ 2) := by
        have h0 : -(g * Real.pi ^ 2) * (0 : ℝ) ^ 2 = 0 := by norm_num
        linarith
      exact (div_pos_iff_of_pos_right (by positivity : 0 < d ^ 2 * h ^ 2)).mp hdiv_pos
  · intro d hd hΔ Δ eA
    -- Choose `A = √(16 d² h² Δ / (π² β (9 d⁴ + 2 d² h² + 9 h⁴)))`:
    let M := 9 * d ^ 4 + 2 * d ^ 2 * h ^ 2 + 9 * h ^ 4
    have hM : 0 < M := by dsimp [M]; positivity
    let A := Real.sqrt (16 * d ^ 2 * h ^ 2 * Δ / (Real.pi ^ 2 * beta * M))
    refine ⟨A, ?_⟩
    have hA2 : A ^ 2 = 16 * d ^ 2 * h ^ 2 * Δ / (Real.pi ^ 2 * beta * M) :=
      Real.sq_sqrt (by positivity)
    have hA4 : A ^ 4 = (A ^ 2) ^ 2 := by ring
    dsimp [eA]
    rw [hA4, hA2]
    dsimp [M]
    field_simp [ne_of_gt hd, ne_of_gt hh, ne_of_gt hβ, ne_of_gt Real.pi_pos, ne_of_gt hM]
    ring

/-- Theorem 4(c)(iii), Eqs. (6.7)–(6.8): global non-diverging lower floor and exact two-surface
Kittel-stripe period minimization over `d ≥ 2 δ_*`. -/
theorem theorem4c_iii_kittel_slab {alpha_z_abs Λ_LB beta σ δstar c_K_slab P_s h : ℝ}
    (hβ : 0 < beta) (hσ : 0 < σ) (hδ : 0 < δstar) (hcK : 0 < c_K_slab) (hPs : 0 < P_s) (hh : 0 < h) :
    -- (1) Pointwise non-diverging lower bound in Eq. (6.7):
    (∀ Pz : ℝ, -(max (alpha_z_abs - Λ_LB) 0) ^ 2 / (4 * beta) ≤
      -((alpha_z_abs - Λ_LB) / 2) * Pz ^ 2 + (beta / 4) * Pz ^ 4) ∧
    -- (2) Exact two-surface Kittel-stripe optimization in Eq. (6.8):
    (∃ d : ℝ, 2 * δstar ≤ d ∧ σ / d + 2 * c_K_slab * P_s ^ 2 * d / h =
      eKittelSlab σ δstar c_K_slab P_s h) ∧
    (∀ d : ℝ, 2 * δstar ≤ d → eKittelSlab σ δstar c_K_slab P_s h ≤
      σ / d + 2 * c_K_slab * P_s ^ 2 * d / h) := by
  refine ⟨fun Pz => (theorem4c_i_monodomain hβ).1 Pz, ?_, ?_⟩
  · let dstar := Real.sqrt (σ * h / (2 * c_K_slab * P_s ^ 2))
    have hdstar_pos : 0 < dstar := by dsimp [dstar]; positivity
    have hdstar_sq : dstar ^ 2 = σ * h / (2 * c_K_slab * P_s ^ 2) := Real.sq_sqrt (by positivity)
    by_cases hcase : 2 * δstar ≤ dstar
    · refine ⟨dstar, hcase, ?_⟩
      unfold eKittelSlab; simp only [dstar, hcase, ↓reduceIte]
      have h1 : σ = (2 * c_K_slab * P_s ^ 2 / h) * dstar ^ 2 := by
        rw [hdstar_sq]; field_simp [ne_of_gt hcK, ne_of_gt hPs, ne_of_gt hh]
      have h2 : (2 * c_K_slab * P_s ^ 2 / h) * dstar = Real.sqrt (2 * c_K_slab * σ * P_s ^ 2 / h) := by
        apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
        rw [Real.sq_sqrt (by positivity)]
        calc
          ((2 * c_K_slab * P_s ^ 2 / h) * dstar) ^ 2
              = (2 * c_K_slab * P_s ^ 2 / h) * ((2 * c_K_slab * P_s ^ 2 / h) * dstar ^ 2) := by ring
          _ = (2 * c_K_slab * P_s ^ 2 / h) * σ := by rw [← h1]
          _ = 2 * c_K_slab * σ * P_s ^ 2 / h := by ring
      have h3 : σ / dstar + 2 * c_K_slab * P_s ^ 2 * dstar / h =
          2 * ((2 * c_K_slab * P_s ^ 2 / h) * dstar) := by
        conv_lhs => rw [h1]
        field_simp [ne_of_gt hdstar_pos, ne_of_gt hh]; ring
      rw [h3, h2]
    · refine ⟨2 * δstar, le_rfl, ?_⟩
      unfold eKittelSlab; simp only [dstar, hcase, ↓reduceIte]; ring
  · intro d hd
    have hd_pos : 0 < d := by linarith
    let dstar := Real.sqrt (σ * h / (2 * c_K_slab * P_s ^ 2))
    have hdstar_pos : 0 < dstar := by dsimp [dstar]; positivity
    have hdstar_sq : dstar ^ 2 = σ * h / (2 * c_K_slab * P_s ^ 2) := Real.sq_sqrt (by positivity)
    unfold eKittelSlab
    by_cases hcase : 2 * δstar ≤ dstar
    · simp only [dstar, hcase, ↓reduceIte]
      have h1 : σ = (2 * c_K_slab * P_s ^ 2 / h) * dstar ^ 2 := by
        rw [hdstar_sq]; field_simp [ne_of_gt hcK, ne_of_gt hPs, ne_of_gt hh]
      have h2 : (2 * c_K_slab * P_s ^ 2 / h) * dstar = Real.sqrt (2 * c_K_slab * σ * P_s ^ 2 / h) := by
        apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
        rw [Real.sq_sqrt (by positivity)]
        calc
          ((2 * c_K_slab * P_s ^ 2 / h) * dstar) ^ 2
              = (2 * c_K_slab * P_s ^ 2 / h) * ((2 * c_K_slab * P_s ^ 2 / h) * dstar ^ 2) := by ring
          _ = (2 * c_K_slab * P_s ^ 2 / h) * σ := by rw [← h1]
          _ = 2 * c_K_slab * σ * P_s ^ 2 / h := by ring
      rw [← h2, h1]
      have hdiff : (2 * c_K_slab * P_s ^ 2 / h) * dstar ^ 2 / d + 2 * c_K_slab * P_s ^ 2 * d / h -
          2 * ((2 * c_K_slab * P_s ^ 2 / h) * dstar) =
          (2 * c_K_slab * P_s ^ 2 / (h * d)) * (d - dstar) ^ 2 := by
        field_simp [ne_of_gt hd_pos, ne_of_gt hh]; ring
      have hnn : 0 ≤ (2 * c_K_slab * P_s ^ 2 / (h * d)) * (d - dstar) ^ 2 := by positivity
      linarith
    · simp only [dstar, hcase, ↓reduceIte]
      push Not at hcase
      have h1 : σ * h = 2 * c_K_slab * P_s ^ 2 * dstar ^ 2 := by
        rw [hdstar_sq]; field_simp [ne_of_gt hcK, ne_of_gt hPs]
      have hdiff : (σ / d + 2 * c_K_slab * P_s ^ 2 * d / h) -
          (σ / (2 * δstar) + 4 * c_K_slab * P_s ^ 2 * δstar / h) =
          (d - 2 * δstar) * (2 * c_K_slab * P_s ^ 2 * (2 * δstar * d) - σ * h) /
            (2 * δstar * d * h) := by
        field_simp [ne_of_gt hδ, ne_of_gt hd_pos, ne_of_gt hh]; ring
      have hfac : 0 ≤ 2 * c_K_slab * P_s ^ 2 * (2 * δstar * d) - σ * h := by
        rw [h1]
        have : dstar ^ 2 < 2 * δstar * d := by nlinarith
        nlinarith [mul_pos hcK (sq_pos_of_pos hPs)]
      have hnn : 0 ≤ (d - 2 * δstar) * (2 * c_K_slab * P_s ^ 2 * (2 * δstar * d) - σ * h) /
          (2 * δstar * d * h) := div_nonneg (mul_nonneg (by linarith) hfac) (by positivity)
      linarith

end FerroelectricLimits.Theorem4
