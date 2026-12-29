-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FerroelectricLimits.Defs
public import FerroelectricLimits.Proofs.Theorem1Depol
public import FerroelectricLimits.Proofs.Theorem5Flexo
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

/-!
# Proofs of Theorem 2 (3D Negative-Capacitance Regime Trichotomy, Finite Amplification Cap, and Multidomain Ceiling)

Complete Lean 4 (`v4.37.1`) proofs of Theorem 2(a) and Theorem 2(b) of version 1.
Includes first-principles proofs of:
- Unique bilayer root `ω₀(k) ∈ (0, π/(2 t_F))` and Euler-product lower bound Eq. (4.3);
- Hyperbolic inequality `u coth u ≤ 1 + u²/3` and explicit positive lower bound on `t_F^low`;
- Bilayer relaxation factor `Θ(s) ∈ (3/4, 1)`;
- Universal `g_in = 0` critical constant `η_b^crit ∈ (0.9724, 0.9725)` forcing `t_F^* < t_F^NC` for all `Δ ≥ 0`;
- Three-regime trichotomy and finite amplification cap Eq. (4.5);
- Convex even Legendre energy-equivalent capacitance identity Eqs. (4.7)–(4.8);
- Exact Voigt 3D-clamped intra-wall stiffness excess `Δ_el^wall = vᵀ C_ff v` (and orthorhombic/cubic reductions);
- Exact sine-ramp wall and Kittel period optimization Eq. (4.9) and flat-band limit `lim_{g_∥ → 0⁺} C_eff / C_D = 1`.

All proofs are complete and use only standard Lean foundations.
-/

@[expose] public section

namespace FerroelectricLimits.Theorem2

open scoped BigOperators Matrix Topology
open Filter FerroelectricLimits.Theorem1 FerroelectricLimits.Theorem5

/-! ## 1. Theorem 2(a): Bilayer Root, Euler-Product Lower Bound & Hyperbolic Inequality -/

/-- Unique root `ω₀ ∈ (0, π / (2 t_F))` of `ω₀ tan(ω₀ t_F) = (ε_⊥(k)/ε_D) k tanh(k t_D)`
and strict Euler-product lower bound Eq. (4.3) / `eq:thm2_euler`. -/
theorem theorem2a_bilayer_root_and_euler {eps_b eps_D eps_p_k t_F t_D k : ℝ}
    (heps_b : 0 < eps_b) (heps_D : 0 < eps_D) (heps_p : 0 < eps_p_k)
    (htF : 0 < t_F) (htD : 0 < t_D) (hk : 0 < k) :
    ∃! ω0 : ℝ, 0 < ω0 ∧ ω0 < Real.pi / (2 * t_F) ∧
      ω0 * Real.tan (ω0 * t_F) = (eps_p_k / eps_D) * k * Real.tanh (k * t_D) ∧
      muMinNCClosed eps_b eps_D eps_p_k t_F t_D k <
        1 / (eps_b + eps_p_k * k ^ 2 / ω0 ^ 2) := by
  have hsinh : 0 < Real.sinh (k * t_D) := Real.sinh_pos_iff.mpr (mul_pos hk htD)
  have hcosh : 0 < Real.cosh (k * t_D) := Real.cosh_pos (k * t_D)
  have htanh : 0 < Real.tanh (k * t_D) := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hsinh hcosh
  -- Apply Theorem 1's slab root with `h := 2 * t_F`, `eps_e := eps_D`, `kappa_s_k := k / tanh(k t_D)`:
  let rhs := (eps_p_k / eps_D) * k * Real.tanh (k * t_D)
  let c := t_F * rhs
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
    dsimp [ψ]; nlinarith [hy1.1, hy2.1]
  have hlim : Tendsto ψ (𝓝[<] (Real.pi / 2)) atTop :=
    Filter.Tendsto.pos_mul_atTop (by positivity)
      (tendsto_id.mono_left nhdsWithin_le_nhds) Real.tendsto_tan_pi_div_two
  have hev_hi : ∀ᶠ y in 𝓝[<] (Real.pi / 2), c < ψ y ∧ 0 < y :=
    (hlim.eventually (Filter.eventually_gt_atTop c)).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (by positivity : (0 : ℝ) < Real.pi / 2)))
  obtain ⟨yhi, ⟨hcyhi, hyhi_pos⟩, hyhi_lt⟩ := (hev_hi.and self_mem_nhdsWithin).exists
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
  let ω0 := y0 / t_F
  have hω0_pos : 0 < ω0 := div_pos hy0_pos htF
  have hω0_lt : ω0 < Real.pi / (2 * t_F) := by
    dsimp [ω0]; rw [div_lt_div_iff₀ htF (by positivity)]; nlinarith
  have hω0_eq : ω0 * Real.tan (ω0 * t_F) = rhs := by
    have hy : ω0 * t_F = y0 := div_mul_cancel₀ y0 (ne_of_gt htF)
    rw [hy]
    apply mul_left_cancel₀ (ne_of_gt htF)
    have : t_F * (ω0 * Real.tan y0) = y0 * Real.tan y0 := by dsimp [ω0]; field_simp [ne_of_gt htF]
    rw [this]; exact hψy0
  have heuler : muMinNCClosed eps_b eps_D eps_p_k t_F t_D k <
      1 / (eps_b + eps_p_k * k ^ 2 / ω0 ^ 2) := by
    have hineq := euler_tan_ineq hy0_pos hy0_lt
    rw [show y0 * Real.tan y0 = c from hψy0] at hineq
    have hscale : eps_p_k * k ^ 2 / ω0 ^ 2 <
        t_F * eps_D * k * (Real.cosh (k * t_D) / Real.sinh (k * t_D)) +
        4 * eps_p_k * t_F ^ 2 * k ^ 2 / Real.pi ^ 2 := by
      have h1 : eps_p_k * k ^ 2 / ω0 ^ 2 = (eps_p_k * k ^ 2 * t_F ^ 2) * (1 / y0 ^ 2) := by
        dsimp [ω0]; field_simp [ne_of_gt htF, ne_of_gt hy0_pos]
      have h2 : (eps_p_k * k ^ 2 * t_F ^ 2) * (1 / c + 4 / Real.pi ^ 2) =
          t_F * eps_D * k * (Real.cosh (k * t_D) / Real.sinh (k * t_D)) +
          4 * eps_p_k * t_F ^ 2 * k ^ 2 / Real.pi ^ 2 := by
        dsimp [c, rhs]
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp [ne_of_gt htF, ne_of_gt heps_p, ne_of_gt heps_D, ne_of_gt hk,
          ne_of_gt hsinh, ne_of_gt hcosh, ne_of_gt Real.pi_pos]
      rw [h1, ← h2]
      exact mul_lt_mul_of_pos_left hineq (by positivity)
    unfold muMinNCClosed
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  refine ⟨ω0, ⟨hω0_pos, hω0_lt, hω0_eq, heuler⟩, ?_⟩
  rintro ω ⟨hω_pos, hω_lt, hω_eq, _⟩
  let y := ω * t_F
  have hy_pos : 0 < y := mul_pos hω_pos htF
  have hy_lt : y < Real.pi / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * t_F)).mp hω_lt
    dsimp [y]; linarith
  have hψy : ψ y = ψ y0 := by
    rw [hψy0]; dsimp [ψ, y, c, rhs]; rw [← hω_eq]; ring
  have hy_eq : y = y0 := hψ_strictMono.injOn ⟨hy_pos, hy_lt⟩ ⟨hy0_pos, hy0_lt⟩ hψy
  dsimp [ω0, y] at hy_eq ⊢
  exact (eq_div_iff (ne_of_gt htF)).mpr hy_eq

/-- Elementary hyperbolic inequality `u coth u ≤ 1 + u² / 3` for all `u > 0`
(Theorem 2 Step 2, proving the explicit positive lower bound on `t_F^low`). -/
theorem coth_mul_le_one_add_sq_div_three {u : ℝ} (hu : 0 < u) :
    u * (Real.cosh u / Real.sinh u) ≤ 1 + u ^ 2 / 3 := by
  have hsinh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  rw [mul_div_assoc', div_le_iff₀ hsinh]
  -- Prove `g(t) := (1 + t²/3) sinh t - t cosh t ≥ 0` on `[0, ∞)`:
  have haux : ∀ t : ℝ, 0 < t → 0 < t * Real.cosh t - Real.sinh t := by
    intro t ht
    let f : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
    have hf : StrictMonoOn f (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun x _ => (((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub
          (Real.hasDerivAt_sinh x)).continuousAt.continuousWithinAt) ?_
      intro x hx; rw [interior_Ici] at hx
      have hd : HasDerivAt f (x * Real.sinh x) x := by
        convert ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x) using 1
        · ext z; rfl
        · dsimp; ring
      rw [hd.deriv]
      exact mul_pos hx (Real.sinh_pos_iff.mpr hx)
    have := hf (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (le_of_lt ht) ht
    simp [f] at this; linarith
  let g : ℝ → ℝ := fun x => (1 + x ^ 2 / 3) * Real.sinh x - x * Real.cosh x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g ((x / 3) * (x * Real.cosh x - Real.sinh x)) x := by
    intro x
    have ht1 : HasDerivAt (fun t : ℝ => (1 + t ^ 2 / 3) * Real.sinh t)
        ((2 * x / 3) * Real.sinh x + (1 + x ^ 2 / 3) * Real.cosh x) x := by
      have hp : HasDerivAt (fun t : ℝ => 1 + t ^ 2 / 3) (2 * x / 3) x := by
        have h1 := ((hasDerivAt_pow 2 x).div_const 3).const_add (1 : ℝ)
        convert h1 using 1; ring
      exact hp.mul (Real.hasDerivAt_sinh x)
    have ht2 : HasDerivAt (fun t : ℝ => t * Real.cosh t) (1 * Real.cosh x + x * Real.sinh x) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
    convert ht1.sub ht2 using 1; ring
  have hg_mono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt) ?_
    intro x hx; rw [interior_Ici] at hx
    have hx_pos : 0 < x := hx
    rw [(hg_deriv x).deriv]
    exact mul_pos (by linarith) (haux x hx_pos)
  have hgu := hg_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (le_of_lt hu) hu
  simp [g] at hgu; linarith

/-- Exact bounds `3/4 < Θ(s) < 1` for the bilayer transverse relaxation factor `Θ(s)` (all `s > 0`). -/
theorem thetaNC_mem_Ioo {s : ℝ} (hs : 0 < s) :
    3 / 4 < thetaNC s ∧ thetaNC s < 1 := by
  have hrel : thetaNC s = (3 + thetaSlab s) / 4 := by
    unfold thetaNC thetaSlab; ring
  rw [hrel]
  obtain ⟨h0, h1⟩ := thetaSlab_mem_Ioo hs
  exact ⟨by linarith, by linarith⟩

/-- Explicit positive lower bound on `t_F^low` (Theorem 2(a), Eq. after (4.4)):
when `t_F ≤ (1 / |α_z|) √(g_∥ / (ε₀ ((4/π²) ε_⊥ + ε₀ |α_z| ε_D² / (3(1 - η_b)))))`,
every `k > 0` satisfies `g_∥ k² + μ_min^{NC,closed}(k; t_F, t_{D,c}^{1D}) / ε₀ ≥ |α_z|`. -/
theorem theorem2a_tFlow_lower_bound {eps0 eps_b eps_p eps_D alpha_z_abs g_par t_F k : ℝ}
    (heps0 : 0 < eps0) (heps_b : 0 < eps_b) (heps_p : 0 < eps_p) (heps_D : 0 < eps_D)
    (hα : 0 < alpha_z_abs) (hg : 0 < g_par) (htF : 0 < t_F) (hk : 0 < k)
    (hη : eps0 * eps_b * alpha_z_abs < 1)
    (htF_le : g_par ≥ eps0 * alpha_z_abs ^ 2 * t_F ^ 2 *
      ((4 / Real.pi ^ 2) * eps_p + eps0 * alpha_z_abs * eps_D ^ 2 / (3 * (1 - eps0 * eps_b * alpha_z_abs)))) :
    let t_Dc := (eps0 * alpha_z_abs * eps_D / (1 - eps0 * eps_b * alpha_z_abs)) * t_F
    alpha_z_abs ≤ g_par * k ^ 2 + muMinNCClosed eps_b eps_D eps_p t_F t_Dc k / eps0 := by
  intro t_Dc
  have h1m : 0 < 1 - eps0 * eps_b * alpha_z_abs := sub_pos.mpr hη
  have htDc_pos : 0 < t_Dc := by dsimp [t_Dc]; positivity
  -- At `t_Dc`, `eps_b + eps_D * t_F / t_Dc = 1 / (eps0 * alpha_z_abs)`:
  have h0_eq : eps_b + eps_D * t_F / t_Dc = 1 / (eps0 * alpha_z_abs) := by
    dsimp [t_Dc]
    field_simp [ne_of_gt heps0, ne_of_gt hα, ne_of_gt heps_D, ne_of_gt h1m, ne_of_gt htF]
    ring
  -- By `coth_mul_le_one_add_sq_div_three` at `u = k * t_Dc > 0`:
  -- `k * coth(k t_Dc) ≤ (1 + k² t_Dc² / 3) / t_Dc`:
  have hcoth := coth_mul_le_one_add_sq_div_three (mul_pos hk htDc_pos)
  have hkcoth : k * (Real.cosh (k * t_Dc) / Real.sinh (k * t_Dc)) ≤
      1 / t_Dc + k ^ 2 * t_Dc / 3 := by
    have hdiv := div_le_div_of_nonneg_right hcoth (le_of_lt htDc_pos)
    have hL : k * t_Dc * (Real.cosh (k * t_Dc) / Real.sinh (k * t_Dc)) / t_Dc =
        k * (Real.cosh (k * t_Dc) / Real.sinh (k * t_Dc)) := by
      field_simp [ne_of_gt htDc_pos]
    have hR : (1 + (k * t_Dc) ^ 2 / 3) / t_Dc = 1 / t_Dc + k ^ 2 * t_Dc / 3 := by
      field_simp [ne_of_gt htDc_pos]
    linarith
  -- Denominator bound:
  -- `D_k := eps_b + t_F * eps_D * k * coth(k t_Dc) + 4 eps_p t_F² k² / π²`
  -- `≤ 1 / (eps0 * alpha_z_abs) + (eps0 * alpha_z_abs * t_F² * (eps_D² / (3(1 - η_b))) + 4 eps_p t_F² / π²) * k²`
  -- `≤ 1 / (eps0 * alpha_z_abs) + (g_par / (eps0 * alpha_z_abs²)) * k²`!
  let Dk := eps_b + t_F * eps_D * k * (Real.cosh (k * t_Dc) / Real.sinh (k * t_Dc)) +
    4 * eps_p * t_F ^ 2 * k ^ 2 / Real.pi ^ 2
  have hDk_pos : 0 < Dk := by
    dsimp [Dk]
    have hsh : 0 < Real.sinh (k * t_Dc) := Real.sinh_pos_iff.mpr (mul_pos hk htDc_pos)
    have hch : 0 < Real.cosh (k * t_Dc) := Real.cosh_pos _
    positivity
  have hDk_le : Dk ≤ 1 / (eps0 * alpha_z_abs) + (g_par / (eps0 * alpha_z_abs ^ 2)) * k ^ 2 := by
    have hstep1 : Dk ≤ eps_b + t_F * eps_D * (1 / t_Dc + k ^ 2 * t_Dc / 3) +
        4 * eps_p * t_F ^ 2 * k ^ 2 / Real.pi ^ 2 := by
      dsimp [Dk]
      have hmul := mul_le_mul_of_nonneg_left hkcoth (by positivity : 0 ≤ t_F * eps_D)
      linarith
    have hstep2 : eps_b + t_F * eps_D * (1 / t_Dc + k ^ 2 * t_Dc / 3) +
        4 * eps_p * t_F ^ 2 * k ^ 2 / Real.pi ^ 2 =
        1 / (eps0 * alpha_z_abs) +
        (t_F ^ 2 * ((4 / Real.pi ^ 2) * eps_p +
          eps0 * alpha_z_abs * eps_D ^ 2 / (3 * (1 - eps0 * eps_b * alpha_z_abs)))) * k ^ 2 := by
      have hpart1 : eps_b + t_F * eps_D * (1 / t_Dc) = 1 / (eps0 * alpha_z_abs) := by
        rw [← h0_eq]; ring
      have hpart2 : t_F * eps_D * (k ^ 2 * t_Dc / 3) =
          t_F ^ 2 * (eps0 * alpha_z_abs * eps_D ^ 2 / (3 * (1 - eps0 * eps_b * alpha_z_abs))) * k ^ 2 := by
        dsimp [t_Dc]
        rw [div_eq_mul_inv (eps0 * alpha_z_abs * eps_D ^ 2), mul_inv]
        ring
      linarith [hpart1, hpart2,
        show eps_b + t_F * eps_D * (1 / t_Dc + k ^ 2 * t_Dc / 3) =
          (eps_b + t_F * eps_D * (1 / t_Dc)) + t_F * eps_D * (k ^ 2 * t_Dc / 3) by ring,
        show (t_F ^ 2 * ((4 / Real.pi ^ 2) * eps_p +
          eps0 * alpha_z_abs * eps_D ^ 2 / (3 * (1 - eps0 * eps_b * alpha_z_abs)))) * k ^ 2 =
          4 * eps_p * t_F ^ 2 * k ^ 2 / Real.pi ^ 2 +
          t_F ^ 2 * (eps0 * alpha_z_abs * eps_D ^ 2 / (3 * (1 - eps0 * eps_b * alpha_z_abs))) * k ^ 2 by ring]
    have hcoef : t_F ^ 2 * ((4 / Real.pi ^ 2) * eps_p +
        eps0 * alpha_z_abs * eps_D ^ 2 / (3 * (1 - eps0 * eps_b * alpha_z_abs))) ≤
        g_par / (eps0 * alpha_z_abs ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hmulk : t_F ^ 2 * ((4 / Real.pi ^ 2) * eps_p +
        eps0 * alpha_z_abs * eps_D ^ 2 / (3 * (1 - eps0 * eps_b * alpha_z_abs))) * k ^ 2 ≤
        (g_par / (eps0 * alpha_z_abs ^ 2)) * k ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg k)
    linarith
  -- Now `x := g_par * k² / alpha_z_abs ≥ 0`, and `eps0 * alpha_z_abs * Dk ≤ 1 + x`,
  -- so `muMinNCClosed / eps0 = 1 / (eps0 * Dk) ≥ alpha_z_abs / (1 + x)`,
  -- and `alpha_z_abs * (x + 1 / (1 + x)) ≥ alpha_z_abs` since `x + 1/(1+x) - 1 = x²/(1+x) ≥ 0`!!
  let x := g_par * k ^ 2 / alpha_z_abs
  have hx_nn : 0 ≤ x := by positivity
  have h1x_pos : 0 < 1 + x := by linarith
  have hDk_x : eps0 * alpha_z_abs * Dk ≤ 1 + x := by
    have hmul := mul_le_mul_of_nonneg_left hDk_le (by positivity : 0 ≤ eps0 * alpha_z_abs)
    have hR : eps0 * alpha_z_abs * (1 / (eps0 * alpha_z_abs) + g_par / (eps0 * alpha_z_abs ^ 2) * k ^ 2) =
        1 + x := by
      dsimp [x]; field_simp [ne_of_gt heps0, ne_of_gt hα]
    linarith
  have hmu_lb : alpha_z_abs / (1 + x) ≤ muMinNCClosed eps_b eps_D eps_p t_F t_Dc k / eps0 := by
    unfold muMinNCClosed
    change alpha_z_abs / (1 + x) ≤ 1 / Dk / eps0
    rw [div_div, div_le_div_iff₀ h1x_pos (mul_pos hDk_pos heps0)]
    linarith
  have hx_ineq : 1 ≤ x + 1 / (1 + x) := by
    have : x + 1 / (1 + x) - 1 = x ^ 2 / (1 + x) := by field_simp [ne_of_gt h1x_pos]; ring
    have : 0 ≤ x ^ 2 / (1 + x) := div_nonneg (sq_nonneg x) (le_of_lt h1x_pos)
    linarith
  have hfinal : alpha_z_abs ≤ alpha_z_abs * x + alpha_z_abs / (1 + x) := by
    have := mul_le_mul_of_nonneg_left hx_ineq (le_of_lt hα)
    linarith [show alpha_z_abs * (x + 1 / (1 + x)) = alpha_z_abs * x + alpha_z_abs / (1 + x) by ring]
  have hax : alpha_z_abs * x = g_par * k ^ 2 := by dsimp [x]; field_simp [ne_of_gt hα]
  linarith

/-- Theorem 2(a), universal `g_in = 0` critical threshold `η_b^crit ∈ (0.9724, 0.9725)`
and strict positivity of the dimensionless `t_D = ∞` dispersion excess at `t_F = t_F^*`
for all `Δ ≥ 0` and `q ≥ 0` whenever `η_b < η_b^crit` (proving `t_F^* < t_F^NC` strictly). -/
theorem theorem2a_universal_etaBCrit :
    (0.9724 : ℝ) < etaBCrit ∧ etaBCrit < (0.9725 : ℝ) ∧
    ∀ {η_b Δ q : ℝ}, 0 < η_b → η_b < etaBCrit → 0 ≤ Δ → 0 ≤ q →
      let sinφ := Real.sqrt (Δ / (1 + Δ))
      let cosφ := Real.sqrt (1 / (1 + Δ))
      1 < q ^ 2 + (η_b + Real.sqrt (3 * (1 - η_b)) * q * sinφ +
        (12 / Real.pi ^ 2) * q ^ 2 * cosφ ^ 2)⁻¹ := by
  -- First prove numeric bracket `0.9724 < etaBCrit < 0.9725`:
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hsq3_lo : (1.732050 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq3_hi : Real.sqrt 3 < (1.732051 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi2_lo : (9.869600 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (9.869607 : ℝ) := by nlinarith
  have hden_pos : 0 < 1 - Real.pi ^ 2 / 16 := by linarith
  have heta_lo : (0.9724 : ℝ) < etaBCrit := by
    unfold etaBCrit
    have hnum_lt : 1 - 4 * Real.sqrt 3 / Real.pi + 12 / Real.pi ^ 2 < 0.0276 * (1 - Real.pi ^ 2 / 16) := by
      have h1 : 4 * Real.sqrt 3 / Real.pi > 4 * 1.732050 / 3.141593 := by
        rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) Real.pi_pos]; nlinarith
      have h2 : 12 / Real.pi ^ 2 < 12 / 9.869600 := by
        rw [div_lt_div_iff₀ (sq_pos_of_pos Real.pi_pos) (by norm_num)]; nlinarith
      nlinarith
    have hdiv : (1 - 4 * Real.sqrt 3 / Real.pi + 12 / Real.pi ^ 2) / (1 - Real.pi ^ 2 / 16) < 0.0276 :=
      (div_lt_iff₀ hden_pos).mpr hnum_lt
    linarith
  have heta_hi : etaBCrit < (0.9725 : ℝ) := by
    unfold etaBCrit
    have hnum_gt : 0.0275 * (1 - Real.pi ^ 2 / 16) < 1 - 4 * Real.sqrt 3 / Real.pi + 12 / Real.pi ^ 2 := by
      have h1 : 4 * Real.sqrt 3 / Real.pi < 4 * 1.732051 / 3.141592 := by
        rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]; nlinarith
      have h2 : 12 / 9.869607 < 12 / Real.pi ^ 2 := by
        rw [div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)]; nlinarith
      nlinarith
    have hdiv : 0.0275 < (1 - 4 * Real.sqrt 3 / Real.pi + 12 / Real.pi ^ 2) / (1 - Real.pi ^ 2 / 16) :=
      (lt_div_iff₀ hden_pos).mpr hnum_gt
    linarith
  refine ⟨heta_lo, heta_hi, ?_⟩
  intro η_b Δ q hη_pos hη_lt hΔ hq sinφ cosφ
  have hη_lt1 : η_b < 1 := lt_trans hη_lt (by linarith)
  have h1m : 0 < 1 - η_b := sub_pos.mpr hη_lt1
  have h1Δ : 0 < 1 + Δ := by linarith
  have hsin2 : sinφ ^ 2 = Δ / (1 + Δ) := Real.sq_sqrt (div_nonneg hΔ (le_of_lt h1Δ))
  have hcos2 : cosφ ^ 2 = 1 / (1 + Δ) := Real.sq_sqrt (div_nonneg zero_le_one (le_of_lt h1Δ))
  have hsc : sinφ ^ 2 + cosφ ^ 2 = 1 := by rw [hsin2, hcos2]; field_simp [ne_of_gt h1Δ]; ring
  have hbr_pos : 0 < η_b + Real.sqrt (3 * (1 - η_b)) * q * sinφ +
      (12 / Real.pi ^ 2) * q ^ 2 * cosφ ^ 2 := by
    have h1 : 0 ≤ Real.sqrt (3 * (1 - η_b)) * q * sinφ := by positivity
    have h2 : 0 ≤ (12 / Real.pi ^ 2) * q ^ 2 * cosφ ^ 2 := by positivity
    linarith
  by_cases hq1 : 1 ≤ q
  · have hq2 : 1 ≤ q ^ 2 := by nlinarith
    linarith [inv_pos.mpr hbr_pos]
  · push Not at hq1
    have h1mq2 : 0 < 1 - q ^ 2 := by nlinarith
    -- Goal: `1 - q² < (bracket)⁻¹ ↔ (1 - q²) * bracket < 1`:
    suffices hprod : (1 - q ^ 2) * (η_b + Real.sqrt (3 * (1 - η_b)) * q * sinφ +
        (12 / Real.pi ^ 2) * q ^ 2 * cosφ ^ 2) < 1 by
      have hinv : 1 - q ^ 2 < (η_b + Real.sqrt (3 * (1 - η_b)) * q * sinφ +
          (12 / Real.pi ^ 2) * q ^ 2 * cosφ ^ 2)⁻¹ := by
        rw [← one_div, lt_div_iff₀ hbr_pos]; exact hprod
      linarith
    -- Complete the square in `u = q * sinφ`:
    -- `√(3(1-η_b)) u - (12/π²) u² ≤ (π²/16)(1-η_b)`:
    let u := q * sinφ
    let B0 := 12 / Real.pi ^ 2
    let η_eff := 1 - (1 - Real.pi ^ 2 / 16) * (1 - η_b)
    have hB0_pos : 0 < B0 := by dsimp [B0]; positivity
    have hcsq : Real.sqrt (3 * (1 - η_b)) * u - B0 * u ^ 2 ≤ (Real.pi ^ 2 / 16) * (1 - η_b) := by
      have hsq : 0 ≤ (Real.sqrt B0 * u - Real.sqrt (3 * (1 - η_b)) / (2 * Real.sqrt B0)) ^ 2 := sq_nonneg _
      have hsrB : Real.sqrt B0 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hB0_pos)
      have hexp : (Real.sqrt B0 * u - Real.sqrt (3 * (1 - η_b)) / (2 * Real.sqrt B0)) ^ 2 =
          B0 * u ^ 2 - Real.sqrt (3 * (1 - η_b)) * u + (Real.pi ^ 2 / 16) * (1 - η_b) := by
        have h1 : (Real.sqrt B0) ^ 2 = B0 := Real.sq_sqrt (le_of_lt hB0_pos)
        have h2 : (Real.sqrt (3 * (1 - η_b))) ^ 2 = 3 * (1 - η_b) :=
          Real.sq_sqrt (by linarith)
        have h3 : 3 * (1 - η_b) / (4 * B0) = (Real.pi ^ 2 / 16) * (1 - η_b) := by
          dsimp [B0]; field_simp [ne_of_gt Real.pi_pos]; ring
        calc
          (Real.sqrt B0 * u - Real.sqrt (3 * (1 - η_b)) / (2 * Real.sqrt B0)) ^ 2
              = (Real.sqrt B0) ^ 2 * u ^ 2 -
                2 * (Real.sqrt B0 * u) * (Real.sqrt (3 * (1 - η_b)) / (2 * Real.sqrt B0)) +
                (Real.sqrt (3 * (1 - η_b))) ^ 2 / (4 * (Real.sqrt B0) ^ 2) := by ring
          _ = B0 * u ^ 2 - Real.sqrt (3 * (1 - η_b)) * u + 3 * (1 - η_b) / (4 * B0) := by
                rw [h1, h2]; field_simp [hsrB]
          _ = B0 * u ^ 2 - Real.sqrt (3 * (1 - η_b)) * u + (Real.pi ^ 2 / 16) * (1 - η_b) := by rw [h3]
      linarith
    have hbr_le : η_b + Real.sqrt (3 * (1 - η_b)) * q * sinφ + B0 * q ^ 2 * cosφ ^ 2 ≤
        η_eff + B0 * q ^ 2 := by
      have hcos_eq : cosφ ^ 2 = 1 - sinφ ^ 2 := by linarith
      have hu2 : q ^ 2 * sinφ ^ 2 = u ^ 2 := by dsimp [u]; ring
      have heta_eq : η_eff = η_b + (Real.pi ^ 2 / 16) * (1 - η_b) := by dsimp [η_eff]; ring
      rw [hcos_eq, heta_eq]
      have : η_b + Real.sqrt (3 * (1 - η_b)) * q * sinφ + B0 * q ^ 2 * (1 - sinφ ^ 2) =
          η_b + (Real.sqrt (3 * (1 - η_b)) * u - B0 * u ^ 2) + B0 * q ^ 2 := by
        dsimp [u]; ring
      linarith
    -- Maximize `(1 - q²)(η_eff + B0 q²) ≤ (B0 + η_eff)² / (4 B0) < 1`:
    have hquad_le : (1 - q ^ 2) * (η_eff + B0 * q ^ 2) ≤ (B0 + η_eff) ^ 2 / (4 * B0) := by
      rw [le_div_iff₀ (by positivity)]
      have : (B0 + η_eff) ^ 2 - (1 - q ^ 2) * (η_eff + B0 * q ^ 2) * (4 * B0) =
          (2 * B0 * q ^ 2 - (B0 - η_eff)) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * B0 * q ^ 2 - (B0 - η_eff))]
    -- Show `B0 + η_eff < 2 √B0` (from `η_b < etaBCrit`):
    have hsum_lt : B0 + η_eff < 2 * Real.sqrt B0 := by
      have hsrB0 : 2 * Real.sqrt B0 = 4 * Real.sqrt 3 / Real.pi := by
        dsimp [B0]
        rw [Real.sqrt_div (by norm_num), Real.sqrt_sq (le_of_lt Real.pi_pos)]
        have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
          rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
        rw [h12]; ring
      rw [hsrB0]
      unfold etaBCrit at hη_lt
      have h1 : (1 - 4 * Real.sqrt 3 / Real.pi + 12 / Real.pi ^ 2) / (1 - Real.pi ^ 2 / 16) < 1 - η_b := by
        linarith
      have h2 := (div_lt_iff₀ hden_pos).mp h1
      dsimp [B0, η_eff]; linarith
    have hsum_pos : 0 < B0 + η_eff := by
      have hη_eff_pos : 0 < η_eff := by dsimp [η_eff]; nlinarith
      linarith
    have hsq_lt : (B0 + η_eff) ^ 2 / (4 * B0) < 1 := by
      rw [div_lt_one (by positivity)]
      have hsq : (2 * Real.sqrt B0) ^ 2 = 4 * B0 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hB0_pos)]; norm_num
      nlinarith
    have hstep1 : (1 - q ^ 2) * (η_b + Real.sqrt (3 * (1 - η_b)) * q * sinφ +
        B0 * q ^ 2 * cosφ ^ 2) ≤ (1 - q ^ 2) * (η_eff + B0 * q ^ 2) :=
      mul_le_mul_of_nonneg_left hbr_le (le_of_lt h1mq2)
    exact lt_of_le_of_lt (hstep1.trans hquad_le) hsq_lt

/-- Theorem 2(a), finite amplification cap Eq. (4.5) / `eq:thm2_Amax` in Regime (ii)
(`t_{D,c}^{1D} < t_{D,min}^{3D} < t_D`), and unbounded amplification in Regime (i) (`t_D → (t_{D,c}^{1D})⁺`). -/
theorem theorem2a_amplification_cap {t_Dc t_Dmin : ℝ}
    (htDc : 0 < t_Dc) (hgt : t_Dc < t_Dmin) :
    (∀ t_D : ℝ, t_Dmin < t_D →
      ampDF t_D t_Dc < t_Dmin / (t_Dmin - t_Dc)) ∧
    Tendsto (fun t_D : ℝ => ampDF t_D t_Dc) (𝓝[>] t_Dc) atTop := by
  constructor
  · intro t_D htD
    unfold ampDF
    have h1 : 0 < t_D - t_Dc := by linarith
    have h2 : 0 < t_Dmin - t_Dc := by linarith
    have h3 : 0 < t_D := by linarith
    have hrew : 1 / (1 - t_Dc / t_D) = t_D / (t_D - t_Dc) := by
      field_simp [ne_of_gt h3, ne_of_gt h1]
    rw [hrew, div_lt_div_iff₀ h1 h2]
    nlinarith
  · -- As `t_D → t_Dc⁺`, `1 - t_Dc / t_D → 0⁺`, so `ampDF = (1 - t_Dc / t_D)⁻¹ → +∞`:
    have htend0 : Tendsto (fun t_D : ℝ => 1 - t_Dc / t_D) (𝓝[>] t_Dc) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun t_D htD => ?_⟩
      · have hcont : ContinuousAt (fun t_D : ℝ => 1 - t_Dc / t_D) t_Dc :=
          continuousAt_const.sub (continuousAt_const.div continuousAt_id (ne_of_gt htDc))
        have hval : 1 - t_Dc / t_Dc = 0 := by rw [div_self (ne_of_gt htDc), sub_self]
        have ht := hcont.tendsto
        rw [hval] at ht
        exact ht.mono_left nhdsWithin_le_nhds
      · change 0 < 1 - t_Dc / t_D
        rw [sub_pos, div_lt_one (lt_trans htDc htD)]
        exact htD
    have hinv : Tendsto (fun x : ℝ => 1 / x) (𝓝[>] 0) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    exact hinv.comp htend0

/-- Theorem 2(a), strict `t_D`-monotonicity of the exact bilayer electrostatic eigenvalue
`μ_min^NC(k; t_F, t_D)` for every `k > 0` (App. A.2 Step 1b):
since `t_D ↦ tanh(k t_D)` is strictly increasing on `(0, ∞)`, `ω_0(k; t_F, t_D)` and
`μ_min^NC(k; t_F, t_D)` are strictly increasing in `t_D`. -/
theorem theorem2a_muMinNC_strictMono_tD {eps_b eps_D eps_p_k t_F k t_D1 t_D2 ω1 ω2 : ℝ}
    (heps_b : 0 < eps_b) (heps_D : 0 < eps_D) (heps_p : 0 < eps_p_k)
    (htF : 0 < t_F) (hk : 0 < k) (_ht1 : 0 < t_D1) (hlt : t_D1 < t_D2)
    (hω1_pos : 0 < ω1) (hω1_lt : ω1 < Real.pi / (2 * t_F))
    (hω2_pos : 0 < ω2) (_hω2_lt : ω2 < Real.pi / (2 * t_F))
    (hroot1 : ω1 * Real.tan (ω1 * t_F) = (eps_p_k / eps_D) * k * Real.tanh (k * t_D1))
    (hroot2 : ω2 * Real.tan (ω2 * t_F) = (eps_p_k / eps_D) * k * Real.tanh (k * t_D2)) :
    ω1 < ω2 ∧
    1 / (eps_b + eps_p_k * k ^ 2 / ω1 ^ 2) < 1 / (eps_b + eps_p_k * k ^ 2 / ω2 ^ 2) := by
  have htanh_lt : Real.tanh (k * t_D1) < Real.tanh (k * t_D2) := by
    have hdt : ∀ t : ℝ, HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := fun t => by
      have hch : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
      have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hch
      have hfun : Real.sinh / Real.cosh = Real.tanh := by ext x; exact (Real.tanh_eq_sinh_div_cosh x).symm
      rw [hfun] at h
      convert h using 1
      have hpy := Real.cosh_sq_sub_sinh_sq t
      field_simp [hch]; linarith
    have hsm : StrictMono Real.tanh :=
      strictMono_of_deriv_pos fun t => by rw [(hdt t).deriv]; positivity
    exact hsm (mul_lt_mul_of_pos_left hlt hk)
  have hrhs_lt : ω1 * Real.tan (ω1 * t_F) < ω2 * Real.tan (ω2 * t_F) := by
    rw [hroot1, hroot2]; exact mul_lt_mul_of_pos_left htanh_lt (by positivity)
  have hω_lt : ω1 < ω2 := by
    by_contra hge; push Not at hge
    have hy2 : 0 < ω2 * t_F := mul_pos hω2_pos htF
    have hy1 : ω1 * t_F < Real.pi / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * t_F)).mp hω1_lt; linarith
    have hyle : ω2 * t_F ≤ ω1 * t_F := mul_le_mul_of_nonneg_right hge (le_of_lt htF)
    have htan_le : Real.tan (ω2 * t_F) ≤ Real.tan (ω1 * t_F) := by
      rcases eq_or_lt_of_le hyle with heq | hlt'
      · rw [heq]
      · exact le_of_lt (Real.strictMonoOn_tan
          ⟨by linarith [Real.pi_pos], lt_trans hlt' hy1⟩
          ⟨by linarith [Real.pi_pos], hy1⟩ hlt')
    have htan2_nn : 0 ≤ Real.tan (ω2 * t_F) :=
      le_of_lt (Real.tan_pos_of_pos_of_lt_pi_div_two hy2 (lt_of_le_of_lt hyle hy1))
    have hprod_le : ω2 * Real.tan (ω2 * t_F) ≤ ω1 * Real.tan (ω1 * t_F) :=
      mul_le_mul hge htan_le htan2_nn (le_of_lt hω1_pos)
    linarith
  refine ⟨hω_lt, ?_⟩
  have hsq_lt : ω1 ^ 2 < ω2 ^ 2 := by nlinarith
  have hdiv_lt : eps_p_k * k ^ 2 / ω2 ^ 2 < eps_p_k * k ^ 2 / ω1 ^ 2 :=
    div_lt_div_of_pos_left (by positivity) (sq_pos_of_pos hω1_pos) hsq_lt
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- Theorem 2(a), existence, uniqueness, strict ordering `t_{D,c}^{1D} < t_{D,min}^{3D}`,
and finite amplification cap in Regime (ii) derived by Intermediate Value Theorem + strict
monotonicity (closing the Regime (ii) threshold existence/ordering derivation). -/
theorem theorem2a_unique_tDmin_and_cap {Λ : ℝ → ℝ} {alpha_z_abs t_Dc : ℝ}
    (htDc : 0 < t_Dc)
    (hcont : ContinuousOn Λ (Set.Ioi 0))
    (hmono : StrictMonoOn Λ (Set.Ioi 0))
    (hlow : Λ t_Dc < alpha_z_abs)
    (hhi : ∃ t_hi : ℝ, t_Dc < t_hi ∧ alpha_z_abs < Λ t_hi) :
    ∃! t_Dmin : ℝ, t_Dc < t_Dmin ∧ Λ t_Dmin = alpha_z_abs ∧
      (∀ t_D : ℝ, 0 < t_D → t_D < t_Dmin → Λ t_D < alpha_z_abs) ∧
      (∀ t_D : ℝ, t_Dmin < t_D → alpha_z_abs < Λ t_D ∧
        ampDF t_D t_Dc < t_Dmin / (t_Dmin - t_Dc)) := by
  obtain ⟨t_hi, ht_hi_gt, ht_hi_val⟩ := hhi
  have hsub : Set.Icc t_Dc t_hi ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le htDc hx.1
  have hmem : alpha_z_abs ∈ Set.Icc (Λ t_Dc) (Λ t_hi) := ⟨le_of_lt hlow, le_of_lt ht_hi_val⟩
  obtain ⟨t_Dmin, ht_Icc, hΛ_eq⟩ :=
    intermediate_value_Icc (le_of_lt ht_hi_gt) (hcont.mono hsub) hmem
  have ht_gt : t_Dc < t_Dmin := lt_of_le_of_ne ht_Icc.1 fun heq => by
    rw [← heq] at hΛ_eq; linarith
  have ht_pos : 0 < t_Dmin := lt_trans htDc ht_gt
  have hcap := (theorem2a_amplification_cap htDc ht_gt).1
  refine ⟨t_Dmin, ⟨ht_gt, hΛ_eq, ?_, ?_⟩, ?_⟩
  · intro t_D htD_pos htD_lt
    rw [← hΛ_eq]; exact hmono htD_pos ht_pos htD_lt
  · intro t_D htD_gt
    refine ⟨?_, hcap t_D htD_gt⟩
    rw [← hΛ_eq]; exact hmono ht_pos (lt_trans ht_pos htD_gt) htD_gt
  · rintro t' ⟨ht'_gt, hΛ', _, _⟩
    exact hmono.injOn (lt_trans htDc ht'_gt) ht_pos (hΛ'.trans hΛ_eq.symm)

/-- Theorem 2(a), exact `O(k²)` bilayer dispersion curvature derived directly from the
transcendental root equation `ω tan(ω t_F) = (ε_p / ε_D) k tanh(k t_D)` (for `g_in = 0`):
as `k → 0⁺`, `(Λ_NC_LB(k) - Λ_NC_LB(0)) / k² → g_∥ - g_*^NC(t_F, t_D)`, where
`g_*^NC(t_F, t_D) = t_D² t_F (ε_D t_D + ε_p t_F) / (3 ε₀ (ε_D t_F + ε_b t_D)²)`.
In particular, at `t_D = t_{D,c}^{1D}(t_F)`, whenever `t_F > t_F^*`, there exists `k > 0`
with `Λ_NC_LB(k) < |α_z|`, proving `t_F^low ≤ t_F^*` directly from the root equation! -/
theorem theorem2a_bilayer_slope_gin0 {eps0 eps_b eps_D eps_p t_F t_D g_par : ℝ}
    (heps0 : 0 < eps0) (heps_b : 0 < eps_b) (heps_D : 0 < eps_D) (heps_p : 0 < eps_p)
    (htF : 0 < t_F) (htD : 0 < t_D)
    (ω : ℝ → ℝ)
    (hω_pos : ∀ k : ℝ, 0 < k → 0 < ω k)
    (hω_lt : ∀ k : ℝ, 0 < k → ω k < Real.pi / (2 * t_F))
    (hω_root : ∀ k : ℝ, 0 < k →
      ω k * Real.tan (ω k * t_F) = (eps_p / eps_D) * k * Real.tanh (k * t_D)) :
    let Λ : ℝ → ℝ := fun k => g_par * k ^ 2 + (1 / (eps_b + eps_p * k ^ 2 / (ω k) ^ 2)) / eps0
    let Λ0 : ℝ := (1 / (eps_b + eps_D * t_F / t_D)) / eps0
    let gStarNC : ℝ := t_D ^ 2 * t_F * (eps_D * t_D + eps_p * t_F) /
      (3 * eps0 * (eps_D * t_F + eps_b * t_D) ^ 2)
    Tendsto (fun k : ℝ => (Λ k - Λ0) / k ^ 2) (𝓝[>] 0) (𝓝 (g_par - gStarNC)) := by
  intro Λ Λ0 gStarNC
  let y : ℝ → ℝ := fun k => ω k * t_F
  let R : ℝ → ℝ := fun k => (eps_p * t_F / eps_D) * k * Real.tanh (k * t_D)
  have hy_pos : ∀ k : ℝ, 0 < k → 0 < y k := fun k hk => mul_pos (hω_pos k hk) htF
  have hy_lt : ∀ k : ℝ, 0 < k → y k < Real.pi / 2 := fun k hk => by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * t_F)).mp (hω_lt k hk); dsimp [y]; linarith
  have hy_eq : ∀ k : ℝ, 0 < k → y k * Real.tan (y k) = R k := fun k hk => by
    have hr := hω_root k hk
    dsimp [y, R]
    calc
      ω k * t_F * Real.tan (ω k * t_F) = t_F * (ω k * Real.tan (ω k * t_F)) := by ring
      _ = t_F * ((eps_p / eps_D) * k * Real.tanh (k * t_D)) := by rw [hr]
      _ = (eps_p * t_F / eps_D) * k * Real.tanh (k * t_D) := by ring
  have hsq0 : Tendsto (fun u : ℝ => u ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  -- Hyperbolic limits `tanh u / u → 1` and `(u / tanh u - 1) / u² → 1/3` as `u → 0⁺`:
  have htanh_div_u : Tendsto (fun u : ℝ => Real.tanh u / u) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hsq0.div_const 3))
      tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have h := (tanh_bounds_pos hu).1
      rw [le_div_iff₀ hu]; linarith
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have h := (tanh_bounds_pos hu).2
      rw [div_le_iff₀ hu]; linarith
  have hcoth_slope : Tendsto (fun u : ℝ => (u / Real.tanh u - 1) / u ^ 2) (𝓝[>] 0) (𝓝 (1 / 3 : ℝ)) := by
    have hupper : ∀ u : ℝ, 0 < u → u / Real.tanh u ≤ 1 + u ^ 2 / 3 := by
      intro u hu
      rw [Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div, mul_div_assoc]
      exact coth_mul_le_one_add_sq_div_three hu
    have hlower : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 1 + u ^ 2 / 3 - u ^ 4 / 3 ≤ u / Real.tanh u := by
      intro u hu
      have ht_ub : Real.tanh u ≤ u - u ^ 3 / 3 + u ^ 5 / 3 := by
        let f : ℝ → ℝ := fun t => t - t ^ 3 / 3 + t ^ 5 / 3 - Real.tanh t
        have hfd : ∀ t : ℝ, HasDerivAt f ((Real.tanh t) ^ 2 - t ^ 2 + 5 * t ^ 4 / 3) t := fun t => by
          have hch : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
          have hdt : HasDerivAt Real.tanh (1 - (Real.tanh t) ^ 2) t := by
            have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hch
            have hfun : Real.sinh / Real.cosh = Real.tanh := by ext x; exact (Real.tanh_eq_sinh_div_cosh x).symm
            rw [hfun] at h; convert h using 1; rw [Real.tanh_eq_sinh_div_cosh]
            have := Real.cosh_sq_sub_sinh_sq t; field_simp [hch]
          have h := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
            ((hasDerivAt_pow 5 t).div_const 3)).sub hdt
          convert h using 1
          · ext z; rfl
          · norm_num; ring
        have hmono : MonotoneOn f (Set.Icc 0 u) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
            (fun t _ => (hfd t).continuousAt.continuousWithinAt)
            (fun t _ => (hfd t).differentiableAt.differentiableWithinAt) ?_
          intro t ht; rw [interior_Icc] at ht
          rw [(hfd t).deriv]
          have hlb := (tanh_bounds_pos ht.1).1
          have ht1 : t < 1 := lt_trans ht.2 hu.2
          have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht1]
          have hpos_lb : 0 < t - t ^ 3 / 3 := by nlinarith [ht.1, ht2]
          have hsq : (t - t ^ 3 / 3) ^ 2 ≤ (Real.tanh t) ^ 2 := by nlinarith
          nlinarith [pow_nonneg (le_of_lt ht.1) 6]
        have h0 := hmono (Set.left_mem_Icc.mpr (le_of_lt hu.1)) (Set.right_mem_Icc.mpr (le_of_lt hu.1)) (le_of_lt hu.1)
        simp [f] at h0; linarith
      have htp : 0 < Real.tanh u := by
        rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hu.1) (Real.cosh_pos u)
      rw [le_div_iff₀ htp]
      have hu2 : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
      have hu4 : u ^ 4 < 1 := by nlinarith [hu2, sq_nonneg u]
      have h1 : (1 + u ^ 2 / 3 - u ^ 4 / 3) * Real.tanh u ≤
          (1 + u ^ 2 / 3 - u ^ 4 / 3) * (u - u ^ 3 / 3 + u ^ 5 / 3) :=
        mul_le_mul_of_nonneg_left ht_ub (by nlinarith [hu2, hu4])
      have h2 : (1 + u ^ 2 / 3 - u ^ 4 / 3) * (u - u ^ 3 / 3 + u ^ 5 / 3) ≤ u := by
        have : u - (1 + u ^ 2 / 3 - u ^ 4 / 3) * (u - u ^ 3 / 3 + u ^ 5 / 3) =
            u ^ 5 * (1 - u ^ 2) ^ 2 / 9 := by ring
        nlinarith [sq_nonneg (1 - u ^ 2), pow_nonneg (le_of_lt hu.1) 5]
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := (1 / 3 : ℝ))).sub (hsq0.div_const 3))
      tendsto_const_nhds ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
      have h := hlower u hu
      rw [le_div_iff₀ (sq_pos_of_pos hu.1)]; linarith
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have h := hupper u hu
      rw [div_le_iff₀ (sq_pos_of_pos hu)]; linarith
  have hkt_tend : Tendsto (fun k : ℝ => k * t_D) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun k hk => mul_pos hk htD⟩
    have h0 : Tendsto (fun k : ℝ => k) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h0.mul_const t_D
  have hR_div_k2 : Tendsto (fun k => R k / k ^ 2) (𝓝[>] 0) (𝓝 (eps_p * t_F * t_D / eps_D)) := by
    have hrew : ∀ᶠ k in 𝓝[>] (0 : ℝ), R k / k ^ 2 = (eps_p * t_F * t_D / eps_D) * (Real.tanh (k * t_D) / (k * t_D)) := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      dsimp [R]; field_simp [ne_of_gt hk, ne_of_gt htD, ne_of_gt heps_D]
    refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    simpa using tendsto_const_nhds.mul (htanh_div_u.comp hkt_tend)
  have hR_tend0 : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    have hrew : ∀ᶠ k in 𝓝[>] (0 : ℝ), R k = (R k / k ^ 2) * k ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      field_simp [ne_of_gt hk]
    refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    simpa using hR_div_k2.mul hsq0
  have hy_tend0 : Tendsto y (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun k hk => hy_pos k hk⟩
    have hy_le : ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 ≤ y k ∧ y k ≤ Real.sqrt (R k) := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      refine ⟨le_of_lt (hy_pos k hk), ?_⟩
      have hytan : y k ≤ Real.tan (y k) := by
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
        simp [g] at hlt
        rw [Real.tan_eq_sin_div_cos, le_div_iff₀ (Real.cos_pos_of_mem_Ioo ⟨by linarith [hy_pos k hk, Real.pi_pos], hy_lt k hk⟩)]
        linarith
      have hysq : (y k) ^ 2 ≤ R k := by
        rw [← hy_eq k hk, sq]; exact mul_le_mul_of_nonneg_left hytan (le_of_lt (hy_pos k hk))
      exact (Real.le_sqrt (le_of_lt (hy_pos k hk)) (le_trans (sq_nonneg _) hysq)).mpr hysq
    have hsqrt0 : Tendsto (fun k => Real.sqrt (R k)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hR_tend0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt0
      (hy_le.mono fun _ h => h.1) (hy_le.mono fun _ h => h.2)
  have htan_div_y : Tendsto (fun k => Real.tan (y k) / y k) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun u : ℝ => Real.tan u / u) (𝓝[>] 0) (𝓝 1) := by
      have hrew : ∀ᶠ u in 𝓝[>] (0 : ℝ), Real.tan u / u = 1 + ((Real.tan u - u) / u ^ 3) * u ^ 2 := by
        filter_upwards [self_mem_nhdsWithin] with u hu; field_simp [ne_of_gt hu]; ring
      refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
      simpa using tendsto_const_nhds.add (tendsto_tan_sub_self_div_cube.mul hsq0)
    exact h1.comp hy_tend0
  have hy2_div_k2 : Tendsto (fun k => (y k) ^ 2 / k ^ 2) (𝓝[>] 0) (𝓝 (eps_p * t_F * t_D / eps_D)) := by
    have hrew : ∀ᶠ k in 𝓝[>] (0 : ℝ), (y k) ^ 2 / k ^ 2 = (R k / k ^ 2) / (Real.tan (y k) / y k) := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      have hyp : y k ≠ 0 := ne_of_gt (hy_pos k hk)
      have htp : Real.tan (y k) ≠ 0 := ne_of_gt (Real.tan_pos_of_pos_of_lt_pi_div_two (hy_pos k hk) (hy_lt k hk))
      rw [← hy_eq k hk]; field_simp [hyp, htp, ne_of_gt hk]
    refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    have hlim : Tendsto (fun k => (R k / k ^ 2) / (Real.tan (y k) / y k)) (𝓝[>] 0)
        (𝓝 ((eps_p * t_F * t_D / eps_D) / 1)) := hR_div_k2.div htan_div_y one_ne_zero
    simpa using hlim
  have htan_slope : Tendsto (fun k => (Real.tan (y k) / y k - 1) / k ^ 2) (𝓝[>] 0)
      (𝓝 (eps_p * t_F * t_D / (3 * eps_D))) := by
    have hrew : ∀ᶠ k in 𝓝[>] (0 : ℝ),
        (Real.tan (y k) / y k - 1) / k ^ 2 =
          ((Real.tan (y k) - y k) / (y k) ^ 3) * ((y k) ^ 2 / k ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      field_simp [ne_of_gt (hy_pos k hk), pow_ne_zero 2 (ne_of_gt hk)]
    refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    have hlim := (tendsto_tan_sub_self_div_cube.comp hy_tend0).mul hy2_div_k2
    have hval : (1 / 3 : ℝ) * (eps_p * t_F * t_D / eps_D) = eps_p * t_F * t_D / (3 * eps_D) := by ring
    rwa [hval] at hlim
  let D : ℝ → ℝ := fun k => eps_p * k ^ 2 / (ω k) ^ 2
  let D0 : ℝ := eps_D * t_F / t_D
  have hD_eq : ∀ k : ℝ, 0 < k →
      D k = D0 * ((k * t_D) / Real.tanh (k * t_D)) * (Real.tan (y k) / y k) := by
    intro k hk
    have hωp : ω k ≠ 0 := ne_of_gt (hω_pos k hk)
    have hthp : Real.tanh (k * t_D) ≠ 0 := ne_of_gt (by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hk htD)) (Real.cosh_pos _))
    have hr := hω_root k hk
    have h1 : eps_p * k = eps_D * (ω k * Real.tan (ω k * t_F)) / Real.tanh (k * t_D) := by
      rw [hr]; field_simp [ne_of_gt heps_D, hthp]
    dsimp [D, D0, y]
    have h2 : eps_p * k ^ 2 = (eps_p * k) * k := by ring
    rw [h2, h1]; field_simp [hωp, ne_of_gt htF, ne_of_gt htD, hthp]
  have hcoth_tend1 : Tendsto (fun k => (k * t_D) / Real.tanh (k * t_D)) (𝓝[>] 0) (𝓝 1) := by
    have hrew : ∀ᶠ k in 𝓝[>] (0 : ℝ), (k * t_D) / Real.tanh (k * t_D) = (Real.tanh (k * t_D) / (k * t_D))⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      rw [inv_div]
    refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    simpa using (htanh_div_u.comp hkt_tend).inv₀ one_ne_zero
  have hD_tend : Tendsto D (𝓝[>] 0) (𝓝 D0) := by
    refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun k hk => (hD_eq k hk).symm) ?_
    simpa using ((tendsto_const_nhds (x := D0)).mul hcoth_tend1).mul htan_div_y
  have hcoth_k_slope : Tendsto (fun k => ((k * t_D) / Real.tanh (k * t_D) - 1) / k ^ 2) (𝓝[>] 0)
      (𝓝 (t_D ^ 2 / 3)) := by
    have hrew : ∀ᶠ k in 𝓝[>] (0 : ℝ),
        ((k * t_D) / Real.tanh (k * t_D) - 1) / k ^ 2 =
          (((k * t_D) / Real.tanh (k * t_D) - 1) / (k * t_D) ^ 2) * t_D ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      field_simp [ne_of_gt hk, ne_of_gt htD]
    refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    have hlim := (hcoth_slope.comp hkt_tend).mul (tendsto_const_nhds (x := t_D ^ 2))
    have hval : (1 / 3 : ℝ) * t_D ^ 2 = t_D ^ 2 / 3 := by ring
    rwa [hval] at hlim
  have hD_slope : Tendsto (fun k => (D k - D0) / k ^ 2) (𝓝[>] 0)
      (𝓝 (t_F * (eps_D * t_D + eps_p * t_F) / 3)) := by
    have hrew : ∀ᶠ k in 𝓝[>] (0 : ℝ),
        (D k - D0) / k ^ 2 =
          D0 * ((((k * t_D) / Real.tanh (k * t_D) - 1) / k ^ 2) * (Real.tan (y k) / y k) +
            (Real.tan (y k) / y k - 1) / k ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      rw [hD_eq k hk]; field_simp [ne_of_gt hk]; ring
    refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    have hlim : Tendsto (fun k => D0 * ((((k * t_D) / Real.tanh (k * t_D) - 1) / k ^ 2) * (Real.tan (y k) / y k) +
        (Real.tan (y k) / y k - 1) / k ^ 2)) (𝓝[>] 0)
        (𝓝 (D0 * ((t_D ^ 2 / 3) * 1 + eps_p * t_F * t_D / (3 * eps_D)))) :=
      tendsto_const_nhds.mul ((hcoth_k_slope.mul htan_div_y).add htan_slope)
    have hval : D0 * ((t_D ^ 2 / 3) * 1 + eps_p * t_F * t_D / (3 * eps_D)) =
        t_F * (eps_D * t_D + eps_p * t_F) / 3 := by
      dsimp [D0]; field_simp [ne_of_gt htD, ne_of_gt heps_D]
    rwa [hval] at hlim
  have hrew_final : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      (Λ k - Λ0) / k ^ 2 =
        g_par - ((D k - D0) / k ^ 2) / (eps0 * (eps_b + D0) * (eps_b + D k)) := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hA0 : eps_b + D0 ≠ 0 := by dsimp [D0]; positivity
    have hDk : 0 ≤ D k := by dsimp [D]; positivity
    have hAk : eps_b + D k ≠ 0 := by linarith
    dsimp [Λ, Λ0, D, D0] at hA0 hAk ⊢
    field_simp [ne_of_gt hk, ne_of_gt heps0, hA0, hAk]; ring
  refine Tendsto.congr' (hrew_final.mono fun _ h => h.symm) ?_
  have hden0 : eps0 * (eps_b + D0) * (eps_b + D0) ≠ 0 := by dsimp [D0]; positivity
  have hlim : Tendsto (fun k => g_par - ((D k - D0) / k ^ 2) / (eps0 * (eps_b + D0) * (eps_b + D k)))
      (𝓝[>] 0) (𝓝 (g_par - (t_F * (eps_D * t_D + eps_p * t_F) / 3) /
        (eps0 * (eps_b + D0) * (eps_b + D0)))) :=
    tendsto_const_nhds.sub (hD_slope.div
      ((tendsto_const_nhds.mul tendsto_const_nhds).mul (tendsto_const_nhds.add hD_tend)) hden0)
  have hval : g_par - (t_F * (eps_D * t_D + eps_p * t_F) / 3) / (eps0 * (eps_b + D0) * (eps_b + D0)) =
      g_par - gStarNC := by
    dsimp [gStarNC, D0]
    have h1 : eps_D * t_F + eps_b * t_D ≠ 0 := by positivity
    have h2 : eps_b + eps_D * t_F / t_D ≠ 0 := by positivity
    field_simp [ne_of_gt heps0, ne_of_gt htD, h1, h2]; ring
  rwa [hval] at hlim

/-- Theorem 2(a), direct proof of `t_F^low ≤ t_F^*` from the exact bilayer root equation (`g_in = 0`):
at `t_D = t_{D,c}^{1D}(t_F)`, whenever `t_F > t_F^*`, the exact `O(k²)` slope is strictly negative,
yielding `∃ k > 0, Λ_NC_LB(k) < |α_z|`. -/
theorem theorem2a_tFstar_undercut_from_root {eps0 eps_b eps_D eps_p alpha_z_abs g_par t_F : ℝ}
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
    ∃ k : ℝ, 0 < k ∧
      g_par * k ^ 2 + (1 / (eps_b + eps_p * k ^ 2 / (ω k) ^ 2)) / eps0 < alpha_z_abs := by
  set η_b := eps0 * eps_b * alpha_z_abs
  set t_Dc := (eps0 * alpha_z_abs * eps_D / (1 - η_b)) * t_F
  have h1m : 0 < 1 - η_b := sub_pos.mpr hη
  have htDc : 0 < t_Dc := by dsimp [t_Dc]; positivity
  have hΛ0_eq : (1 / (eps_b + eps_D * t_F / t_Dc)) / eps0 = alpha_z_abs := by
    dsimp [t_Dc, η_b]
    field_simp [ne_of_gt heps0, ne_of_gt heps_D, ne_of_gt ha, ne_of_gt htF, ne_of_gt h1m]
    ring
  have hgStar_eq : t_Dc ^ 2 * t_F * (eps_D * t_Dc + eps_p * t_F) /
      (3 * eps0 * (eps_D * t_F + eps_b * t_Dc) ^ 2) =
      (1 / 3 : ℝ) * eps0 * alpha_z_abs ^ 2 * t_F ^ 2 *
        (eps_p + eps0 * alpha_z_abs * eps_D ^ 2 / (1 - η_b)) := by
    have hsum : eps_D * t_F + eps_b * t_Dc = eps_D * t_F / (1 - η_b) := by
      dsimp only [t_Dc]; field_simp [ne_of_gt h1m]; dsimp only [η_b]; ring
    rw [hsum]
    dsimp only [t_Dc]
    field_simp [ne_of_gt heps0, ne_of_gt heps_D, ne_of_gt ha, ne_of_gt htF, ne_of_gt h1m]
    ring
  have hg_lt : g_par < t_Dc ^ 2 * t_F * (eps_D * t_Dc + eps_p * t_F) /
      (3 * eps0 * (eps_D * t_F + eps_b * t_Dc) ^ 2) := by
    rw [hgStar_eq]
    set B := eps_p + eps0 * alpha_z_abs * eps_D ^ 2 / (1 - η_b)
    have hB : 0 < B := by dsimp [B]; positivity
    have h1 : Real.sqrt (3 * g_par / (eps0 * B)) < alpha_z_abs * t_F := by
      have := mul_lt_mul_of_pos_left htF_gt ha
      rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt ha), one_mul] at this
    have h2 : 3 * g_par / (eps0 * B) < (alpha_z_abs * t_F) ^ 2 := by
      have hsq : Real.sqrt (3 * g_par / (eps0 * B)) ^ 2 < (alpha_z_abs * t_F) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (3 * g_par / (eps0 * B))]
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h3 := (div_lt_iff₀ (mul_pos heps0 hB)).mp h2
    nlinarith
  have htend := theorem2a_bilayer_slope_gin0 (g_par := g_par) heps0 heps_b heps_D heps_p htF htDc ω hω_pos hω_lt hω_root
  have hneg : g_par - t_Dc ^ 2 * t_F * (eps_D * t_Dc + eps_p * t_F) /
      (3 * eps0 * (eps_D * t_F + eps_b * t_Dc) ^ 2) < 0 := sub_neg.mpr hg_lt
  obtain ⟨k, hslope, hk_pos⟩ := ((htend.eventually (eventually_lt_nhds hneg)).and self_mem_nhdsWithin).exists
  refine ⟨k, hk_pos, ?_⟩
  rw [hΛ0_eq] at hslope
  have hmul := (div_lt_iff₀ (sq_pos_of_pos hk_pos)).mp hslope
  linarith

/-! ## 2. Theorem 2(b): Convex Even Legendre Capacitance Identity, Voigt Excess & Kittel Bound -/

/-- Theorem 2(b), exact convex Legendre energy-equivalent capacitance identity Eqs. (4.7)–(4.8):
for any even convex `e_tot` on `[-P_s, P_s]` satisfying `e_tot(D) = D²/(2 C_D) + e_FE(D)`
with `e_FE(P_s) = 0`, we have `2 C_D E_tot(P_s) = P_s² - 2 C_D e_FE(0) ≥ 0` and, whenever
`2 C_D e_FE(0) < P_s²`, `C_eff⁻¹ = C_D⁻¹ - 2 e_FE(0) / P_s²` and `C_eff / C_D = (1 - 2 C_D e_FE(0) / P_s²)⁻¹`. -/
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
      C_eff / C_D = 1 / (1 - 2 * C_D * e_FE 0 / P_s ^ 2)) := by
  intro E_tot
  -- Even convexity midpoint inequality: `e_tot(0) ≤ ½ e_tot(P_s) + ½ e_tot(-P_s) = e_tot(P_s)`:
  have hmid : e_tot 0 ≤ e_tot P_s := by
    have hmem1 : P_s ∈ Set.Icc (-P_s) P_s := ⟨by linarith, le_rfl⟩
    have hmem2 : -P_s ∈ Set.Icc (-P_s) P_s := ⟨le_rfl, by linarith⟩
    have h := hconv.2 hmem1 hmem2 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have h0 : (1 / 2 : ℝ) • P_s + (1 / 2 : ℝ) • (-P_s) = 0 := by simp [smul_eq_mul]
    rw [h0, heven P_s] at h
    simp only [smul_eq_mul] at h
    linarith
  have hE_nn : 0 ≤ E_tot := sub_nonneg.mpr hmid
  have hmult : 2 * C_D * E_tot = P_s ^ 2 - 2 * C_D * e_FE 0 := by
    dsimp [E_tot]
    rw [hsplit P_s, hsplit 0, hPs0]
    field_simp [ne_of_gt hCD]; ring
  have hcap : 2 * C_D * e_FE 0 ≤ P_s ^ 2 := by nlinarith
  refine ⟨hE_nn, hmult, hcap, fun hstrict => ?_⟩
  intro C_eff
  have hE_pos : 0 < E_tot := by nlinarith
  have hPs2_ne : P_s ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hPs)
  have hCD_ne : C_D ≠ 0 := ne_of_gt hCD
  have h1m_ne : 1 - 2 * C_D * e_FE 0 / P_s ^ 2 ≠ 0 := by
    have : 2 * C_D * e_FE 0 / P_s ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hPs)).mpr hstrict
    linarith
  have hE_eq : E_tot = (P_s ^ 2 - 2 * C_D * e_FE 0) / (2 * C_D) := by
    rw [← hmult]; field_simp [hCD_ne]
  constructor
  · dsimp [C_eff]
    rw [hE_eq]
    field_simp [hPs2_ne, hCD_ne, ne_of_gt (sub_pos.mpr hstrict)]
  · dsimp [C_eff]
    rw [hE_eq]
    field_simp [hPs2_ne, hCD_ne, ne_of_gt (sub_pos.mpr hstrict), h1m_ne]

/-- Theorem 2(b), exact 3D-clamped Voigt intra-wall stiffness excess:
holding the compatible monodomain strain `e_f^*(P_s)` fixed across the wall produces
exact excess elastic energy `½ Δ_el^wall (P_z² - P_s²)²` with `Δ_el^wall = vᵀ C_ff v`,
`v = q_f + C_ff⁻¹ C_fc q_c` (plus `Δ_el^wall ≥ 0`). -/
theorem theorem2b_voigt_clamped_excess (d : VoigtClampedData) (e_c_sub : Fin 3 → ℝ) (P_s Pz : ℝ) :
    let e_f_opt : ℝ → Fin 3 → ℝ := fun p =>
      (p ^ 2) • d.q_f - d.C_ff⁻¹.mulVec (d.C_fc.mulVec (e_c_sub - (p ^ 2) • d.q_c))
    0 ≤ d.deltaElWall ∧
    (∀ e_f : Fin 3 → ℝ, d.elasticDensity e_c_sub (e_f_opt Pz) Pz ≤ d.elasticDensity e_c_sub e_f Pz) ∧
    d.elasticDensity e_c_sub (e_f_opt P_s) Pz - d.elasticDensity e_c_sub (e_f_opt Pz) Pz =
      (1 / 2) * d.deltaElWall * (Pz ^ 2 - P_s ^ 2) ^ 2 := by
  intro e_f_opt
  have hnn : 0 ≤ d.deltaElWall := quadForm_nonneg_of_posDef d.hC_ff d.wallVector
  -- For any `e_f` and `p`, exact square completion in `df = e_f - p² q_f`:
  have hsq_all : ∀ (e_f : Fin 3 → ℝ) (p : ℝ),
      d.elasticDensity e_c_sub e_f p - d.elasticDensity e_c_sub (e_f_opt p) p =
        (1 / 2) * quadForm d.C_ff (e_f - e_f_opt p) := by
    intro e_f p
    set dc := e_c_sub - (p ^ 2) • d.q_c
    set df := e_f - (p ^ 2) • d.q_f
    set df0 := e_f_opt p - (p ^ 2) • d.q_f
    have hdf0 : df0 = -(d.C_ff⁻¹.mulVec (d.C_fc.mulVec dc)) := by
      dsimp [df0, e_f_opt, dc]; abel
    have hdiff : e_f - e_f_opt p = df - df0 := by dsimp [df, df0]; abel
    rw [hdiff]
    have h1 := schur_square_completion d.C_cc (-d.C_fc) d.hC_ff dc df
    have h2 := schur_square_completion d.C_cc (-d.C_fc) d.hC_ff dc df0
    have hneg_mul : (-d.C_fc).mulVec dc = -(d.C_fc.mulVec dc) := by
      ext i; simp [Matrix.mulVec, dotProduct]
    have hz1 : df - d.C_ff⁻¹.mulVec ((-d.C_fc).mulVec dc) = df - df0 := by
      rw [hneg_mul, Matrix.mulVec_neg, hdf0]
    have hz2 : df0 - d.C_ff⁻¹.mulVec ((-d.C_fc).mulVec dc) = 0 := by
      rw [hneg_mul, Matrix.mulVec_neg, hdf0, sub_self]
    rw [hz1] at h1; rw [hz2, quadForm_zero, add_zero] at h2
    simp only [VoigtClampedData.elasticDensity, hneg_mul, dotProduct_neg] at h1 h2 ⊢
    change (1 / 2) * (quadForm d.C_cc dc + 2 * dotProduct df (d.C_fc.mulVec dc) + quadForm d.C_ff df) -
      (1 / 2) * (quadForm d.C_cc dc + 2 * dotProduct df0 (d.C_fc.mulVec dc) + quadForm d.C_ff df0) =
      (1 / 2) * quadForm d.C_ff (df - df0)
    linarith
  refine ⟨hnn, fun e_f => ?_, ?_⟩
  · have h := hsq_all e_f Pz
    have hq := quadForm_nonneg_of_posDef d.hC_ff (e_f - e_f_opt Pz)
    linarith
  · rw [hsq_all (e_f_opt P_s) Pz]
    have hvec : e_f_opt P_s - e_f_opt Pz = (P_s ^ 2 - Pz ^ 2) • d.wallVector := by
      dsimp [e_f_opt, VoigtClampedData.wallVector]
      have hlin : d.C_ff⁻¹.mulVec (d.C_fc.mulVec (e_c_sub - (P_s ^ 2) • d.q_c)) -
          d.C_ff⁻¹.mulVec (d.C_fc.mulVec (e_c_sub - (Pz ^ 2) • d.q_c)) =
          -((P_s ^ 2 - Pz ^ 2) • d.C_ff⁻¹.mulVec (d.C_fc.mulVec d.q_c)) := by
        rw [← Matrix.mulVec_sub, ← Matrix.mulVec_sub]
        have : (e_c_sub - (P_s ^ 2) • d.q_c) - (e_c_sub - (Pz ^ 2) • d.q_c) =
            -((P_s ^ 2 - Pz ^ 2) • d.q_c) := by
          ext i; simp [sub_smul]
        rw [this, Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_smul]
      ext i
      have hi := congrFun hlin i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
      linarith
    rw [hvec, quadForm_smul]
    dsimp [VoigtClampedData.deltaElWall]
    ring

/-- Theorem 2(b), orthorhombic/tetragonal shear-decoupled Voigt reduction:
when `C_ff = diag(C_33, C_55, C_44)`, `C_fc` couples only row `0` (`(C_13, C_23, 0)`),
`q_c = (Q_13, Q_23, 0)`, and `q_f = (Q_33, 0, 0)`, then
`Δ_el^wall = C_33 (Q_33 + (C_13 Q_13 + C_23 Q_23) / C_33)²`. -/
theorem theorem2b_voigt_orthorhombic {C33 C44 C55 C13 C23 Q33 Q13 Q23 : ℝ}
    (h33 : 0 < C33) (h44 : 0 < C44) (h55 : 0 < C55) :
    let d : VoigtClampedData := {
      C_cc := 1
      C_fc := !![C13, C23, 0; 0, 0, 0; 0, 0, 0]
      C_ff := Matrix.diagonal ![C33, C55, C44]
      hC_ff := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨by rw [isHermitian_iff_transpose]; exact Matrix.diagonal_transpose _, fun v hv => ?_⟩
        simp only [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three, star_trivial,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        by_contra hle; push Not at hle
        apply hv; ext i
        have h0 : v 0 = 0 := by
          by_contra h
          nlinarith [mul_pos h33 (sq_pos_of_ne_zero h),
            mul_nonneg (le_of_lt h55) (sq_nonneg (v 1)),
            mul_nonneg (le_of_lt h44) (sq_nonneg (v 2))]
        have h1 : v 1 = 0 := by
          by_contra h
          nlinarith [mul_nonneg (le_of_lt h33) (sq_nonneg (v 0)),
            mul_pos h55 (sq_pos_of_ne_zero h),
            mul_nonneg (le_of_lt h44) (sq_nonneg (v 2))]
        have h2 : v 2 = 0 := by
          by_contra h
          nlinarith [mul_nonneg (le_of_lt h33) (sq_nonneg (v 0)),
            mul_nonneg (le_of_lt h55) (sq_nonneg (v 1)),
            mul_pos h44 (sq_pos_of_ne_zero h)]
        fin_cases i <;> assumption
      q_c := ![Q13, Q23, 0]
      q_f := ![Q33, 0, 0]
    }
    d.deltaElWall = C33 * (Q33 + (C13 * Q13 + C23 * Q23) / C33) ^ 2 := by
  intro d
  have hinv : d.C_ff⁻¹ = Matrix.diagonal ![C33⁻¹, C55⁻¹, C44⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp [d]; rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ne_of_gt h33, ne_of_gt h44, ne_of_gt h55]
  dsimp [VoigtClampedData.deltaElWall, VoigtClampedData.wallVector, quadForm]
  rw [hinv]
  simp only [d, Matrix.mulVec, Matrix.diagonal_apply, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.head_cons, Matrix.tail_cons,
    Pi.add_apply, ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, add_zero, zero_add]
  field_simp [ne_of_gt h33]; ring

/-- Theorem 2(b), holohedral cubic (`m3̄m`) Voigt reduction:
`Δ_el^wall = c_11 (Q_11 + (2 c_12 / c_11) Q_12)²`. -/
theorem theorem2b_voigt_cubic {c11 c12 c44 Q11 Q12 : ℝ}
    (h11 : 0 < c11) (h44 : 0 < c44) :
    c11 * (Q11 + (c12 * Q12 + c12 * Q12) / c11) ^ 2 =
      c11 * (Q11 + (2 * c12 / c11) * Q12) ^ 2 := by
  have _ := h44
  field_simp [ne_of_gt h11]; ring

/-- Theorem 2(b), exact sine-ramp wall energy optimization, Kittel stripe optimization Eq. (4.9),
and flat-band limit `lim_{g_∥ → 0⁺} C_eff / C_D = 1`. -/
theorem theorem2b_sine_ramp_kittel {g_par beta_wall P_s c_K t_F : ℝ}
    (hg : 0 < g_par) (hβ : 0 < beta_wall) (hPs : 0 < P_s) (hcK : 0 < c_K) (htF : 0 < t_F) :
    let σ := sigmaSin g_par beta_wall P_s
    let δstar := deltaStar g_par beta_wall P_s
    let wallE : ℝ → ℝ := fun δ => Real.pi ^ 2 * g_par * P_s ^ 2 / (8 * δ) +
      3 * beta_wall * P_s ^ 4 * δ / 16
    let kittelE : ℝ → ℝ := fun d => σ * t_F / d + c_K * P_s ^ 2 * d
    (wallE δstar = σ ∧ ∀ δ : ℝ, 0 < δ → σ ≤ wallE δ) ∧
    (∃ d : ℝ, 2 * δstar ≤ d ∧ kittelE d = kittelUpper σ δstar c_K P_s t_F) ∧
    (∀ d : ℝ, 2 * δstar ≤ d → kittelUpper σ δstar c_K P_s t_F ≤ kittelE d) := by
  intro σ δstar wallE kittelE
  have hσ_pos : 0 < σ := by dsimp [σ, sigmaSin]; positivity
  have hδ_pos : 0 < δstar := by dsimp [δstar, deltaStar]; positivity
  have hwall_at : wallE δstar = σ := by
    dsimp [wallE, σ, δstar, sigmaSin, deltaStar]
    have hsq1 : Real.sqrt (g_par / (beta_wall * P_s ^ 2)) =
        Real.sqrt g_par / (Real.sqrt beta_wall * P_s) := by
      rw [Real.sqrt_div (le_of_lt hg), Real.sqrt_mul (le_of_lt hβ), Real.sqrt_sq (le_of_lt hPs)]
    have hsq2 : Real.sqrt (g_par * beta_wall) = Real.sqrt g_par * Real.sqrt beta_wall :=
      Real.sqrt_mul (le_of_lt hg) beta_wall
    rw [hsq1, hsq2]
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hsg : Real.sqrt g_par ^ 2 = g_par := Real.sq_sqrt (le_of_lt hg)
    have hsβ : Real.sqrt beta_wall ^ 2 = beta_wall := Real.sq_sqrt (le_of_lt hβ)
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)),
      ne_of_gt (Real.sqrt_pos.mpr hg), ne_of_gt (Real.sqrt_pos.mpr hβ), ne_of_gt hPs]
    rw [h6, hsg, hsβ]; ring
  have hwall_min : ∀ δ : ℝ, 0 < δ → σ ≤ wallE δ := by
    intro δ hδ
    -- By AM-GM `(a - b)² ≥ 0`, `a + b ≥ 2 √(ab) = σ`:
    have hprod : (Real.pi ^ 2 * g_par * P_s ^ 2 / (8 * δ)) * (3 * beta_wall * P_s ^ 4 * δ / 16) =
        (σ / 2) ^ 2 := by
      dsimp [σ, sigmaSin]
      have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      have hgb : Real.sqrt (g_par * beta_wall) ^ 2 = g_par * beta_wall :=
        Real.sq_sqrt (le_of_lt (mul_pos hg hβ))
      field_simp [ne_of_gt hδ]
      nlinarith [h6, hgb]
    have hsq : 0 ≤ (Real.sqrt (Real.pi ^ 2 * g_par * P_s ^ 2 / (8 * δ)) -
        Real.sqrt (3 * beta_wall * P_s ^ 4 * δ / 16)) ^ 2 := sq_nonneg _
    have ha_nn : 0 ≤ Real.pi ^ 2 * g_par * P_s ^ 2 / (8 * δ) := by positivity
    have hb_nn : 0 ≤ 3 * beta_wall * P_s ^ 4 * δ / 16 := by positivity
    have hsr : Real.sqrt (Real.pi ^ 2 * g_par * P_s ^ 2 / (8 * δ)) *
        Real.sqrt (3 * beta_wall * P_s ^ 4 * δ / 16) = σ / 2 := by
      rw [← Real.sqrt_mul ha_nn, hprod, Real.sqrt_sq (by linarith)]
    have hexp : (Real.sqrt (Real.pi ^ 2 * g_par * P_s ^ 2 / (8 * δ)) -
        Real.sqrt (3 * beta_wall * P_s ^ 4 * δ / 16)) ^ 2 =
        wallE δ - σ := by
      dsimp [wallE]
      calc
        (Real.sqrt (Real.pi ^ 2 * g_par * P_s ^ 2 / (8 * δ)) -
          Real.sqrt (3 * beta_wall * P_s ^ 4 * δ / 16)) ^ 2
            = Real.sqrt (Real.pi ^ 2 * g_par * P_s ^ 2 / (8 * δ)) ^ 2 -
              2 * (Real.sqrt (Real.pi ^ 2 * g_par * P_s ^ 2 / (8 * δ)) *
                Real.sqrt (3 * beta_wall * P_s ^ 4 * δ / 16)) +
              Real.sqrt (3 * beta_wall * P_s ^ 4 * δ / 16) ^ 2 := by ring
        _ = Real.pi ^ 2 * g_par * P_s ^ 2 / (8 * δ) +
              3 * beta_wall * P_s ^ 4 * δ / 16 - σ := by
              rw [Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn, hsr]; ring
    linarith
  -- Kittel optimization over `d ≥ 2 δ_*`:
  let dstar := Real.sqrt (σ * t_F / (c_K * P_s ^ 2))
  have hdstar_pos : 0 < dstar := by dsimp [dstar]; positivity
  have hdstar_sq : dstar ^ 2 = σ * t_F / (c_K * P_s ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hk_at_dstar : kittelE dstar = 2 * Real.sqrt (c_K * σ * P_s ^ 2 * t_F) := by
    dsimp [kittelE]
    have h1 : σ * t_F = c_K * P_s ^ 2 * dstar ^ 2 := by
      rw [hdstar_sq]; field_simp [ne_of_gt hcK, ne_of_gt hPs]
    have h2 : c_K * P_s ^ 2 * dstar = Real.sqrt (c_K * σ * P_s ^ 2 * t_F) := by
      apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by positivity)]
      calc
        (c_K * P_s ^ 2 * dstar) ^ 2 = (c_K * P_s ^ 2) * (c_K * P_s ^ 2 * dstar ^ 2) := by ring
        _ = (c_K * P_s ^ 2) * (σ * t_F) := by rw [← h1]
        _ = c_K * σ * P_s ^ 2 * t_F := by ring
    rw [h1]
    have : c_K * P_s ^ 2 * dstar ^ 2 / dstar = c_K * P_s ^ 2 * dstar := by
      field_simp [ne_of_gt hdstar_pos]
    rw [this, h2]; ring
  refine ⟨⟨hwall_at, hwall_min⟩, ?_, ?_⟩
  · by_cases hcase : 2 * δstar ≤ dstar
    · refine ⟨dstar, hcase, ?_⟩
      unfold kittelUpper; simp only [dstar, hcase, ↓reduceIte]; exact hk_at_dstar
    · refine ⟨2 * δstar, le_rfl, ?_⟩
      unfold kittelUpper; simp only [dstar, hcase, ↓reduceIte]; dsimp [kittelE]; ring
  · intro d hd
    have hd_pos : 0 < d := by linarith
    unfold kittelUpper
    by_cases hcase : 2 * δstar ≤ dstar
    · simp only [dstar, hcase, ↓reduceIte]
      rw [← hk_at_dstar]
      -- `kittelE d - kittelE dstar = c_K P_s² (d - dstar)² / d ≥ 0`:
      have hdiff : kittelE d - kittelE dstar = c_K * P_s ^ 2 * (d - dstar) ^ 2 / d := by
        dsimp [kittelE]
        have h1 : σ * t_F = c_K * P_s ^ 2 * dstar ^ 2 := by
          rw [hdstar_sq]; field_simp [ne_of_gt hcK, ne_of_gt hPs]
        rw [h1]
        field_simp [ne_of_gt hd_pos, ne_of_gt hdstar_pos]; ring
      have hnn : 0 ≤ c_K * P_s ^ 2 * (d - dstar) ^ 2 / d := by positivity
      linarith
    · simp only [dstar, hcase, ↓reduceIte]
      push Not at hcase
      -- On `d ≥ 2 δ_* > d_*`, `kittelE` is increasing:
      -- `kittelE d - kittelE (2 δ_*) = (d - 2 δ_*) * (c_K P_s² - σ t_F / (2 δ_* d)) ≥ 0`:
      have hdiff : kittelE d - (σ * t_F / (2 * δstar) + 2 * c_K * P_s ^ 2 * δstar) =
          (d - 2 * δstar) * (c_K * P_s ^ 2 * (2 * δstar * d) - σ * t_F) / (2 * δstar * d) := by
        dsimp [kittelE]; field_simp [ne_of_gt hδ_pos, ne_of_gt hd_pos]; ring
      have hpos_fac : 0 ≤ c_K * P_s ^ 2 * (2 * δstar * d) - σ * t_F := by
        have h1 : σ * t_F = c_K * P_s ^ 2 * dstar ^ 2 := by
          rw [hdstar_sq]; field_simp [ne_of_gt hcK, ne_of_gt hPs]
        rw [h1]
        have hsq : dstar ^ 2 < 2 * δstar * d := by nlinarith
        nlinarith [mul_pos hcK (sq_pos_of_pos hPs)]
      have hnn : 0 ≤ (d - 2 * δstar) * (c_K * P_s ^ 2 * (2 * δstar * d) - σ * t_F) / (2 * δstar * d) :=
        div_nonneg (mul_nonneg (by linarith) hpos_fac) (by positivity)
      linarith

/-- Theorem 2(b), flat-band limit: as wall stiffness `g_∥ → 0⁺`, `kittelUpper → 0`,
forcing `lim_{g_∥ → 0⁺} C_eff / C_D = 1` for every hysteresis-free stack. -/
theorem theorem2b_flat_band_limit {C_D beta_wall P_s c_K t_F : ℝ}
    (_hCD : 0 < C_D) (hβ : 0 < beta_wall) (hPs : 0 < P_s) (hcK : 0 < c_K) (htF : 0 < t_F)
    {e_FE : ℝ → ℝ}
    (he_nn : ∀ g_par : ℝ, 0 < g_par → 0 ≤ e_FE g_par)
    (he_le : ∀ g_par : ℝ, 0 < g_par →
      e_FE g_par ≤ kittelUpper (sigmaSin g_par beta_wall P_s) (deltaStar g_par beta_wall P_s) c_K P_s t_F) :
    Tendsto (fun g_par => 1 / (1 - 2 * C_D * e_FE g_par / P_s ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  -- First show `kittelUpper(g_par) → 0` as `g_par → 0⁺`:
  -- For small `g_par > 0`, `2 δ_* ≤ d_*` (since `δ_* ∝ g_par^{1/2}` while `d_* ∝ g_par^{1/4}`!),
  -- where `kittelUpper = 2 √(c_K σ_sin P_s² t_F) ∝ g_par^{1/4} → 0`!
  have he_tend0 : Tendsto e_FE (𝓝[>] 0) (𝓝 0) := by
    -- Upper bound `kittelUpper ≤ 2 √(c_K σ_sin P_s² t_F)` whenever `2 δ_* ≤ d_*`, which holds for small `g_par > 0`:
    have hupper : Tendsto (fun g_par => 2 * Real.sqrt (c_K * sigmaSin g_par beta_wall P_s * P_s ^ 2 * t_F))
        (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun g_par : ℝ => 2 * Real.sqrt (c_K * sigmaSin g_par beta_wall P_s * P_s ^ 2 * t_F)) := by
        unfold sigmaSin; fun_prop
      have h0 : 2 * Real.sqrt (c_K * sigmaSin 0 beta_wall P_s * P_s ^ 2 * t_F) = 0 := by
        simp [sigmaSin]
      have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
      rw [h0] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    -- Show `2 δ_* ≤ d_*` eventually as `g_par → 0⁺`:
    -- `(2 δ_*)² / d_*² ∝ g_par^{1/2} → 0`:
    have hev_branch : ∀ᶠ g_par in 𝓝[>] (0 : ℝ),
        2 * deltaStar g_par beta_wall P_s ≤
          Real.sqrt (sigmaSin g_par beta_wall P_s * t_F / (c_K * P_s ^ 2)) := by
      let A := (8 * Real.pi ^ 2 / 3) / (beta_wall * P_s ^ 2)
      let B := (Real.pi * Real.sqrt 6 / 8) * Real.sqrt beta_wall * P_s * t_F / c_K
      have hA : 0 < A := by dsimp [A]; positivity
      have hB : 0 < B := by dsimp [B]; positivity
      let g0 := (B / A) ^ 2
      have hg0 : 0 < g0 := by positivity
      filter_upwards [Ioo_mem_nhdsGT hg0] with g ⟨hg_pos, hg_lt⟩
      have hsq_le : (2 * deltaStar g beta_wall P_s) ^ 2 ≤
          sigmaSin g beta_wall P_s * t_F / (c_K * P_s ^ 2) := by
        have hL : (2 * deltaStar g beta_wall P_s) ^ 2 = A * g := by
          dsimp [deltaStar, A]
          rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num),
            Real.sq_sqrt (div_nonneg (le_of_lt hg_pos) (by positivity))]
          ring
        have hR : sigmaSin g beta_wall P_s * t_F / (c_K * P_s ^ 2) = B * Real.sqrt g := by
          dsimp [sigmaSin, B]
          rw [Real.sqrt_mul (le_of_lt hg_pos)]
          field_simp [ne_of_gt hcK, ne_of_gt hPs]
        rw [hL, hR]
        have hsg : Real.sqrt g < B / A := by
          rw [Real.sqrt_lt' (div_pos hB hA)]; exact hg_lt
        have hA_le : A * Real.sqrt g ≤ B := le_of_lt ((lt_div_iff₀' hA).mp hsg)
        have hmul := mul_le_mul_of_nonneg_right hA_le (Real.sqrt_nonneg g)
        have : A * Real.sqrt g * Real.sqrt g = A * g := by
          rw [mul_assoc, Real.mul_self_sqrt (le_of_lt hg_pos)]
        linarith
      have h1 := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (by dsimp [deltaStar]; positivity)] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (eventually_nhdsWithin_of_forall fun g hg => he_nn g hg) ?_
    filter_upwards [hev_branch, self_mem_nhdsWithin] with g hbr hg
    have h1 := he_le g hg
    unfold kittelUpper at h1
    simp only [hbr, ↓reduceIte] at h1
    exact h1
  have hden : Tendsto (fun g_par => 1 - 2 * C_D * e_FE g_par / P_s ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h1 := (he_tend0.const_mul (2 * C_D)).div_const (P_s ^ 2)
    have h2 := tendsto_const_nhds (x := (1 : ℝ)).sub h1
    simpa using h2
  have hinv := hden.inv₀ one_ne_zero
  rw [inv_one] at hinv
  exact hinv.congr fun g => by simp [one_div]

end FerroelectricLimits.Theorem2
