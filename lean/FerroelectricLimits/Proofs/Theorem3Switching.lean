-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FerroelectricLimits.Defs
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Proofs of Theorem 3 (Diffuse-`H¹` 3D Landauer `E⁻⁵/²` Lower Bound, Thin-Film `h E⁻¹` Lower Bound, and 3D AFE Protection)
and Theorem 5(d)(iii) Mechanical-Writing Barriers

Complete Lean 4 (`v4.37.1`) proofs of Theorem 3(a), 3(b), 3(c), and the sharp-interface and
diffuse-`H¹` bulk & thin-film mechanical-writing barrier bounds of Theorem 5(d)(iii)(A)–(B).

All proofs are complete and use only standard Lean foundations.
-/

@[expose] public section

namespace FerroelectricLimits.Theorem3

open scoped BigOperators Topology
open Filter

/-! ## 1. Positivity of Explicit Constants `κ₁`, `c₀`, `K₁`, `c_{3D}^sharp` -/

lemma kappa1Const_pos : 0 < kappa1Const := by
  unfold kappa1Const
  have h1 : Real.exp (-1 : ℝ) < 1 := by
    rw [Real.exp_lt_one_iff]; norm_num
  have hden : 0 < 2 * (1 - Real.exp (-1 : ℝ)) := by linarith
  exact div_pos (Real.sqrt_pos.mpr Real.pi_pos) hden

lemma c0Const_pos : 0 < c0Const := by
  unfold c0Const
  have hk := kappa1Const_pos
  have hpi := Real.pi_pos
  positivity

lemma K1Const_pos : 0 < K1Const := by
  unfold K1Const
  have hc0 := c0Const_pos
  positivity

lemma c3DSharpConst_pos : 0 < c3DSharpConst := by
  unfold c3DSharpConst
  have hK1 := K1Const_pos
  positivity

/-! ## 2. Theorem 3(a): Master Anisotropic Fourier–BV–`H⁻¹` Interpolation & Barriers -/

/-- Theorem 3(a), Eq. (5.1) / `eq:thm3_interp`:
from the 3-region Fourier/BV/Plancherel split (`EXT-04` + `EXT-06`), optimizing over
`(R, S) ∈ (0, ∞)²` yields the exact-constant interpolation inequality
`c₀ (M₂ - ρ D_ρ)_+⁹ ≤ Per_⊥⁶ D_ρ M₁⁴` with `c₀ = 2¹² π⁴ / (3¹² κ₁⁶)`. -/
theorem theorem3a_fourier_bv_interp {M1 M2 Per D_rho rho : ℝ}
    (hM1 : 0 ≤ M1) (_hM2 : 0 ≤ M2) (hPer : 0 ≤ Per) (hD : 0 ≤ D_rho) (_hrho : 0 < rho)
    (hsplit : ∀ R S : ℝ, 0 < R → 0 < S →
      M2 ≤ (kappa1Const * Per) / R + (rho + R ^ 2 / S ^ 2) * D_rho +
        (R ^ 2 * S / (4 * Real.pi ^ 2)) * M1 ^ 2) :
    c0Const * (max (M2 - rho * D_rho) 0) ^ 9 ≤ Per ^ 6 * D_rho * M1 ^ 4 := by
  have hk1 : 0 < kappa1Const := kappa1Const_pos
  have hpi2 : 0 < 4 * Real.pi ^ 2 := by positivity
  -- Handle `M2 - rho * D_rho ≤ 0`:
  by_cases hle0 : M2 - rho * D_rho ≤ 0
  · rw [max_eq_right hle0]; norm_num; positivity
  push Not at hle0
  rw [max_eq_left (le_of_lt hle0)]
  -- Show `Per > 0`, `D_rho > 0`, `M1 > 0` by degenerate-limit contradiction:
  have hPer_pos : 0 < Per := by
    by_contra h0; push Not at h0
    have hP0 : Per = 0 := le_antisymm h0 hPer
    -- Take `S = 1` and small `R > 0`:
    have hbound : ∀ R : ℝ, 0 < R → M2 - rho * D_rho ≤ R ^ 2 * (D_rho + M1 ^ 2 / (4 * Real.pi ^ 2)) := by
      intro R hR
      have h := hsplit R 1 hR one_pos
      rw [hP0, mul_zero, zero_div, zero_add] at h
      have : (rho + R ^ 2 / 1 ^ 2) * D_rho + R ^ 2 * 1 / (4 * Real.pi ^ 2) * M1 ^ 2 =
          rho * D_rho + R ^ 2 * (D_rho + M1 ^ 2 / (4 * Real.pi ^ 2)) := by ring
      linarith
    let C := D_rho + M1 ^ 2 / (4 * Real.pi ^ 2) + 1
    have hC : 0 < C := by positivity
    let R := Real.sqrt ((M2 - rho * D_rho) / (2 * C))
    have hR : 0 < R := Real.sqrt_pos.mpr (div_pos hle0 (by linarith))
    have hR2 : R ^ 2 = (M2 - rho * D_rho) / (2 * C) := Real.sq_sqrt (le_of_lt (div_pos hle0 (by linarith)))
    have h1 := hbound R hR
    rw [hR2] at h1
    have h2 : (M2 - rho * D_rho) / (2 * C) * (D_rho + M1 ^ 2 / (4 * Real.pi ^ 2)) < M2 - rho * D_rho := by
      have : D_rho + M1 ^ 2 / (4 * Real.pi ^ 2) < 2 * C := by dsimp [C]; linarith
      have := mul_lt_mul_of_pos_left this (div_pos hle0 (by linarith : 0 < 2 * C))
      have hcalc : (M2 - rho * D_rho) / (2 * C) * (2 * C) = M2 - rho * D_rho := by
        field_simp [ne_of_gt hC]
      linarith
    linarith
  have hD_pos : 0 < D_rho := by
    by_contra h0; push Not at h0
    have hD0 : D_rho = 0 := le_antisymm h0 hD
    -- Take `R = 2 * kappa1 * Per / (M2 - rho * D_rho) + 1`, then small `S > 0`:
    let R := 3 * kappa1Const * Per / (M2 - rho * D_rho)
    have hR : 0 < R := by positivity
    let C := R ^ 2 * M1 ^ 2 / (4 * Real.pi ^ 2) + 1
    have hC : 0 < C := by positivity
    let S := (M2 - rho * D_rho) / (3 * C)
    have hS : 0 < S := div_pos hle0 (by linarith)
    have h := hsplit R S hR hS
    rw [hD0, mul_zero, add_zero] at h
    have ht1 : kappa1Const * Per / R = (M2 - rho * D_rho) / 3 := by
      dsimp [R]; field_simp [ne_of_gt hle0, ne_of_gt hk1, ne_of_gt hPer_pos]
    have ht2 : R ^ 2 * S / (4 * Real.pi ^ 2) * M1 ^ 2 < (M2 - rho * D_rho) / 3 := by
      have h1 : R ^ 2 * S / (4 * Real.pi ^ 2) * M1 ^ 2 = S * (R ^ 2 * M1 ^ 2 / (4 * Real.pi ^ 2)) := by ring
      rw [h1]
      have hlt : R ^ 2 * M1 ^ 2 / (4 * Real.pi ^ 2) < C := by dsimp [C]; linarith
      have := mul_lt_mul_of_pos_left hlt hS
      have hSC : S * C = (M2 - rho * D_rho) / 3 := by dsimp [S]; field_simp [ne_of_gt hC]
      linarith
    rw [hD0, mul_zero, sub_zero] at hle0 ht1 ht2
    linarith
  have hM1_pos : 0 < M1 := by
    by_contra h0; push Not at h0
    have hM10 : M1 = 0 := le_antisymm h0 hM1
    let R := 3 * kappa1Const * Per / (M2 - rho * D_rho)
    have hR : 0 < R := by positivity
    let S := Real.sqrt (3 * R ^ 2 * D_rho / (M2 - rho * D_rho))
    have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
    have hS2 : S ^ 2 = 3 * R ^ 2 * D_rho / (M2 - rho * D_rho) := Real.sq_sqrt (by positivity)
    have h := hsplit R S hR hS
    rw [hM10] at h
    have ht1 : kappa1Const * Per / R = (M2 - rho * D_rho) / 3 := by
      dsimp [R]; field_simp [ne_of_gt hle0, ne_of_gt hk1, ne_of_gt hPer_pos]
    have ht2 : R ^ 2 / S ^ 2 * D_rho = (M2 - rho * D_rho) / 3 := by
      rw [hS2]; field_simp [ne_of_gt hle0, ne_of_gt hR, ne_of_gt hD_pos]
    have hexp : (rho + R ^ 2 / S ^ 2) * D_rho + R ^ 2 * S / (4 * Real.pi ^ 2) * 0 ^ 2 =
        rho * D_rho + R ^ 2 / S ^ 2 * D_rho := by ring
    linarith
  -- Now `A = κ₁ Per > 0`, `B = D_rho > 0`, `C = M₁² / (4 π²) > 0`:
  set A := kappa1Const * Per
  set B := D_rho
  set C := M1 ^ 2 / (4 * Real.pi ^ 2)
  have hA : 0 < A := mul_pos hk1 hPer_pos
  have hB : 0 < B := hD_pos
  have hC : 0 < C := by dsimp [C]; positivity
  -- Evaluate at `S_* = (2 B / C)^(1/3)` and `R_* = 2^(-1/9) 3^(-1/3) A^(1/3) B^(-1/9) C^(-2/9)`:
  let Sstar : ℝ := (2 * B / C) ^ ((1 : ℝ) / 3)
  let Rstar : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 9) * (3 : ℝ) ^ (-(1 : ℝ) / 3) *
    A ^ ((1 : ℝ) / 3) * B ^ (-(1 : ℝ) / 9) * C ^ (-(2 : ℝ) / 9)
  have hSstar : 0 < Sstar := by dsimp [Sstar]; positivity
  have hRstar : 0 < Rstar := by dsimp [Rstar]; positivity
  have hopt := hsplit Rstar Sstar hRstar hSstar
  -- Rewrite the 3 terms as `(6, 1, 2) * (1/2) * (2^(-1/9) * 3^(1/3) * A^(2/3) * B^(1/9) * C^(2/9))`:
  -- Total = `(3^(4/3) / 2^(8/9)) * A^(2/3) * B^(1/9) * C^(2/9)`:
  let T := (3 : ℝ) ^ ((4 : ℝ) / 3) / (2 : ℝ) ^ ((8 : ℝ) / 9) *
    A ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 9) * C ^ ((2 : ℝ) / 9)
  have hT_pos : 0 < T := by dsimp [T]; positivity
  -- Check each term via 9th powers or `rpow` rules:
  -- Even cleaner: prove `A / Rstar = (2/3) * T`, `(Rstar^2 / Sstar^2) * B = (1/9) * T`,
  -- and `Rstar^2 * Sstar * C = (2/9) * T` by taking 9th powers (since both sides > 0)!
  have hpow9_eq : ∀ {x y : ℝ}, 0 < x → 0 < y → x ^ 9 = y ^ 9 → x = y := by
    intro x y hx hy h9
    exact (pow_left_inj₀ (le_of_lt hx) (le_of_lt hy) (by norm_num : 9 ≠ 0)).mp h9
  have hS3 : Sstar ^ 3 = 2 * B / C := by
    dsimp [Sstar]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hR9 : Rstar ^ 9 = A ^ 3 / (2 * 27 * B * C ^ 2) := by
    have hp : ∀ {u : ℝ} (hu : 0 < u) (q : ℝ), (u ^ q) ^ (9 : ℕ) = u ^ (q * 9) := fun hu q => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hu)]; norm_num
    have h1 : Rstar ^ 9 =
        (2 : ℝ) ^ ((-(1 : ℝ) / 9) * 9) * (3 : ℝ) ^ ((-(1 : ℝ) / 3) * 9) *
        A ^ (((1 : ℝ) / 3) * 9) * B ^ ((-(1 : ℝ) / 9) * 9) * C ^ ((-(2 : ℝ) / 9) * 9) := by
      dsimp [Rstar]
      simp only [mul_pow, hp (by norm_num : (0 : ℝ) < 2), hp (by norm_num : (0 : ℝ) < 3),
        hp hA, hp hB, hp hC]
    rw [h1]
    have e1 : (-(1 : ℝ) / 9) * 9 = -1 := by norm_num
    have e2 : (-(1 : ℝ) / 3) * 9 = -3 := by norm_num
    have e3 : ((1 : ℝ) / 3) * 9 = 3 := by norm_num
    have e4 : (-(2 : ℝ) / 9) * 9 = -2 := by norm_num
    rw [e1, e2, e3, e4, Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
      Real.rpow_neg (le_of_lt hB), Real.rpow_neg (le_of_lt hC)]
    norm_num
    field_simp [ne_of_gt hB, ne_of_gt hC]
  have hT9 : T ^ 9 = (3 : ℝ) ^ 12 / (2 : ℝ) ^ 8 * A ^ 6 * B * C ^ 2 := by
    have hp : ∀ {u : ℝ} (hu : 0 < u) (q : ℝ), (u ^ q) ^ (9 : ℕ) = u ^ (q * 9) := fun hu q => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hu)]; norm_num
    have h1 : T ^ 9 =
        (3 : ℝ) ^ (((4 : ℝ) / 3) * 9) / (2 : ℝ) ^ (((8 : ℝ) / 9) * 9) *
        A ^ (((2 : ℝ) / 3) * 9) * B ^ (((1 : ℝ) / 9) * 9) * C ^ (((2 : ℝ) / 9) * 9) := by
      dsimp [T]
      simp only [mul_pow, div_pow, hp (by norm_num : (0 : ℝ) < 3), hp (by norm_num : (0 : ℝ) < 2),
        hp hA, hp hB, hp hC]
    rw [h1]; norm_num
  have ht1 : A / Rstar = (2 / 3) * T := by
    apply hpow9_eq (div_pos hA hRstar) (by positivity)
    rw [div_pow, mul_pow (2 / 3 : ℝ) T, hR9, hT9]
    field_simp [ne_of_gt hA, ne_of_gt hB, ne_of_gt hC]; ring
  have ht2 : Rstar ^ 2 / Sstar ^ 2 * B = (1 / 9) * T := by
    apply hpow9_eq (by positivity) (by positivity)
    have hL : (Rstar ^ 2 / Sstar ^ 2 * B) ^ 9 = (Rstar ^ 9) ^ 2 / (Sstar ^ 3) ^ 6 * B ^ 9 := by ring
    rw [hL, mul_pow (1 / 9 : ℝ) T, hR9, hS3, hT9]
    field_simp [ne_of_gt hA, ne_of_gt hB, ne_of_gt hC]; ring
  have ht3 : Rstar ^ 2 * Sstar * C = (2 / 9) * T := by
    apply hpow9_eq (by positivity) (by positivity)
    have hL : (Rstar ^ 2 * Sstar * C) ^ 9 = (Rstar ^ 9) ^ 2 * (Sstar ^ 3) ^ 3 * C ^ 9 := by ring
    rw [hL, mul_pow (2 / 9 : ℝ) T, hR9, hS3, hT9]
    field_simp [ne_of_gt hA, ne_of_gt hB, ne_of_gt hC]; ring
  have hleT : M2 - rho * D_rho ≤ T := by
    have hrew : (rho + Rstar ^ 2 / Sstar ^ 2) * D_rho + Rstar ^ 2 * Sstar / (4 * Real.pi ^ 2) * M1 ^ 2 =
        rho * D_rho + Rstar ^ 2 / Sstar ^ 2 * B + Rstar ^ 2 * Sstar * C := by
      dsimp [B, C]; ring
    have hopt' : M2 ≤ A / Rstar + (rho * D_rho + Rstar ^ 2 / Sstar ^ 2 * B + Rstar ^ 2 * Sstar * C) := by
      linarith [hopt, hrew]
    rw [ht1, ht2, ht3] at hopt'
    linarith
  have hpow9_le : (M2 - rho * D_rho) ^ 9 ≤ T ^ 9 :=
    pow_le_pow_left₀ (le_of_lt hle0) hleT 9
  -- Finally `c0Const * T^9 = Per^6 * D_rho * M1^4`:
  have hc0T9 : c0Const * T ^ 9 = Per ^ 6 * D_rho * M1 ^ 4 := by
    rw [hT9]
    unfold c0Const
    dsimp [A, B, C]
    field_simp [ne_of_gt hk1, ne_of_gt Real.pi_pos]
    ring
  have hmul := mul_le_mul_of_nonneg_left hpow9_le (le_of_lt c0Const_pos)
  linarith

/-- Theorem 3(a), Eq. (5.2) / `eq:thm3_Etot`:
weighted AM–GM `(6/7, 1/7)` turns Eq. (5.1) into
`M₂ ≤ (ρ / κ_eff) E_tot + K₁ (M₁^{4/9} / (σ_eff^{2/3} κ_eff^{1/9})) E_tot^{7/9}`. -/
theorem theorem3a_Etot_bound {M1 M2 Per D_rho rho σ_eff κ_eff : ℝ}
    (hM1 : 0 ≤ M1) (hPer : 0 ≤ Per) (hD : 0 ≤ D_rho) (hrho : 0 < rho)
    (hσ : 0 < σ_eff) (hκ : 0 < κ_eff)
    (hinterp : c0Const * (max (M2 - rho * D_rho) 0) ^ 9 ≤ Per ^ 6 * D_rho * M1 ^ 4) :
    let E_tot := σ_eff * Per + κ_eff * D_rho
    M2 ≤ (rho / κ_eff) * E_tot +
      K1Const * (M1 ^ ((4 : ℝ) / 9) / (σ_eff ^ ((2 : ℝ) / 3) * κ_eff ^ ((1 : ℝ) / 9))) *
        E_tot ^ ((7 : ℝ) / 9) := by
  intro E_tot
  have hEtot_nn : 0 ≤ E_tot := by dsimp [E_tot]; positivity
  -- First, `rho * D_rho ≤ (rho / κ_eff) * E_tot`:
  have hrhoD : rho * D_rho ≤ (rho / κ_eff) * E_tot := by
    dsimp [E_tot]
    have h1 : κ_eff * D_rho ≤ σ_eff * Per + κ_eff * D_rho := by linarith [mul_nonneg (le_of_lt hσ) hPer]
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (le_of_lt hrho) (le_of_lt hκ))
    have h3 : rho / κ_eff * (κ_eff * D_rho) = rho * D_rho := by field_simp [ne_of_gt hκ]
    linarith
  by_cases hle0 : M2 - rho * D_rho ≤ 0
  · have h2 : 0 ≤ K1Const * (M1 ^ ((4 : ℝ) / 9) / (σ_eff ^ ((2 : ℝ) / 3) * κ_eff ^ ((1 : ℝ) / 9))) *
        E_tot ^ ((7 : ℝ) / 9) := by
      have hK1 := K1Const_pos
      positivity
    linarith
  push Not at hle0
  -- Weighted AM–GM: `(σ_eff Per / 6)^6 * (κ_eff D_rho)^1 ≤ ((6*(σ_eff Per / 6) + κ_eff D_rho) / 7)^7 = (E_tot / 7)^7`!
  have hAMGM : (σ_eff * Per) ^ 6 * (κ_eff * D_rho) ≤ (6 : ℝ) ^ 6 / (7 : ℝ) ^ 7 * E_tot ^ 7 := by
    have h := Real.geom_mean_le_arith_mean2_weighted
      (show (0 : ℝ) ≤ 6 / 7 by norm_num) (show (0 : ℝ) ≤ 1 / 7 by norm_num)
      (show 0 ≤ σ_eff * Per / 6 by positivity) (show 0 ≤ κ_eff * D_rho by positivity)
      (by norm_num)
    have hrhs : (6 / 7 : ℝ) * (σ_eff * Per / 6) + (1 / 7 : ℝ) * (κ_eff * D_rho) = E_tot / 7 := by
      dsimp [E_tot]; ring
    rw [hrhs] at h
    have h7 := pow_le_pow_left₀ (by positivity) h 7
    have hp7 : ∀ {u : ℝ} (hu : 0 ≤ u) (q : ℝ), (u ^ q) ^ (7 : ℕ) = u ^ (q * 7) := fun hu q => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
    rw [mul_pow, hp7 (by positivity), hp7 (by positivity)] at h7
    norm_num at h7
    rw [div_pow, div_pow] at h7
    have hmul := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ 6 ^ 6 by norm_num)
    have hL : (6 : ℝ) ^ 6 * ((σ_eff * Per) ^ 6 / 6 ^ 6 * (κ_eff * D_rho)) = (σ_eff * Per) ^ 6 * (κ_eff * D_rho) := by
      field_simp
    have hR : (6 : ℝ) ^ 6 * (E_tot ^ 7 / 7 ^ 7) = (6 : ℝ) ^ 6 / 7 ^ 7 * E_tot ^ 7 := by ring
    linarith
  -- Multiply by `M1^4` and compare 9th powers:
  let R := K1Const * (M1 ^ ((4 : ℝ) / 9) / (σ_eff ^ ((2 : ℝ) / 3) * κ_eff ^ ((1 : ℝ) / 9))) *
    E_tot ^ ((7 : ℝ) / 9)
  have hR_nn : 0 ≤ R := by have := K1Const_pos; dsimp [R]; positivity
  have hpow9 : (M2 - rho * D_rho) ^ 9 ≤ R ^ 9 := by
    have hR9 : R ^ 9 = c0Const⁻¹ * ((6 : ℝ) ^ 6 / (7 : ℝ) ^ 7) *
        (M1 ^ 4 / (σ_eff ^ 6 * κ_eff)) * E_tot ^ 7 := by
      have hp : ∀ {u : ℝ} (hu : 0 ≤ u) (q : ℝ), (u ^ q) ^ (9 : ℕ) = u ^ (q * 9) := fun hu q => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
      have h1 : R ^ 9 =
          (c0Const ^ ((-(1 : ℝ) / 9) * 9) * (6 : ℝ) ^ (((2 : ℝ) / 3) * 9) / (7 : ℝ) ^ (((7 : ℝ) / 9) * 9)) *
          (M1 ^ (((4 : ℝ) / 9) * 9) / (σ_eff ^ (((2 : ℝ) / 3) * 9) * κ_eff ^ (((1 : ℝ) / 9) * 9))) *
          E_tot ^ (((7 : ℝ) / 9) * 9) := by
        dsimp [R, K1Const]
        simp only [mul_pow, div_pow]
        rw [hp (le_of_lt c0Const_pos) (-(1 : ℝ) / 9), hp (by norm_num : (0 : ℝ) ≤ 6) ((2 : ℝ) / 3),
          hp (by norm_num : (0 : ℝ) ≤ 7) ((7 : ℝ) / 9), hp hM1 ((4 : ℝ) / 9),
          hp (le_of_lt hσ) ((2 : ℝ) / 3), hp (le_of_lt hκ) ((1 : ℝ) / 9), hp hEtot_nn ((7 : ℝ) / 9)]
      rw [h1]
      have e1 : (-(1 : ℝ) / 9) * 9 = -1 := by norm_num
      have e2 : ((2 : ℝ) / 3) * 9 = 6 := by norm_num
      have e3 : ((7 : ℝ) / 9) * 9 = 7 := by norm_num
      have e4 : ((4 : ℝ) / 9) * 9 = 4 := by norm_num
      have e5 : ((1 : ℝ) / 9) * 9 = 1 := by norm_num
      rw [e1, e2, e3, e4, e5, Real.rpow_neg (le_of_lt c0Const_pos), Real.rpow_one,
        Real.rpow_one]
      norm_cast
      ring
    rw [hR9]
    have hint : c0Const * (M2 - rho * D_rho) ^ 9 ≤ Per ^ 6 * D_rho * M1 ^ 4 := by
      rwa [max_eq_left (le_of_lt hle0)] at hinterp
    have hPerD : Per ^ 6 * D_rho ≤ (6 : ℝ) ^ 6 / (7 : ℝ) ^ 7 * E_tot ^ 7 / (σ_eff ^ 6 * κ_eff) := by
      rw [le_div_iff₀ (by positivity)]
      have hL : Per ^ 6 * D_rho * (σ_eff ^ 6 * κ_eff) = (σ_eff * Per) ^ 6 * (κ_eff * D_rho) := by ring
      linarith
    have h1 : Per ^ 6 * D_rho * M1 ^ 4 ≤
        (6 : ℝ) ^ 6 / (7 : ℝ) ^ 7 * (M1 ^ 4 / (σ_eff ^ 6 * κ_eff)) * E_tot ^ 7 := by
      have := mul_le_mul_of_nonneg_right hPerD (pow_nonneg hM1 4)
      linarith [show (6 : ℝ) ^ 6 / (7 : ℝ) ^ 7 * E_tot ^ 7 / (σ_eff ^ 6 * κ_eff) * M1 ^ 4 =
        (6 : ℝ) ^ 6 / (7 : ℝ) ^ 7 * (M1 ^ 4 / (σ_eff ^ 6 * κ_eff)) * E_tot ^ 7 by ring]
    have h2 : (M2 - rho * D_rho) ^ 9 ≤ c0Const⁻¹ * (Per ^ 6 * D_rho * M1 ^ 4) := by
      have := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (le_of_lt c0Const_pos))
      rwa [inv_mul_cancel_left₀ (ne_of_gt c0Const_pos)] at this
    have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt c0Const_pos))
    linarith [show c0Const⁻¹ * ((6 : ℝ) ^ 6 / (7 : ℝ) ^ 7 * (M1 ^ 4 / (σ_eff ^ 6 * κ_eff)) * E_tot ^ 7) =
      c0Const⁻¹ * ((6 : ℝ) ^ 6 / (7 : ℝ) ^ 7) * (M1 ^ 4 / (σ_eff ^ 6 * κ_eff)) * E_tot ^ 7 by ring]
  have hleR : M2 - rho * D_rho ≤ R :=
    le_of_pow_le_pow_left₀ (by norm_num : 9 ≠ 0) hR_nn hpow9
  linarith

/-- Reusable diffuse-`H¹` level-crossing 3D barrier lemma:
proves Theorem 3(a) Eq. (5.5) (`eq:thm3_diffuse`) and Theorem 5(d)(iii)(B) diffuse-`H¹` bulk
mechanical-writing barrier (splitting at `E_pos ≶ 2 Δf v` with `γ₂ = 2 Δf ρ / κ_eff < 1`). -/
theorem bulk_level_crossing_barrier {Δf γ1 γ2 σ_eff κ_eff rho : ℝ}
    (hΔf : 0 < Δf) (hγ1 : 0 < γ1) (hγ2_lt : γ2 < 1)
    (hσ : 0 < σ_eff) (hκ : 0 < κ_eff) (hrho : 0 < rho)
    (hγ2_eq : 2 * Δf * (rho / κ_eff) = γ2)
    {v M1 E_pos ΔF : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Set.Icc 0 1))
    (_hv_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ v t)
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
    (v 0 ≤ vstar → vstar ≤ v 1 → ∃ t ∈ Set.Icc (0 : ℝ) 1, barrier ≤ ΔF t) := by
  intro A_diff vstar barrier
  have h1mg : 0 < 1 - γ2 := sub_pos.mpr hγ2_lt
  have hK1 := K1Const_pos
  have hA_pos : 0 < A_diff := by dsimp [A_diff]; positivity
  have hvstar_pos : 0 < vstar := by dsimp [vstar]; positivity
  -- Core pointwise estimate for any `t` with `0 < v t`:
  -- either `E_pos t ≥ 2 Δf v t` (so `ΔF t ≥ Δf v t`),
  -- or `E_pos t ≥ A_diff * (v t)^(5/7)` (so `ΔF t ≥ A_diff * (v t)^(5/7) - Δf * v t`)!
  have hcore : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < v t →
      Δf * v t ≤ ΔF t ∨ A_diff * (v t) ^ ((5 : ℝ) / 7) - Δf * v t ≤ ΔF t := by
    intro t ht hv_pos
    by_cases hEbig : 2 * Δf * v t ≤ E_pos t
    · left; linarith [hΔF_ge t ht]
    · right
      push Not at hEbig
      have hM1_le := hM1_bound t ht hEbig
      have hrho_le : (rho / κ_eff) * E_pos t ≤ γ2 * v t := by
        have h1 := mul_le_mul_of_nonneg_left (le_of_lt hEbig) (div_nonneg (le_of_lt hrho) (le_of_lt hκ))
        have hrew : rho / κ_eff * (2 * Δf * v t) = (2 * Δf * (rho / κ_eff)) * v t := by ring
        rw [hγ2_eq] at hrew
        linarith
      have hint := hinterp t ht
      have h1mgv : (1 - γ2) * v t ≤
          K1Const * ((γ1 * v t) ^ ((4 : ℝ) / 9) / (σ_eff ^ ((2 : ℝ) / 3) * κ_eff ^ ((1 : ℝ) / 9))) *
            E_pos t ^ ((7 : ℝ) / 9) := by
        have hM1_pow : M1 t ^ ((4 : ℝ) / 9) ≤ (γ1 * v t) ^ ((4 : ℝ) / 9) :=
          Real.rpow_le_rpow (hM1_nn t ht) hM1_le (by norm_num)
        have hden_nn : 0 ≤ σ_eff ^ ((2 : ℝ) / 3) * κ_eff ^ ((1 : ℝ) / 9) := by positivity
        have hdiv_le : M1 t ^ ((4 : ℝ) / 9) / (σ_eff ^ ((2 : ℝ) / 3) * κ_eff ^ ((1 : ℝ) / 9)) ≤
            (γ1 * v t) ^ ((4 : ℝ) / 9) / (σ_eff ^ ((2 : ℝ) / 3) * κ_eff ^ ((1 : ℝ) / 9)) :=
          div_le_div_of_nonneg_right hM1_pow hden_nn
        have hmul1 := mul_le_mul_of_nonneg_left hdiv_le (le_of_lt hK1)
        have hmul := mul_le_mul_of_nonneg_right hmul1 (Real.rpow_nonneg (hE_nn t ht) ((7 : ℝ) / 9))
        linarith
      -- Raise to the `9/7` power to get `A_diff * (v t)^(5/7) ≤ E_pos t`:
      have hE_ge : A_diff * (v t) ^ ((5 : ℝ) / 7) ≤ E_pos t := by
        have hpow := Real.rpow_le_rpow (by positivity) h1mgv (show (0 : ℝ) ≤ 9 / 7 by norm_num)
        have hLHS : ((1 - γ2) * v t) ^ ((9 : ℝ) / 7) = (1 - γ2) ^ ((9 : ℝ) / 7) * (v t) ^ ((9 : ℝ) / 7) :=
          Real.mul_rpow (le_of_lt h1mg) (le_of_lt hv_pos)
        have hRHS : (K1Const * ((γ1 * v t) ^ ((4 : ℝ) / 9) / (σ_eff ^ ((2 : ℝ) / 3) * κ_eff ^ ((1 : ℝ) / 9))) *
            E_pos t ^ ((7 : ℝ) / 9)) ^ ((9 : ℝ) / 7) =
            K1Const ^ ((9 : ℝ) / 7) * (γ1 ^ ((4 : ℝ) / 7) * (v t) ^ ((4 : ℝ) / 7) /
              (σ_eff ^ ((6 : ℝ) / 7) * κ_eff ^ ((1 : ℝ) / 7))) * E_pos t := by
          have hγv_nn : 0 ≤ γ1 * v t := by positivity
          have hnum_nn : 0 ≤ (γ1 * v t) ^ ((4 : ℝ) / 9) := Real.rpow_nonneg hγv_nn _
          have hden_nn : 0 ≤ σ_eff ^ ((2 : ℝ) / 3) * κ_eff ^ ((1 : ℝ) / 9) := by positivity
          have hfrac_nn : 0 ≤ (γ1 * v t) ^ ((4 : ℝ) / 9) / (σ_eff ^ ((2 : ℝ) / 3) * κ_eff ^ ((1 : ℝ) / 9)) :=
            div_nonneg hnum_nn hden_nn
          have hE79_nn : 0 ≤ E_pos t ^ ((7 : ℝ) / 9) := Real.rpow_nonneg (hE_nn t ht) _
          rw [Real.mul_rpow (mul_nonneg (le_of_lt hK1) hfrac_nn) hE79_nn,
            Real.mul_rpow (le_of_lt hK1) hfrac_nn,
            Real.div_rpow hnum_nn hden_nn,
            Real.mul_rpow (Real.rpow_nonneg (le_of_lt hσ) _) (Real.rpow_nonneg (le_of_lt hκ) _),
            ← Real.rpow_mul hγv_nn,
            ← Real.rpow_mul (le_of_lt hσ), ← Real.rpow_mul (le_of_lt hκ),
            ← Real.rpow_mul (hE_nn t ht)]
          have e1 : (4 / 9 : ℝ) * (9 / 7) = 4 / 7 := by norm_num
          have e2 : (2 / 3 : ℝ) * (9 / 7) = 6 / 7 := by norm_num
          have e3 : (1 / 9 : ℝ) * (9 / 7) = 1 / 7 := by norm_num
          have e4 : (7 / 9 : ℝ) * (9 / 7) = 1 := by norm_num
          rw [e1, e2, e3, e4, Real.rpow_one, Real.mul_rpow (le_of_lt hγ1) (le_of_lt hv_pos)]
        rw [hLHS, hRHS] at hpow
        -- Rearrange positive factors:
        have hfactor_pos : 0 < K1Const ^ ((9 : ℝ) / 7) * (γ1 ^ ((4 : ℝ) / 7) * (v t) ^ ((4 : ℝ) / 7) /
            (σ_eff ^ ((6 : ℝ) / 7) * κ_eff ^ ((1 : ℝ) / 7))) := by positivity
        have hdiv := (div_le_iff₀' hfactor_pos).mpr hpow
        have heq : (1 - γ2) ^ ((9 : ℝ) / 7) * (v t) ^ ((9 : ℝ) / 7) /
            (K1Const ^ ((9 : ℝ) / 7) * (γ1 ^ ((4 : ℝ) / 7) * (v t) ^ ((4 : ℝ) / 7) /
              (σ_eff ^ ((6 : ℝ) / 7) * κ_eff ^ ((1 : ℝ) / 7)))) =
            A_diff * (v t) ^ ((5 : ℝ) / 7) := by
          dsimp [A_diff]
          rw [neg_div, neg_div, Real.rpow_neg (le_of_lt hγ1), Real.rpow_neg (le_of_lt hK1)]
          have hvsub : (v t) ^ ((9 : ℝ) / 7) / (v t) ^ ((4 : ℝ) / 7) = (v t) ^ ((5 : ℝ) / 7) := by
            rw [← Real.rpow_sub hv_pos]; norm_num
          have h1 : (1 - γ2) ^ ((9 : ℝ) / 7) * (v t) ^ ((9 : ℝ) / 7) /
              (K1Const ^ ((9 : ℝ) / 7) * (γ1 ^ ((4 : ℝ) / 7) * (v t) ^ ((4 : ℝ) / 7) /
                (σ_eff ^ ((6 : ℝ) / 7) * κ_eff ^ ((1 : ℝ) / 7)))) =
              (1 - γ2) ^ ((9 : ℝ) / 7) * (γ1 ^ ((4 : ℝ) / 7))⁻¹ * (K1Const ^ ((9 : ℝ) / 7))⁻¹ *
                σ_eff ^ ((6 : ℝ) / 7) * κ_eff ^ ((1 : ℝ) / 7) *
                ((v t) ^ ((9 : ℝ) / 7) / (v t) ^ ((4 : ℝ) / 7)) := by
            field_simp [ne_of_gt (Real.rpow_pos_of_pos hK1 _), ne_of_gt (Real.rpow_pos_of_pos hγ1 _),
              ne_of_gt (Real.rpow_pos_of_pos hv_pos _), ne_of_gt (Real.rpow_pos_of_pos hσ _),
              ne_of_gt (Real.rpow_pos_of_pos hκ _)]
          rw [h1, hvsub]
        linarith
      linarith [hΔF_ge t ht]
  -- At `v t ≤ vstar`, `Δf * v t ≤ (5/7) * A_diff * (v t)^(5/7)`:
  have hratio_le : ∀ x : ℝ, 0 < x → x ≤ vstar → Δf * x ≤ (5 / 7 : ℝ) * A_diff * x ^ ((5 : ℝ) / 7) := by
    intro x hx hxv
    have hx27 : x ^ ((2 : ℝ) / 7) ≤ 5 * A_diff / (7 * Δf) := by
      have h1 := Real.rpow_le_rpow (le_of_lt hx) hxv (show (0 : ℝ) ≤ 2 / 7 by norm_num)
      dsimp [vstar] at h1
      rw [← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    have hmul : Δf * x ^ ((2 : ℝ) / 7) ≤ (5 / 7 : ℝ) * A_diff := by
      have h1 := mul_le_mul_of_nonneg_left hx27 (le_of_lt hΔf)
      have h2 : Δf * (5 * A_diff / (7 * Δf)) = (5 / 7 : ℝ) * A_diff := by
        field_simp [ne_of_gt hΔf]
      linarith
    have hmul57 := mul_le_mul_of_nonneg_right hmul (le_of_lt (Real.rpow_pos_of_pos hx ((5 : ℝ) / 7)))
    have hxadd : x ^ ((2 : ℝ) / 7) * x ^ ((5 : ℝ) / 7) = x := by
      rw [← Real.rpow_add hx]; norm_num
    linarith [show Δf * x ^ ((2 : ℝ) / 7) * x ^ ((5 : ℝ) / 7) = Δf * x by rw [mul_assoc, hxadd]]
  -- Exact value at `vstar`: `(2/7) * A_diff * vstar^(5/7) = barrier` and `barrier ≤ Δf * vstar`:
  have hval_star : (2 / 7 : ℝ) * A_diff * vstar ^ ((5 : ℝ) / 7) = barrier ∧
      barrier ≤ Δf * vstar := by
    have hv57 : vstar ^ ((5 : ℝ) / 7) = (5 * A_diff / (7 * Δf)) ^ ((5 : ℝ) / 2) := by
      dsimp [vstar]; rw [← Real.rpow_mul (by positivity)]; norm_num
    have hΔfv : Δf * vstar = (5 / 7 : ℝ) * A_diff * vstar ^ ((5 : ℝ) / 7) := by
      have hv27 : vstar ^ ((2 : ℝ) / 7) = 5 * A_diff / (7 * Δf) := by
        dsimp [vstar]; rw [← Real.rpow_mul (by positivity)]; norm_num
      have hvadd : vstar ^ ((2 : ℝ) / 7) * vstar ^ ((5 : ℝ) / 7) = vstar := by
        rw [← Real.rpow_add hvstar_pos]; norm_num
      calc
        Δf * vstar = Δf * (vstar ^ ((2 : ℝ) / 7) * vstar ^ ((5 : ℝ) / 7)) := by rw [hvadd]
        _ = (Δf * (5 * A_diff / (7 * Δf))) * vstar ^ ((5 : ℝ) / 7) := by rw [hv27]; ring
        _ = (5 / 7 : ℝ) * A_diff * vstar ^ ((5 : ℝ) / 7) := by field_simp [ne_of_gt hΔf]
    have hbar_eq : (2 / 7 : ℝ) * A_diff * vstar ^ ((5 : ℝ) / 7) = barrier := by
      rw [hv57]
      have hA72 : A_diff ^ ((7 : ℝ) / 2) =
          (1 - γ2) ^ ((9 : ℝ) / 2) * γ1 ^ (-(2 : ℝ)) * K1Const ^ (-((9 : ℝ) / 2)) *
            σ_eff ^ (3 : ℝ) * κ_eff ^ ((1 : ℝ) / 2) := by
        dsimp [A_diff]
        repeat rw [Real.mul_rpow (by positivity) (by positivity)]
        repeat rw [← Real.rpow_mul (by positivity)]
        norm_num
      have hA1 : A_diff * A_diff ^ ((5 : ℝ) / 2) = A_diff ^ ((7 : ℝ) / 2) := by
        have : A_diff * A_diff ^ ((5 : ℝ) / 2) = A_diff ^ (1 : ℝ) * A_diff ^ ((5 : ℝ) / 2) := by
          rw [Real.rpow_one]
        rw [this, ← Real.rpow_add hA_pos]; norm_num
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (le_of_lt hA_pos),
        Real.mul_rpow (by norm_num) (le_of_lt hΔf)]
      have h7pow : (7 : ℝ) * (7 : ℝ) ^ ((5 : ℝ) / 2) = (7 : ℝ) ^ ((7 : ℝ) / 2) := by
        have : (7 : ℝ) * (7 : ℝ) ^ ((5 : ℝ) / 2) = (7 : ℝ) ^ (1 : ℝ) * (7 : ℝ) ^ ((5 : ℝ) / 2) := by
          rw [Real.rpow_one]
        rw [this, ← Real.rpow_add (by norm_num : (0 : ℝ) < 7)]; norm_num
      calc
        (2 / 7 : ℝ) * A_diff * ((5 : ℝ) ^ ((5 : ℝ) / 2) * A_diff ^ ((5 : ℝ) / 2) /
            ((7 : ℝ) ^ ((5 : ℝ) / 2) * Δf ^ ((5 : ℝ) / 2)))
            = (2 * (5 : ℝ) ^ ((5 : ℝ) / 2)) / ((7 : ℝ) * (7 : ℝ) ^ ((5 : ℝ) / 2)) *
              (A_diff * A_diff ^ ((5 : ℝ) / 2)) / Δf ^ ((5 : ℝ) / 2) := by ring
        _ = (2 * (5 : ℝ) ^ ((5 : ℝ) / 2)) / (7 : ℝ) ^ ((7 : ℝ) / 2) *
              A_diff ^ ((7 : ℝ) / 2) / Δf ^ ((5 : ℝ) / 2) := by rw [h7pow, hA1]
        _ = barrier := by
              rw [hA72]
              dsimp [barrier]
              rw [Real.rpow_neg (le_of_lt hγ1), Real.rpow_neg (le_of_lt hK1)]
              norm_num
              field_simp [ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 7) _),
                ne_of_gt (Real.rpow_pos_of_pos hK1 _), ne_of_gt hγ1,
                ne_of_gt (Real.rpow_pos_of_pos hΔf _)]
    refine ⟨hbar_eq, ?_⟩
    rw [← hbar_eq, hΔfv]
    have hpos : 0 < A_diff * vstar ^ ((5 : ℝ) / 7) := by positivity
    linarith
  have hpos_below : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < v t → v t ≤ vstar → 0 < ΔF t := by
    intro t ht hv_pos hv_le
    rcases hcore t ht hv_pos with h1 | h2
    · exact lt_of_lt_of_le (mul_pos hΔf hv_pos) h1
    · have hr := hratio_le (v t) hv_pos hv_le
      have hpos : 0 < A_diff * (v t) ^ ((5 : ℝ) / 7) := by positivity
      linarith
  have hat_star : ∀ t ∈ Set.Icc (0 : ℝ) 1, v t = vstar → barrier ≤ ΔF t := by
    intro t ht hvt
    rcases hcore t ht (by rw [hvt]; exact hvstar_pos) with h1 | h2
    · rw [hvt] at h1; linarith [hval_star.2]
    · rw [hvt] at h2
      have hr := hratio_le vstar hvstar_pos le_rfl
      linarith [hval_star.1]
  refine ⟨hvstar_pos, hpos_below, hat_star, fun hv0 hv1 => ?_⟩
  obtain ⟨t, htIcc, hvt⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hv_cont ⟨hv0, hv1⟩
  exact ⟨t, htIcc, hat_star t htIcc hvt⟩

/-- Sharp-interface 3D Landauer level-crossing barrier (Theorem 3(a) Eq. (5.3) `eq:thm3_sharp`
and Theorem 5(d)(iii)(A) bulk sharp mechanical writing):
splitting at `E_tot ≶ (7/5) Δf v` with `M₁ = M₂ = v`, `Δf = 2 P_s E`, `κ_d = 2 P_s² / (ε₀ ε_p)`,
and `ρ = ε_b / ε_p`, so `γ₂_sharp = (7/5) Δf ρ / κ_d = 7 ε₀ ε_b E / (5 P_s) < 1`
covers the full printed sharp field range `0 < E < 5 P_s / (7 ε₀ ε_b)` with the exact factor
`(1 - 7 ε₀ ε_b E / (5 P_s))^(9/2)` and universal constant `c3DSharpConst`! -/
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
    (v 0 ≤ vstar → vstar ≤ v 1 → ∃ t ∈ Set.Icc (0 : ℝ) 1, barrier ≤ ΔF t) := by
  intro Δf κ_d γ_sharp A_sharp vstar barrier
  have hΔf : 0 < Δf := by dsimp [Δf]; positivity
  have hκ_d : 0 < κ_d := by dsimp [κ_d]; positivity
  have hrho : 0 < eps_b / eps_p := div_pos heps_b heps_p
  have h1mg : 0 < 1 - γ_sharp := sub_pos.mpr hfield
  have hK1 := K1Const_pos
  have hA_pos : 0 < A_sharp := by dsimp [A_sharp]; positivity
  have hvstar_pos : 0 < vstar := by dsimp [vstar]; positivity
  have hγ_eq : (7 / 5 : ℝ) * Δf * ((eps_b / eps_p) / κ_d) = γ_sharp := by
    dsimp [Δf, κ_d, γ_sharp]
    field_simp [ne_of_gt hPs, ne_of_gt heps0, ne_of_gt heps_p]
  have hcore : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < v t →
      (2 / 5 : ℝ) * Δf * v t ≤ ΔF t ∨ A_sharp * (v t) ^ ((5 : ℝ) / 7) - Δf * v t ≤ ΔF t := by
    intro t ht hv_pos
    by_cases hEbig : (7 / 5 : ℝ) * Δf * v t ≤ E_tot t
    · left; have h1 := hΔF_ge t ht; dsimp [Δf]; linarith
    · right
      push Not at hEbig
      have hrho_le : ((eps_b / eps_p) / κ_d) * E_tot t ≤ γ_sharp * v t := by
        have h1 := mul_le_mul_of_nonneg_left (le_of_lt hEbig) (div_nonneg (le_of_lt hrho) (le_of_lt hκ_d))
        have hrew : (eps_b / eps_p) / κ_d * ((7 / 5 : ℝ) * Δf * v t) =
            ((7 / 5 : ℝ) * Δf * ((eps_b / eps_p) / κ_d)) * v t := by ring
        rw [hγ_eq] at hrew; linarith
      have hint := hinterp t ht
      have h1mgv : (1 - γ_sharp) * v t ≤
          K1Const * ((v t) ^ ((4 : ℝ) / 9) / (σ_DW ^ ((2 : ℝ) / 3) * κ_d ^ ((1 : ℝ) / 9))) *
            E_tot t ^ ((7 : ℝ) / 9) := by
        dsimp [κ_d] at hint hrho_le ⊢; linarith
      have hE_ge : A_sharp * (v t) ^ ((5 : ℝ) / 7) ≤ E_tot t := by
        have hpow := Real.rpow_le_rpow (by positivity) h1mgv (show (0 : ℝ) ≤ 9 / 7 by norm_num)
        have hLHS : ((1 - γ_sharp) * v t) ^ ((9 : ℝ) / 7) =
            (1 - γ_sharp) ^ ((9 : ℝ) / 7) * (v t) ^ ((9 : ℝ) / 7) :=
          Real.mul_rpow (le_of_lt h1mg) (le_of_lt hv_pos)
        have hRHS : (K1Const * ((v t) ^ ((4 : ℝ) / 9) / (σ_DW ^ ((2 : ℝ) / 3) * κ_d ^ ((1 : ℝ) / 9))) *
            E_tot t ^ ((7 : ℝ) / 9)) ^ ((9 : ℝ) / 7) =
            K1Const ^ ((9 : ℝ) / 7) * ((v t) ^ ((4 : ℝ) / 7) /
              (σ_DW ^ ((6 : ℝ) / 7) * κ_d ^ ((1 : ℝ) / 7))) * E_tot t := by
          have hnum_nn : 0 ≤ (v t) ^ ((4 : ℝ) / 9) := Real.rpow_nonneg (le_of_lt hv_pos) _
          have hden_nn : 0 ≤ σ_DW ^ ((2 : ℝ) / 3) * κ_d ^ ((1 : ℝ) / 9) := by positivity
          have hfrac_nn : 0 ≤ (v t) ^ ((4 : ℝ) / 9) / (σ_DW ^ ((2 : ℝ) / 3) * κ_d ^ ((1 : ℝ) / 9)) :=
            div_nonneg hnum_nn hden_nn
          have hE79_nn : 0 ≤ E_tot t ^ ((7 : ℝ) / 9) := Real.rpow_nonneg (hE_nn t ht) _
          rw [Real.mul_rpow (mul_nonneg (le_of_lt hK1) hfrac_nn) hE79_nn,
            Real.mul_rpow (le_of_lt hK1) hfrac_nn,
            Real.div_rpow hnum_nn hden_nn,
            Real.mul_rpow (Real.rpow_nonneg (le_of_lt hσ) _) (Real.rpow_nonneg (le_of_lt hκ_d) _),
            ← Real.rpow_mul (le_of_lt hv_pos),
            ← Real.rpow_mul (le_of_lt hσ), ← Real.rpow_mul (le_of_lt hκ_d),
            ← Real.rpow_mul (hE_nn t ht)]
          norm_num
        rw [hLHS, hRHS] at hpow
        have hfactor_pos : 0 < K1Const ^ ((9 : ℝ) / 7) * ((v t) ^ ((4 : ℝ) / 7) /
            (σ_DW ^ ((6 : ℝ) / 7) * κ_d ^ ((1 : ℝ) / 7))) := by positivity
        have hdiv := (div_le_iff₀' hfactor_pos).mpr hpow
        have heq : (1 - γ_sharp) ^ ((9 : ℝ) / 7) * (v t) ^ ((9 : ℝ) / 7) /
            (K1Const ^ ((9 : ℝ) / 7) * ((v t) ^ ((4 : ℝ) / 7) /
              (σ_DW ^ ((6 : ℝ) / 7) * κ_d ^ ((1 : ℝ) / 7)))) =
            A_sharp * (v t) ^ ((5 : ℝ) / 7) := by
          dsimp [A_sharp]
          rw [neg_div, Real.rpow_neg (le_of_lt hK1)]
          have hvsub : (v t) ^ ((9 : ℝ) / 7) / (v t) ^ ((4 : ℝ) / 7) = (v t) ^ ((5 : ℝ) / 7) := by
            rw [← Real.rpow_sub hv_pos]; norm_num
          have h1 : (1 - γ_sharp) ^ ((9 : ℝ) / 7) * (v t) ^ ((9 : ℝ) / 7) /
              (K1Const ^ ((9 : ℝ) / 7) * ((v t) ^ ((4 : ℝ) / 7) /
                (σ_DW ^ ((6 : ℝ) / 7) * κ_d ^ ((1 : ℝ) / 7)))) =
              (1 - γ_sharp) ^ ((9 : ℝ) / 7) * (K1Const ^ ((9 : ℝ) / 7))⁻¹ *
                σ_DW ^ ((6 : ℝ) / 7) * κ_d ^ ((1 : ℝ) / 7) *
                ((v t) ^ ((9 : ℝ) / 7) / (v t) ^ ((4 : ℝ) / 7)) := by
            field_simp [ne_of_gt (Real.rpow_pos_of_pos hK1 _),
              ne_of_gt (Real.rpow_pos_of_pos hv_pos _), ne_of_gt (Real.rpow_pos_of_pos hσ _),
              ne_of_gt (Real.rpow_pos_of_pos hκ_d _)]
          rw [h1, hvsub]
        linarith
      have h1 := hΔF_ge t ht; dsimp [Δf]; linarith
  have hratio_le : ∀ x : ℝ, 0 < x → x ≤ vstar → Δf * x ≤ (5 / 7 : ℝ) * A_sharp * x ^ ((5 : ℝ) / 7) := by
    intro x hx hxv
    have hx27 : x ^ ((2 : ℝ) / 7) ≤ 5 * A_sharp / (7 * Δf) := by
      have h1 := Real.rpow_le_rpow (le_of_lt hx) hxv (show (0 : ℝ) ≤ 2 / 7 by norm_num)
      dsimp [vstar] at h1
      rw [← Real.rpow_mul (by positivity)] at h1; norm_num at h1; exact h1
    have hmul : Δf * x ^ ((2 : ℝ) / 7) ≤ (5 / 7 : ℝ) * A_sharp := by
      have h1 := mul_le_mul_of_nonneg_left hx27 (le_of_lt hΔf)
      have h2 : Δf * (5 * A_sharp / (7 * Δf)) = (5 / 7 : ℝ) * A_sharp := by
        field_simp [ne_of_gt hΔf]
      linarith
    have hmul57 := mul_le_mul_of_nonneg_right hmul (le_of_lt (Real.rpow_pos_of_pos hx ((5 : ℝ) / 7)))
    have hxadd : x ^ ((2 : ℝ) / 7) * x ^ ((5 : ℝ) / 7) = x := by rw [← Real.rpow_add hx]; norm_num
    linarith [show Δf * x ^ ((2 : ℝ) / 7) * x ^ ((5 : ℝ) / 7) = Δf * x by rw [mul_assoc, hxadd]]
  have hval_star : (2 / 7 : ℝ) * A_sharp * vstar ^ ((5 : ℝ) / 7) = barrier ∧
      barrier = (2 / 5 : ℝ) * Δf * vstar := by
    have hv57 : vstar ^ ((5 : ℝ) / 7) = (5 * A_sharp / (7 * Δf)) ^ ((5 : ℝ) / 2) := by
      dsimp [vstar]; rw [← Real.rpow_mul (by positivity)]; norm_num
    have hΔfv : Δf * vstar = (5 / 7 : ℝ) * A_sharp * vstar ^ ((5 : ℝ) / 7) := by
      have hv27 : vstar ^ ((2 : ℝ) / 7) = 5 * A_sharp / (7 * Δf) := by
        dsimp [vstar]; rw [← Real.rpow_mul (by positivity)]; norm_num
      have hvadd : vstar ^ ((2 : ℝ) / 7) * vstar ^ ((5 : ℝ) / 7) = vstar := by
        rw [← Real.rpow_add hvstar_pos]; norm_num
      calc
        Δf * vstar = Δf * (vstar ^ ((2 : ℝ) / 7) * vstar ^ ((5 : ℝ) / 7)) := by rw [hvadd]
        _ = (Δf * (5 * A_sharp / (7 * Δf))) * vstar ^ ((5 : ℝ) / 7) := by rw [hv27]; ring
        _ = (5 / 7 : ℝ) * A_sharp * vstar ^ ((5 : ℝ) / 7) := by field_simp [ne_of_gt hΔf]
    have hbar_eq : (2 / 7 : ℝ) * A_sharp * vstar ^ ((5 : ℝ) / 7) = barrier := by
      rw [hv57]
      have hA72 : A_sharp ^ ((7 : ℝ) / 2) =
          (1 - γ_sharp) ^ ((9 : ℝ) / 2) * K1Const ^ (-((9 : ℝ) / 2)) *
            σ_DW ^ (3 : ℝ) * κ_d ^ ((1 : ℝ) / 2) := by
        dsimp [A_sharp]
        repeat rw [Real.mul_rpow (by positivity) (by positivity)]
        repeat rw [← Real.rpow_mul (by positivity)]
        norm_num
      have hA1 : A_sharp * A_sharp ^ ((5 : ℝ) / 2) = A_sharp ^ ((7 : ℝ) / 2) := by
        have : A_sharp * A_sharp ^ ((5 : ℝ) / 2) = A_sharp ^ (1 : ℝ) * A_sharp ^ ((5 : ℝ) / 2) := by
          rw [Real.rpow_one]
        rw [this, ← Real.rpow_add hA_pos]; norm_num
      have h7pow : (7 : ℝ) * (7 : ℝ) ^ ((5 : ℝ) / 2) = (7 : ℝ) ^ ((7 : ℝ) / 2) := by
        have : (7 : ℝ) * (7 : ℝ) ^ ((5 : ℝ) / 2) = (7 : ℝ) ^ (1 : ℝ) * (7 : ℝ) ^ ((5 : ℝ) / 2) := by
          rw [Real.rpow_one]
        rw [this, ← Real.rpow_add (by norm_num : (0 : ℝ) < 7)]; norm_num
      have hκ_half : κ_d ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ ((1 : ℝ) / 2) * P_s / (eps0 * eps_p) ^ ((1 : ℝ) / 2) := by
        dsimp [κ_d]
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) (sq_nonneg P_s),
          show (P_s ^ 2) ^ ((1 : ℝ) / 2) = P_s by
            rw [← Real.rpow_natCast P_s 2, ← Real.rpow_mul (le_of_lt hPs)]; norm_num]
      have hΔf52 : Δf ^ ((5 : ℝ) / 2) = (2 : ℝ) ^ ((5 : ℝ) / 2) * P_s ^ ((5 : ℝ) / 2) * E ^ ((5 : ℝ) / 2) := by
        dsimp [Δf]
        rw [Real.mul_rpow (by positivity) (le_of_lt hE),
          Real.mul_rpow (by norm_num) (le_of_lt hPs)]
      have h2pow : (2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) / (2 : ℝ) ^ ((5 : ℝ) / 2) = 1 / 2 := by
        have h1 : (2 : ℝ) ^ ((5 : ℝ) / 2) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
        rw [h1, Real.rpow_one]; field_simp [ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)]
      have hPpow : P_s / P_s ^ ((5 : ℝ) / 2) = 1 / P_s ^ ((3 : ℝ) / 2) := by
        have h1 : P_s ^ ((5 : ℝ) / 2) = P_s ^ (1 : ℝ) * P_s ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_add hPs]; norm_num
        rw [h1, Real.rpow_one]
        field_simp [ne_of_gt hPs, ne_of_gt (Real.rpow_pos_of_pos hPs _)]
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (le_of_lt hA_pos),
        Real.mul_rpow (by norm_num) (le_of_lt hΔf)]
      calc
        (2 / 7 : ℝ) * A_sharp * ((5 : ℝ) ^ ((5 : ℝ) / 2) * A_sharp ^ ((5 : ℝ) / 2) /
            ((7 : ℝ) ^ ((5 : ℝ) / 2) * Δf ^ ((5 : ℝ) / 2)))
            = (2 * (5 : ℝ) ^ ((5 : ℝ) / 2)) / ((7 : ℝ) * (7 : ℝ) ^ ((5 : ℝ) / 2)) *
              (A_sharp * A_sharp ^ ((5 : ℝ) / 2)) / Δf ^ ((5 : ℝ) / 2) := by ring
        _ = (2 * (5 : ℝ) ^ ((5 : ℝ) / 2)) / (7 : ℝ) ^ ((7 : ℝ) / 2) *
              A_sharp ^ ((7 : ℝ) / 2) / Δf ^ ((5 : ℝ) / 2) := by rw [h7pow, hA1]
        _ = barrier := by
              rw [hA72, hκ_half, hΔf52]
              dsimp [barrier, c3DSharpConst]
              rw [Real.rpow_neg (le_of_lt hK1)]
              have hσ3 : σ_DW ^ (3 : ℝ) = σ_DW ^ 3 := Real.rpow_natCast σ_DW 3
              rw [hσ3]
              have hfactor :
                  2 * (5 : ℝ) ^ ((5 : ℝ) / 2) / (7 : ℝ) ^ ((7 : ℝ) / 2) *
                    ((1 - γ_sharp) ^ ((9 : ℝ) / 2) * (K1Const ^ ((9 : ℝ) / 2))⁻¹ * σ_DW ^ 3 *
                      ((2 : ℝ) ^ ((1 : ℝ) / 2) * P_s / (eps0 * eps_p) ^ ((1 : ℝ) / 2))) /
                    ((2 : ℝ) ^ ((5 : ℝ) / 2) * P_s ^ ((5 : ℝ) / 2) * E ^ ((5 : ℝ) / 2)) =
                  ((2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) / (2 : ℝ) ^ ((5 : ℝ) / 2)) *
                    (P_s / P_s ^ ((5 : ℝ) / 2)) *
                    ((5 : ℝ) ^ ((5 : ℝ) / 2) / ((7 : ℝ) ^ ((7 : ℝ) / 2) * K1Const ^ ((9 : ℝ) / 2)) *
                      (1 - γ_sharp) ^ ((9 : ℝ) / 2) *
                      (σ_DW ^ 3 / ((eps0 * eps_p) ^ ((1 : ℝ) / 2) * E ^ ((5 : ℝ) / 2)))) := by
                field_simp [ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 7) _),
                  ne_of_gt (Real.rpow_pos_of_pos hK1 _),
                  ne_of_gt (Real.rpow_pos_of_pos (by positivity : 0 < eps0 * eps_p) _),
                  ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _),
                  ne_of_gt (Real.rpow_pos_of_pos hPs _),
                  ne_of_gt (Real.rpow_pos_of_pos hE _)]
              rw [hfactor, h2pow, hPpow]
              field_simp [ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 7) _),
                ne_of_gt (Real.rpow_pos_of_pos hK1 _),
                ne_of_gt (Real.rpow_pos_of_pos (by positivity : 0 < eps0 * eps_p) _),
                ne_of_gt (Real.rpow_pos_of_pos hPs _),
                ne_of_gt (Real.rpow_pos_of_pos hE _)]
    refine ⟨hbar_eq, ?_⟩
    rw [← hbar_eq, show (2 / 5 : ℝ) * Δf * vstar = (2 / 5 : ℝ) * (Δf * vstar) by ring, hΔfv]; ring
  have hpos_below : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < v t → v t ≤ vstar → 0 < ΔF t := by
    intro t ht hv_pos hv_le
    rcases hcore t ht hv_pos with h1 | h2
    · exact lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hΔf) hv_pos) h1
    · have hr := hratio_le (v t) hv_pos hv_le
      have hpos : 0 < A_sharp * (v t) ^ ((5 : ℝ) / 7) := by positivity
      linarith
  have hat_star : ∀ t ∈ Set.Icc (0 : ℝ) 1, v t = vstar → barrier ≤ ΔF t := by
    intro t ht hvt
    rcases hcore t ht (by rw [hvt]; exact hvstar_pos) with h1 | h2
    · rw [hvt] at h1; linarith [hval_star.2]
    · rw [hvt] at h2
      have hr := hratio_le vstar hvstar_pos le_rfl
      linarith [hval_star.1]
  refine ⟨hvstar_pos, hpos_below, hat_star, fun hv0 hv1 => ?_⟩
  obtain ⟨t, htIcc, hvt⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hv_cont ⟨hv0, hv1⟩
  exact ⟨t, htIcc, hat_star t htIcc hvt⟩

/-! ## 3. Theorem 3(b): Thin-Film `h E⁻¹` Interpolation & Barrier -/

/-- Theorem 3(b), Eq. (5.6) / `eq:thm3_slab`:
optimizing `R > 0` in the shorted-slab Fourier/isoperimetric bound (`EXT-05` + `EXT-06`) yields
`M₂ ≤ Per² / (4 π h) + ρ D_ρ + (3 κ₁^{2/3} / (2^{2/3} π^{2/3})) h^{2/3} Per^{2/3} D_ρ^{1/3}`. -/
theorem theorem3b_thin_film_interp {M2 Per D_rho rho h : ℝ}
    (hPer : 0 ≤ Per) (hD : 0 ≤ D_rho) (_hrho : 0 < rho) (hh : 0 < h)
    (hsplit : ∀ R : ℝ, 0 < R →
      M2 ≤ Per ^ 2 / (4 * Real.pi * h) + (kappa1Const / R) * Per +
        (rho + h ^ 2 * R ^ 2 / Real.pi ^ 2) * D_rho) :
    M2 ≤ Per ^ 2 / (4 * Real.pi * h) + rho * D_rho +
      (3 * kappa1Const ^ ((2 : ℝ) / 3) / ((2 : ℝ) ^ ((2 : ℝ) / 3) * Real.pi ^ ((2 : ℝ) / 3))) *
        h ^ ((2 : ℝ) / 3) * Per ^ ((2 : ℝ) / 3) * D_rho ^ ((1 : ℝ) / 3) := by
  have hk1 := kappa1Const_pos
  by_cases hPD : Per = 0 ∨ D_rho = 0
  · rcases hPD with hP0 | hD0
    · subst hP0
      -- Send `R → 0⁺`:
      suffices hle : M2 - rho * D_rho ≤ 0 by
        simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add,
          Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0), mul_zero, zero_mul, add_zero]
        linarith
      by_contra hgt; push Not at hgt
      let C := h ^ 2 * D_rho / Real.pi ^ 2 + 1
      have hC : 0 < C := by positivity
      let R := Real.sqrt ((M2 - rho * D_rho) / (2 * C))
      have hR : 0 < R := Real.sqrt_pos.mpr (div_pos hgt (by linarith))
      have hR2 : R ^ 2 = (M2 - rho * D_rho) / (2 * C) := Real.sq_sqrt (le_of_lt (div_pos hgt (by linarith)))
      have h1 := hsplit R hR
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero, zero_add] at h1
      have h2 : (h ^ 2 * R ^ 2 / Real.pi ^ 2) * D_rho < M2 - rho * D_rho := by
        rw [hR2]
        have hlt : h ^ 2 * D_rho / Real.pi ^ 2 < 2 * C := by dsimp [C]; linarith
        have := mul_lt_mul_of_pos_left hlt (div_pos hgt (by linarith : 0 < 2 * C))
        have hcalc : (M2 - rho * D_rho) / (2 * C) * (2 * C) = M2 - rho * D_rho := by
          field_simp [ne_of_gt hC]
        linarith [show (h ^ 2 * ((M2 - rho * D_rho) / (2 * C)) / Real.pi ^ 2) * D_rho =
          (M2 - rho * D_rho) / (2 * C) * (h ^ 2 * D_rho / Real.pi ^ 2) by ring]
      linarith
    · subst hD0
      suffices hle : M2 ≤ Per ^ 2 / (4 * Real.pi * h) by
        simp only [mul_zero, add_zero, Real.zero_rpow (by norm_num : (1 : ℝ) / 3 ≠ 0)]
        exact hle
      by_contra hgt; push Not at hgt
      have hdiff : 0 < M2 - Per ^ 2 / (4 * Real.pi * h) := sub_pos.mpr hgt
      let R := 2 * kappa1Const * Per / (M2 - Per ^ 2 / (4 * Real.pi * h)) + 1
      have hR : 0 < R := by positivity
      have h1 := hsplit R hR
      simp only [mul_zero, add_zero] at h1
      have h2 : kappa1Const / R * Per < M2 - Per ^ 2 / (4 * Real.pi * h) := by
        have hRgt : 2 * kappa1Const * Per / (M2 - Per ^ 2 / (4 * Real.pi * h)) < R := by dsimp [R]; linarith
        rw [div_mul_eq_mul_div, div_lt_iff₀ hR]
        have hmul := mul_lt_mul_of_pos_left hRgt hdiff
        have hcalc : (M2 - Per ^ 2 / (4 * Real.pi * h)) *
            (2 * kappa1Const * Per / (M2 - Per ^ 2 / (4 * Real.pi * h))) = 2 * kappa1Const * Per :=
          mul_div_cancel₀ (2 * kappa1Const * Per) (ne_of_gt hdiff)
        have hnn : 0 ≤ kappa1Const * Per := by positivity
        nlinarith
      linarith
  push Not at hPD
  have hPer_pos : 0 < Per := lt_of_le_of_ne hPer (Ne.symm hPD.1)
  have hD_pos : 0 < D_rho := lt_of_le_of_ne hD (Ne.symm hPD.2)
  -- Plug in `R_* = (π² κ₁ Per / (2 h² D_rho))^(1/3)`:
  let Rstar := (Real.pi ^ 2 * kappa1Const * Per / (2 * h ^ 2 * D_rho)) ^ ((1 : ℝ) / 3)
  have hRstar : 0 < Rstar := by dsimp [Rstar]; positivity
  have hR3 : Rstar ^ 3 = Real.pi ^ 2 * kappa1Const * Per / (2 * h ^ 2 * D_rho) := by
    dsimp [Rstar]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hopt := hsplit Rstar hRstar
  let term := (kappa1Const ^ ((2 : ℝ) / 3) / ((2 : ℝ) ^ ((2 : ℝ) / 3) * Real.pi ^ ((2 : ℝ) / 3))) *
    h ^ ((2 : ℝ) / 3) * Per ^ ((2 : ℝ) / 3) * D_rho ^ ((1 : ℝ) / 3)
  have hterm_pos : 0 < term := by dsimp [term]; positivity
  have hpow3_eq : ∀ {x y : ℝ}, 0 < x → 0 < y → x ^ 3 = y ^ 3 → x = y := fun hx hy h3 =>
    (pow_left_inj₀ (le_of_lt hx) (le_of_lt hy) (by norm_num : 3 ≠ 0)).mp h3
  have hterm3 : term ^ 3 = kappa1Const ^ 2 / (4 * Real.pi ^ 2) * h ^ 2 * Per ^ 2 * D_rho := by
    have hp : ∀ {u : ℝ} (hu : 0 < u) (q : ℝ), (u ^ q) ^ (3 : ℕ) = u ^ (q * 3) := fun hu q => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hu)]; norm_num
    have h1 : term ^ 3 =
        (kappa1Const ^ (((2 : ℝ) / 3) * 3) /
          ((2 : ℝ) ^ (((2 : ℝ) / 3) * 3) * Real.pi ^ (((2 : ℝ) / 3) * 3))) *
        h ^ (((2 : ℝ) / 3) * 3) * Per ^ (((2 : ℝ) / 3) * 3) * D_rho ^ (((1 : ℝ) / 3) * 3) := by
      dsimp [term]
      simp only [mul_pow, div_pow, hp hk1, hp (by norm_num : (0 : ℝ) < 2), hp Real.pi_pos,
        hp hh, hp hPer_pos, hp hD_pos]
    rw [h1]; norm_num
  have ht1 : kappa1Const / Rstar * Per = 2 * term := by
    apply hpow3_eq (by positivity) (by positivity)
    rw [mul_pow, div_pow, mul_pow, hR3, hterm3]
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt hk1, ne_of_gt hPer_pos, ne_of_gt hh, ne_of_gt hD_pos]
    ring
  have ht2 : h ^ 2 * Rstar ^ 2 / Real.pi ^ 2 * D_rho = term := by
    apply hpow3_eq (by positivity) hterm_pos
    rw [mul_pow, div_pow, mul_pow]
    have hR6 : (Rstar ^ 2) ^ 3 = (Rstar ^ 3) ^ 2 := by ring
    rw [hR6, hR3, hterm3]
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt hk1, ne_of_gt hPer_pos, ne_of_gt hh, ne_of_gt hD_pos]
    ring
  have hcomb : (kappa1Const / Rstar) * Per + (rho + h ^ 2 * Rstar ^ 2 / Real.pi ^ 2) * D_rho =
      rho * D_rho + 3 * term := by
    linarith [ht1, ht2]
  have h3term : 3 * term =
      (3 * kappa1Const ^ ((2 : ℝ) / 3) / ((2 : ℝ) ^ ((2 : ℝ) / 3) * Real.pi ^ ((2 : ℝ) / 3))) *
        h ^ ((2 : ℝ) / 3) * Per ^ ((2 : ℝ) / 3) * D_rho ^ ((1 : ℝ) / 3) := by
    dsimp [term]; ring
  linarith

/-- Theorem 3(b), Eq. (5.8) / `eq:thm3_2d` (and Theorem 5(d)(iii)(A)-(B) thin-film barrier):
from `M₂ ≤ a E_tot² + b E_tot` with `b Δf ≤ 1 - δ_s` (`δ_s > 0`, specializing to `δ_s = 1/2`
for Theorem 3(b)), every continuous path crossing `v_*^{2D} = a u_*² + b u_*` surmounts
`δ_s² / (4 a Δf)` (equal to `π h σ_eff² / (4 Δf)` when `a = (4 π h σ_eff²)⁻¹`, `δ_s = 1/2`). -/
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
    (v 0 ≤ vstar → vstar ≤ v 1 → ∃ t ∈ Set.Icc (0 : ℝ) 1, barrier ≤ ΔF t) := by
  intro ustar vstar barrier
  have hustar_pos : 0 < ustar := by dsimp [ustar]; positivity
  have hvstar_pos : 0 < vstar := by dsimp [vstar]; positivity
  have hmono : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → a * x ^ 2 + b * x ≤ a * y ^ 2 + b * y → x ≤ y := by
    intro x y hx hy hle
    by_contra hgt; push Not at hgt
    have h1 : a * y ^ 2 < a * x ^ 2 := mul_lt_mul_of_pos_left (by nlinarith) ha
    have h2 : b * y ≤ b * x := mul_le_mul_of_nonneg_left (le_of_lt hgt) hb
    linarith
  have hpos_below : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < v t → v t ≤ vstar → 0 < ΔF t := by
    intro t ht hv_pos hv_le
    by_cases hEbig : ustar ≤ E_tot t
    · -- `ΔF t ≥ E_tot t - Δf * vstar ≥ ustar - Δf * (a ustar² + b ustar) ≥ δ_s² / (4 a Δf) > 0`:
      have h1 : Δf * v t ≤ Δf * vstar := mul_le_mul_of_nonneg_left hv_le (le_of_lt hΔf)
      have h2 : δ_s * ustar - a * Δf * ustar ^ 2 = barrier := by
        dsimp [ustar, barrier]; field_simp [ne_of_gt ha, ne_of_gt hΔf]; ring
      have h3 : Δf * vstar ≤ a * Δf * ustar ^ 2 + (1 - δ_s) * ustar := by
        have : Δf * (a * ustar ^ 2 + b * ustar) = a * Δf * ustar ^ 2 + (b * Δf) * ustar := by ring
        dsimp [vstar]; nlinarith
      have hbar_pos : 0 < barrier := by dsimp [barrier]; positivity
      linarith [hΔF_ge t ht]
    · push Not at hEbig
      have hE_pos : 0 < E_tot t := by
        by_contra h0; push Not at h0
        have hE0 : E_tot t = 0 := le_antisymm h0 (hE_nn t ht)
        have := hquad t ht; rw [hE0] at this; linarith
      have h1 : Δf * v t ≤ a * Δf * (E_tot t) ^ 2 + (1 - δ_s) * E_tot t := by
        have hq := mul_le_mul_of_nonneg_left (hquad t ht) (le_of_lt hΔf)
        have hrew : Δf * (a * E_tot t ^ 2 + b * E_tot t) = a * Δf * E_tot t ^ 2 + (b * Δf) * E_tot t := by ring
        nlinarith
      have h2 : a * Δf * E_tot t < δ_s / 2 := by
        have : E_tot t < δ_s / (2 * a * Δf) := hEbig
        rw [lt_div_iff₀ (by positivity)] at this; linarith
      have h3 : (δ_s / 2) * E_tot t < δ_s * E_tot t - a * Δf * (E_tot t) ^ 2 := by nlinarith
      have hpos_half : 0 < (δ_s / 2) * E_tot t := mul_pos (by linarith) hE_pos
      linarith [hΔF_ge t ht]
  have hat_star : ∀ t ∈ Set.Icc (0 : ℝ) 1, v t = vstar → barrier ≤ ΔF t := by
    intro t ht hvt
    have hE_ge : ustar ≤ E_tot t := by
      refine hmono (le_of_lt hustar_pos) (hE_nn t ht) ?_
      have hq := hquad t ht
      rw [hvt] at hq
      exact hq
    have h1 : Δf * vstar ≤ a * Δf * ustar ^ 2 + (1 - δ_s) * ustar := by
      have : Δf * (a * ustar ^ 2 + b * ustar) = a * Δf * ustar ^ 2 + (b * Δf) * ustar := by ring
      dsimp [vstar]; nlinarith
    have h2 : δ_s * ustar - a * Δf * ustar ^ 2 = barrier := by
      dsimp [ustar, barrier]; field_simp [ne_of_gt ha, ne_of_gt hΔf]; ring
    have hΔ := hΔF_ge t ht
    rw [hvt] at hΔ
    linarith
  refine ⟨hvstar_pos, hpos_below, hat_star, fun hv0 hv1 => ?_⟩
  obtain ⟨t, htIcc, hvt⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hv_cont ⟨hv0, hv1⟩
  exact ⟨t, htIcc, hat_star t htIcc hvt⟩

/-! ## 4. Theorem 3(c): 3D Kittel Antiferroelectric Protection, Clapeyron Law & Unloading Ceilings -/

/-- Theorem 3(c)(i): Exact pointwise square-completion identity for the 3D two-sublattice
Kittel antiferroelectric local energy density `w_AFE(P, Q_AF)` (`α_Q < 0 < α_P - α_Q`, `β₂ > β₁ > 0`),
proving zero-field (`E = 0`) antipolar global optimality and zero critical-thickness extinction
for ALL `h > 0, L > 0, λ_s ∈ (0, ∞]`. -/
theorem theorem3c_i_afe_protection {alpha_P alpha_Q beta1 beta2 : ℝ}
    (_hαQ : alpha_Q < 0) (hαdiff : 0 < alpha_P - alpha_Q)
    (hβ1 : 0 < beta1) (hβdiff : beta1 < beta2)
    (P Q : Fin 3 → ℝ) :
    wAFE alpha_P alpha_Q beta1 beta2 P Q - eAFE0 alpha_Q beta1 =
      ((alpha_P - alpha_Q) / 2) * dotProduct P P +
      (beta1 / 4) * (dotProduct P P + dotProduct Q Q - (-alpha_Q) / beta1) ^ 2 +
      ((beta2 - beta1) / 2) * dotProduct P P * dotProduct Q Q ∧
    eAFE0 alpha_Q beta1 ≤ wAFE alpha_P alpha_Q beta1 beta2 P Q ∧
    (wAFE alpha_P alpha_Q beta1 beta2 P Q = eAFE0 alpha_Q beta1 ↔
      P = 0 ∧ dotProduct Q Q = (-alpha_Q) / beta1) := by
  have hid : wAFE alpha_P alpha_Q beta1 beta2 P Q - eAFE0 alpha_Q beta1 =
      ((alpha_P - alpha_Q) / 2) * dotProduct P P +
      (beta1 / 4) * (dotProduct P P + dotProduct Q Q - (-alpha_Q) / beta1) ^ 2 +
      ((beta2 - beta1) / 2) * dotProduct P P * dotProduct Q Q := by
    unfold wAFE eAFE0
    field_simp [ne_of_gt hβ1]
    ring
  have hPnn : 0 ≤ dotProduct P P := Finset.sum_nonneg fun i _ => mul_self_nonneg (P i)
  have hQnn : 0 ≤ dotProduct Q Q := Finset.sum_nonneg fun i _ => mul_self_nonneg (Q i)
  have hge : eAFE0 alpha_Q beta1 ≤ wAFE alpha_P alpha_Q beta1 beta2 P Q := by
    have ht1 : 0 ≤ ((alpha_P - alpha_Q) / 2) * dotProduct P P := by positivity
    have ht2 : 0 ≤ (beta1 / 4) * (dotProduct P P + dotProduct Q Q - (-alpha_Q) / beta1) ^ 2 := by positivity
    have ht3 : 0 ≤ ((beta2 - beta1) / 2) * dotProduct P P * dotProduct Q Q := by
      have : 0 < beta2 - beta1 := sub_pos.mpr hβdiff; positivity
    linarith
  refine ⟨hid, hge, ?_⟩
  constructor
  · intro heq
    have hsum0 : ((alpha_P - alpha_Q) / 2) * dotProduct P P +
        (beta1 / 4) * (dotProduct P P + dotProduct Q Q - (-alpha_Q) / beta1) ^ 2 +
        ((beta2 - beta1) / 2) * dotProduct P P * dotProduct Q Q = 0 := by linarith
    have ht1 : 0 ≤ ((alpha_P - alpha_Q) / 2) * dotProduct P P := by positivity
    have ht2 : 0 ≤ (beta1 / 4) * (dotProduct P P + dotProduct Q Q - (-alpha_Q) / beta1) ^ 2 := by positivity
    have ht3 : 0 ≤ ((beta2 - beta1) / 2) * dotProduct P P * dotProduct Q Q := by
      have : 0 < beta2 - beta1 := sub_pos.mpr hβdiff; positivity
    have hP0_dot : dotProduct P P = 0 := by nlinarith
    have hP0 : P = 0 := by
      ext i
      have hi : P i * P i ≤ dotProduct P P :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (P j)) (Finset.mem_univ i)
      exact mul_self_eq_zero.mp (le_antisymm (by linarith) (mul_self_nonneg (P i)))
    have hsq0 : (dotProduct P P + dotProduct Q Q - (-alpha_Q) / beta1) ^ 2 = 0 := by nlinarith
    have hQeq : dotProduct Q Q = (-alpha_Q) / beta1 := by
      have h0 := sq_eq_zero_iff.mp hsq0
      rw [hP0_dot, zero_add] at h0; linarith
    exact ⟨hP0, hQeq⟩
  · rintro ⟨rfl, hQ⟩
    have hP0 : dotProduct (0 : Fin 3 → ℝ) 0 = 0 := by simp
    rw [hP0, hQ] at hid
    simp only [mul_zero, zero_add, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, add_zero] at hid
    linarith

/-- Theorem 3(c)(ii), uniform-axial AFE/FE branch comparison, tricritical curvature sign,
exact Clapeyron–envelope derivative Eq. (5.9), and two-sided shift Eq. (5.10). -/
theorem theorem3c_ii_afe_clapeyron {alpha_P alpha_Q beta1 beta2 : ℝ}
    (hαQ : alpha_Q < 0) (_hαdiff : 0 < alpha_P - alpha_Q)
    (hβ1 : 0 < beta1) (hβdiff : beta1 < beta2) :
    let P0 := Real.sqrt (|alpha_Q| / beta2)
    -- (1) Exact branch gap `e_FE(P) - e_AFE^red(P) = (|α_Q| - β₂ P²)² / (4 β₁)`
    (∀ lam0 P : ℝ,
      eAxialFE alpha_P beta1 lam0 P - eAxialAFERed alpha_P alpha_Q beta1 beta2 lam0 P =
        (|alpha_Q| - beta2 * P ^ 2) ^ 2 / (4 * beta1)) ∧
    -- (2) Tricritical curvature `(e_AFE^red)''(P₀) = λ₀ - λ₀^tricrit`
    (∀ lam0 : ℝ,
      (alpha_P + lam0 + (beta2 / beta1) * |alpha_Q|) -
        3 * ((beta2 ^ 2 - beta1 ^ 2) / beta1) * P0 ^ 2 =
      lam0 - lambda0Tricrit alpha_P alpha_Q beta1 beta2) ∧
    -- (3) Exact Clapeyron derivative & opposite monotonicities along coexistence `E_AF(λ₀)`:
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
      0 < deriv P_AFE lam0) := by
  intro P0
  have hβ2 : 0 < beta2 := lt_trans hβ1 hβdiff
  have hP0_sq : P0 ^ 2 = |alpha_Q| / beta2 := Real.sq_sqrt (div_nonneg (abs_nonneg _) (le_of_lt hβ2))
  refine ⟨fun lam0 P => ?_, fun lam0 => ?_, ?_⟩
  · unfold eAxialFE eAxialAFERed
    rw [abs_of_neg hαQ]
    field_simp [ne_of_gt hβ1]
    ring
  · unfold lambda0Tricrit
    rw [hP0_sq]
    field_simp [ne_of_gt hβ1, ne_of_gt hβ2]
    ring
  · intro E_AF P_FE P_AFE lam0 hPlt hEd hPFEd hPAFEd hcoex hstatFE hstatAFE hstiffFE hstiffAFE
    -- Differentiate the coexistence identity `g_FE(l) = g_AFE(l)` at `lam0`:
    have hgFE_d : HasDerivAt (fun l => eAxialFE alpha_P beta1 l (P_FE l) - E_AF l * P_FE l)
        ((1 / 2) * (P_FE lam0) ^ 2 - deriv E_AF lam0 * P_FE lam0) lam0 := by
      unfold eAxialFE
      have h1 : HasDerivAt (fun l => ((alpha_P + l) / 2) * (P_FE l) ^ 2)
          ((1 / 2) * (P_FE lam0) ^ 2 + ((alpha_P + lam0) / 2) * (2 * P_FE lam0 * deriv P_FE lam0)) lam0 := by
        have ha : HasDerivAt (fun l => (alpha_P + l) / 2) (1 / 2) lam0 := by
          simpa using ((hasDerivAt_id lam0).const_add alpha_P).div_const 2
        have hp : HasDerivAt (fun l => (P_FE l) ^ 2) (2 * P_FE lam0 * deriv P_FE lam0) lam0 := by
          convert hPFEd.pow 2 using 1; ring
        exact ha.mul hp
      have h2 : HasDerivAt (fun l => (beta1 / 4) * (P_FE l) ^ 4)
          (beta1 * (P_FE lam0) ^ 3 * deriv P_FE lam0) lam0 := by
        convert (hPFEd.pow 4).const_mul (beta1 / 4) using 1; ring
      have h3 : HasDerivAt (fun l => E_AF l * P_FE l)
          (deriv E_AF lam0 * P_FE lam0 + E_AF lam0 * deriv P_FE lam0) lam0 :=
        hEd.mul hPFEd
      convert (h1.add h2).sub h3 using 1
      have hs : (alpha_P + lam0) * P_FE lam0 + beta1 * (P_FE lam0) ^ 3 = E_AF lam0 :=
        mem_of_mem_nhds hstatFE
      linarith [show ((alpha_P + lam0) * P_FE lam0 + beta1 * P_FE lam0 ^ 3 - E_AF lam0) * deriv P_FE lam0 = 0 by
        rw [hs, sub_self, zero_mul]]
    have hgAFE_d : HasDerivAt (fun l => eAxialAFERed alpha_P alpha_Q beta1 beta2 l (P_AFE l) - E_AF l * P_AFE l)
        ((1 / 2) * (P_AFE lam0) ^ 2 - deriv E_AF lam0 * P_AFE lam0) lam0 := by
      unfold eAxialAFERed
      have h1 : HasDerivAt (fun l => (1 / 2) * (alpha_P + l + (beta2 / beta1) * |alpha_Q|) * (P_AFE l) ^ 2)
          ((1 / 2) * (P_AFE lam0) ^ 2 +
            (1 / 2) * (alpha_P + lam0 + (beta2 / beta1) * |alpha_Q|) * (2 * P_AFE lam0 * deriv P_AFE lam0)) lam0 := by
        have ha : HasDerivAt (fun l => (1 / 2) * (alpha_P + l + (beta2 / beta1) * |alpha_Q|)) (1 / 2) lam0 := by
          have h0 : HasDerivAt (fun l => alpha_P + l + (beta2 / beta1) * |alpha_Q|) 1 lam0 := by
            simpa using ((hasDerivAt_id lam0).const_add alpha_P).add_const ((beta2 / beta1) * |alpha_Q|)
          convert h0.const_mul (1 / 2 : ℝ) using 1; ring
        have hp : HasDerivAt (fun l => (P_AFE l) ^ 2) (2 * P_AFE lam0 * deriv P_AFE lam0) lam0 := by
          convert hPAFEd.pow 2 using 1; ring
        exact ha.mul hp
      have h2 : HasDerivAt (fun l => ((beta2 ^ 2 - beta1 ^ 2) / (4 * beta1)) * (P_AFE l) ^ 4)
          (((beta2 ^ 2 - beta1 ^ 2) / beta1) * (P_AFE lam0) ^ 3 * deriv P_AFE lam0) lam0 := by
        convert (hPAFEd.pow 4).const_mul ((beta2 ^ 2 - beta1 ^ 2) / (4 * beta1)) using 1
        field_simp [ne_of_gt hβ1]; ring
      have h3 : HasDerivAt (fun l => E_AF l * P_AFE l)
          (deriv E_AF lam0 * P_AFE lam0 + E_AF lam0 * deriv P_AFE lam0) lam0 :=
        hEd.mul hPAFEd
      have h0 : HasDerivAt (fun l => -(alpha_Q ^ 2) / (4 * beta1) +
          (1 / 2) * (alpha_P + l + (beta2 / beta1) * |alpha_Q|) * (P_AFE l) ^ 2)
          ((1 / 2) * (P_AFE lam0) ^ 2 +
            (1 / 2) * (alpha_P + lam0 + (beta2 / beta1) * |alpha_Q|) * (2 * P_AFE lam0 * deriv P_AFE lam0)) lam0 :=
        h1.const_add _
      convert (h0.sub h2).sub h3 using 1
      have hs : (alpha_P + lam0 + (beta2 / beta1) * |alpha_Q|) * P_AFE lam0 -
          ((beta2 ^ 2 - beta1 ^ 2) / beta1) * (P_AFE lam0) ^ 3 = E_AF lam0 :=
        mem_of_mem_nhds hstatAFE
      have hzero : ((alpha_P + lam0 + (beta2 / beta1) * |alpha_Q|) * P_AFE lam0 -
          ((beta2 ^ 2 - beta1 ^ 2) / beta1) * P_AFE lam0 ^ 3 - E_AF lam0) * deriv P_AFE lam0 = 0 := by
        rw [hs, sub_self, zero_mul]
      linarith
    have hgFE_d' : HasDerivAt (fun l => eAxialAFERed alpha_P alpha_Q beta1 beta2 l (P_AFE l) - E_AF l * P_AFE l)
        ((1 / 2) * (P_FE lam0) ^ 2 - deriv E_AF lam0 * P_FE lam0) lam0 :=
      hgFE_d.congr_of_eventuallyEq (hcoex.mono fun _ h => h.symm)
    have hdeq := hgFE_d'.unique hgAFE_d
    have hPdiff : 0 < P_FE lam0 - P_AFE lam0 := sub_pos.mpr hPlt
    have hClap : deriv E_AF lam0 = (P_FE lam0 + P_AFE lam0) / 2 := by
      have h1 : (P_FE lam0 - P_AFE lam0) * deriv E_AF lam0 =
          (P_FE lam0 - P_AFE lam0) * ((P_FE lam0 + P_AFE lam0) / 2) := by linarith
      exact mul_left_cancel₀ (ne_of_gt hPdiff) h1
    -- Differentiate the two stationarity equations at `lam0`:
    have hsFE_d : HasDerivAt (fun l => (alpha_P + l) * P_FE l + beta1 * (P_FE l) ^ 3)
        (P_FE lam0 + ((alpha_P + lam0) + 3 * beta1 * (P_FE lam0) ^ 2) * deriv P_FE lam0) lam0 := by
      have ha : HasDerivAt (fun l => alpha_P + l) 1 lam0 := by simpa using (hasDerivAt_id lam0).const_add alpha_P
      have h1 := ha.mul hPFEd
      have h2 := (hPFEd.pow 3).const_mul beta1
      convert h1.add h2 using 1; ring
    have hsAFE_d : HasDerivAt (fun l => (alpha_P + l + (beta2 / beta1) * |alpha_Q|) * P_AFE l -
          ((beta2 ^ 2 - beta1 ^ 2) / beta1) * (P_AFE l) ^ 3)
        (P_AFE lam0 + ((alpha_P + lam0 + (beta2 / beta1) * |alpha_Q|) -
          3 * ((beta2 ^ 2 - beta1 ^ 2) / beta1) * (P_AFE lam0) ^ 2) * deriv P_AFE lam0) lam0 := by
      have ha : HasDerivAt (fun l => alpha_P + l + (beta2 / beta1) * |alpha_Q|) 1 lam0 := by
        simpa using ((hasDerivAt_id lam0).const_add alpha_P).add_const ((beta2 / beta1) * |alpha_Q|)
      have h1 := ha.mul hPAFEd
      have h2 := (hPAFEd.pow 3).const_mul ((beta2 ^ 2 - beta1 ^ 2) / beta1)
      convert h1.sub h2 using 1; ring
    have hsFE_d' := hsFE_d.congr_of_eventuallyEq (hstatFE.mono fun _ h => h.symm)
    have hsAFE_d' := hsAFE_d.congr_of_eventuallyEq (hstatAFE.mono fun _ h => h.symm)
    have hFE_eq := hsFE_d'.unique hEd
    have hAFE_eq := hsAFE_d'.unique hEd
    have hdPFE_neg : deriv P_FE lam0 < 0 := by nlinarith
    have hdPAFE_pos : 0 < deriv P_AFE lam0 := by nlinarith
    exact ⟨hClap, hdPFE_neg, hdPAFE_pos⟩

/-- Theorem 3(c)(ii), two-sided Maxwell coexistence shift enclosure Eq. (5.10) / `eq:thm3_afe`,
by integrating the Clapeyron law over `[0, λ₀]` with `P_FE` decreasing and `P_AFE` increasing. -/
theorem theorem3c_ii_afe_shift_enclosure {lam0 : ℝ} (hlam : 0 ≤ lam0)
    {E_AF P_FE P_AFE : ℝ → ℝ}
    (hderiv : ∀ l ∈ Set.Icc (0 : ℝ) lam0, HasDerivAt E_AF ((P_FE l + P_AFE l) / 2) l)
    (hPFE_anti : AntitoneOn P_FE (Set.Icc 0 lam0))
    (hPAFE_mono : MonotoneOn P_AFE (Set.Icc 0 lam0)) :
    (lam0 / 2) * (P_FE lam0 + P_AFE 0) ≤ E_AF lam0 - E_AF 0 ∧
    E_AF lam0 - E_AF 0 ≤ (lam0 / 2) * (P_FE 0 + P_AFE lam0) := by
  by_cases h0 : lam0 = 0
  · subst h0; simp
  have hpos : 0 < lam0 := lt_of_le_of_ne hlam (Ne.symm h0)
  have hcont : ContinuousOn E_AF (Set.Icc 0 lam0) :=
    fun l hl => (hderiv l hl).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ E_AF (Set.Ioo 0 lam0) :=
    fun l hl => (hderiv l (Set.Ioo_subset_Icc_self hl)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hcIoo, hMVT⟩ := exists_deriv_eq_slope E_AF hpos hcont hdiff
  have hcIcc : c ∈ Set.Icc (0 : ℝ) lam0 := Set.Ioo_subset_Icc_self hcIoo
  rw [(hderiv c hcIcc).deriv] at hMVT
  have hEq : E_AF lam0 - E_AF 0 = (lam0 / 2) * (P_FE c + P_AFE c) := by
    rw [sub_zero] at hMVT
    have h1 := (div_eq_iff (ne_of_gt hpos)).mp hMVT.symm
    linarith
  have hFE_lo : P_FE lam0 ≤ P_FE c := hPFE_anti hcIcc ⟨hlam, le_rfl⟩ hcIcc.2
  have hFE_hi : P_FE c ≤ P_FE 0 := hPFE_anti ⟨le_rfl, hlam⟩ hcIcc hcIcc.1
  have hAFE_lo : P_AFE 0 ≤ P_AFE c := hPAFE_mono ⟨le_rfl, hlam⟩ hcIcc hcIcc.1
  have hAFE_hi : P_AFE c ≤ P_AFE lam0 := hPAFE_mono hcIcc ⟨hlam, le_rfl⟩ hcIcc.2
  rw [hEq]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Theorem 3(c)(iii): Passive isothermal unloading recoverable-energy ceiling and exact
screened-capacitor displacement-work identity. -/
theorem theorem3c_iii_unloading_ceiling {alpha_P alpha_Q beta1 lam0 eps0 eps_b T P_max : ℝ}
    (_hβ1 : 0 < beta1) (hT : 0 ≤ T)
    {e_path E_path _P_path Pdot_path Eapp_path Eapp_dot : ℝ → ℝ}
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
      ((Eapp_path 0) ^ 2 - (Eapp_path T) ^ 2) := by
  intro W_rec W_term
  have hFTC_e : ∫ t in (0 : ℝ)..T, deriv e_path t = e_path T - e_path 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
      rw [Set.uIcc_of_le hT] at ht; exact he_deriv t ht) he_int
  have hmono : ∫ t in (0 : ℝ)..T, deriv e_path t ≤ ∫ t in (0 : ℝ)..T, E_path t * Pdot_path t :=
    intervalIntegral.integral_mono_on hT he_int hEP_int hdiss
  have hW_le : W_rec ≤ e_path 0 - eAFE0 alpha_Q beta1 := by
    dsimp [W_rec]; linarith
  have htop : e_path 0 - eAFE0 alpha_Q beta1 ≤
      ((alpha_P + lam0) / 2) * P_max ^ 2 + (beta1 / 4) * P_max ^ 4 + alpha_Q ^ 2 / (4 * beta1) := by
    unfold eAxialFE at hstart
    unfold eAFE0 at *
    have hneg : -(alpha_Q ^ 2) / (4 * beta1) = -(alpha_Q ^ 2 / (4 * beta1)) := by ring
    linarith
  have hFTC_Eapp : ∫ t in (0 : ℝ)..T, Eapp_path t * Eapp_dot t =
      (1 / 2) * ((Eapp_path T) ^ 2 - (Eapp_path 0) ^ 2) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s => (1 / 2 : ℝ) * (Eapp_path s) ^ 2) (Eapp_path t * Eapp_dot t) t := by
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      convert ((hEapp_deriv t ht).pow 2).const_mul (1 / 2 : ℝ) using 1; ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hEapp_int
    linarith
  have hWterm_eq : W_term = W_rec + (1 / 2) * eps0 * eps_b * (1 - eps0 * eps_b * lam0) *
      ((Eapp_path 0) ^ 2 - (Eapp_path T) ^ 2) := by
    have hsplit : (fun t => Eapp_path t * ((1 - eps0 * eps_b * lam0) * (Pdot_path t + eps0 * eps_b * Eapp_dot t))) =
        fun t => E_path t * Pdot_path t + (eps0 * eps_b * (1 - eps0 * eps_b * lam0)) * (Eapp_path t * Eapp_dot t) := by
      ext t; rw [hE_eff t]; ring
    dsimp [W_term, W_rec]
    rw [hsplit, intervalIntegral.integral_add hEP_int (hEapp_int.const_mul _),
      intervalIntegral.integral_const_mul, hFTC_Eapp]
    ring
  exact ⟨hW_le, htop, hWterm_eq⟩

end FerroelectricLimits.Theorem3
