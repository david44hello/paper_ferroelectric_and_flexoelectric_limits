-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FerroelectricLimits.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-!
# Proofs of Theorem 5 (3D Flexoelectric Coupling Ceiling, Christoffel–Lifshitz Stability, and Mechanical Writing)

Complete Lean 4 (`v4.37.1`) proofs of Theorem 5(a), 5(b), 5(c), and 5(d)(i)–(iii) (spinodal;
sharp-interface and diffuse-`H¹` mechanical-writing barriers are linked in `Theorem3Switching`
and assembled in `Paper.Statements`).

All proofs are complete and use only standard Lean foundations.
-/

@[expose] public section

namespace FerroelectricLimits.Theorem5

open scoped BigOperators Matrix Topology
open Filter MeasureTheory

/-! ## 1. Quadratic-Form, Real-Hermitian, and Schur-Complement Primitives -/

lemma conjTranspose_real {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Mᴴ = Mᵀ :=
  Matrix.conjTranspose_eq_transpose_of_trivial M

lemma isHermitian_iff_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.IsHermitian ↔ Mᵀ = M := by
  rw [Matrix.IsHermitian, conjTranspose_real]

lemma isHermitian_smul_real {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (c : ℝ) : (c • M).IsHermitian := by
  rw [isHermitian_iff_transpose] at hM ⊢
  simp [Matrix.transpose_smul, hM]

lemma quadForm_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : quadForm M 0 = 0 := by
  simp [quadForm]

lemma quadForm_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (v : Fin n → ℝ) :
    quadForm M (α • v) = α ^ 2 * quadForm M v := by
  simp [quadForm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  ring

lemma quadForm_add_matrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    quadForm (A + B) v = quadForm A v + quadForm B v := by
  simp [quadForm, Matrix.add_mulVec, dotProduct_add]

lemma quadForm_sub_matrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    quadForm (A - B) v = quadForm A v - quadForm B v := by
  simp [quadForm, Matrix.sub_mulVec, dotProduct_sub]

lemma quadForm_smul_matrix {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    quadForm (c • A) v = c * quadForm A v := by
  simp [quadForm, Matrix.smul_mulVec, dotProduct_smul]

lemma quadForm_conj {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    quadForm (Bᵀ * A * B) v = quadForm A (B.mulVec v) := by
  simp only [quadForm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

lemma dotProduct_mulVec_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (u v : Fin n → ℝ) :
    dotProduct u (M.mulVec v) = dotProduct v (M.mulVec u) := by
  have hT : Mᵀ = M := (isHermitian_iff_transpose M).mp hM
  calc
    dotProduct u (M.mulVec v) = dotProduct (Matrix.vecMul u M) v := Matrix.dotProduct_mulVec u M v
    _ = dotProduct (Mᵀ.mulVec u) v := by rw [Matrix.mulVec_transpose]
    _ = dotProduct (M.mulVec u) v := by rw [hT]
    _ = dotProduct v (M.mulVec u) := dotProduct_comm _ _

lemma quadForm_pos_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < quadForm M v := by
  have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hv
  simpa [quadForm] using h

lemma quadForm_nonneg_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (v : Fin n → ℝ) : 0 ≤ quadForm M v := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 v
  simpa [quadForm] using h

lemma quadForm_nonneg_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (v : Fin n → ℝ) : 0 ≤ quadForm M v :=
  quadForm_nonneg_of_posSemidef hM.posSemidef v

lemma eq_zero_of_quadForm_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {v : Fin n → ℝ} (hv : quadForm M v = 0) : v = 0 := by
  by_contra hne
  exact ne_of_gt (quadForm_pos_of_posDef hM hne) hv

lemma dotProduct_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma dotProduct_self_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < dotProduct v v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

lemma posDef_mul_inv_self {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) :
    D * D⁻¹ = 1 :=
  Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr (ne_of_gt hD.det_pos))

lemma posDef_inv_mul_self {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) :
    D⁻¹ * D = 1 :=
  Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr (ne_of_gt hD.det_pos))

lemma posDef_mulVec_inv_mulVec {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (v : Fin n → ℝ) : D.mulVec (D⁻¹.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, posDef_mul_inv_self hD, Matrix.one_mulVec]

lemma posDef_inv_mulVec_mulVec {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (v : Fin n → ℝ) : D⁻¹.mulVec (D.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, posDef_inv_mul_self hD, Matrix.one_mulVec]

lemma posDef_congr_inj {m n : ℕ} {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.PosDef)
    {S : Matrix (Fin m) (Fin n) ℝ} (hS : Function.Injective S.mulVec) :
    (Sᵀ * C * S).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [isHermitian_iff_transpose]
    have hT : Cᵀ = C := (isHermitian_iff_transpose C).mp hC.1
    simp [Matrix.transpose_mul, Matrix.mul_assoc, hT]
  · intro v hv
    have hSv : S.mulVec v ≠ 0 := fun h0 => hv (hS (by simpa using h0))
    have hpos := quadForm_pos_of_posDef hC hSv
    rw [← quadForm_conj] at hpos
    simpa [quadForm] using hpos

/-- Universal block Schur-complement square-completion identity for real symmetric `D ≻ 0`:
`xᵀ A x - 2 yᵀ B x + yᵀ D y = xᵀ (A - Bᵀ D⁻¹ B) x + (y - D⁻¹ B x)ᵀ D (y - D⁻¹ B x)`. -/
lemma schur_square_completion {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    {D : Matrix (Fin m) (Fin m) ℝ} (hD : D.PosDef)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    quadForm A x - 2 * dotProduct y (B.mulVec x) + quadForm D y =
      quadForm (A - Bᵀ * D⁻¹ * B) x + quadForm D (y - D⁻¹.mulVec (B.mulVec x)) := by
  set z : Fin m → ℝ := D⁻¹.mulVec (B.mulVec x)
  have hDz : D.mulVec z = B.mulVec x := posDef_mulVec_inv_mulVec hD (B.mulVec x)
  have hsym : dotProduct z (D.mulVec y) = dotProduct y (D.mulVec z) :=
    dotProduct_mulVec_symm hD.1 z y
  have h1 : quadForm D (y - z) =
      quadForm D y - 2 * dotProduct y (B.mulVec x) + quadForm D z := by
    simp only [quadForm, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
    rw [hsym, hDz]
    ring
  have h2 : quadForm D z = quadForm (Bᵀ * D⁻¹ * B) x := by
    rw [quadForm_conj]
    simp only [quadForm, z, hDz]
    rw [dotProduct_comm]
  rw [quadForm_sub_matrix, h1, h2]
  ring

/-- `A ⪯ B` iff `∀ v, vᵀ A v ≤ vᵀ B v` (for Hermitian `A, B`). -/
lemma loewnerLE_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    LoewnerLE A B ↔ ∀ v : Fin n → ℝ, quadForm A v ≤ quadForm B v := by
  constructor
  · intro h v
    have h0 := quadForm_nonneg_of_posSemidef h v
    rw [quadForm_sub_matrix] at h0
    linarith
  · intro h
    rw [LoewnerLE, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hB.sub hA, fun v => ?_⟩
    have hv := h v
    simpa [quadForm, Matrix.sub_mulVec, dotProduct_sub] using sub_nonneg.mpr hv

/-- Order reversal for inverses of positive-definite matrices: if `0 ≺ A ⪯ B`, then `B⁻¹ ⪯ A⁻¹`. -/
lemma posDef_inv_anti {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hle : LoewnerLE A B) :
    LoewnerLE B⁻¹ A⁻¹ := by
  rw [loewnerLE_iff hB.inv.1 hA.inv.1]
  intro y
  have hBA : ∀ x, quadForm A x ≤ quadForm B x :=
    (loewnerLE_iff hA.1 hB.1).mp hle
  set x := B⁻¹.mulVec y
  have hBx : B.mulVec x = y := posDef_mulVec_inv_mulVec hB y
  have h1 : quadForm A x ≤ quadForm B x := hBA x
  have h2 : quadForm B x = dotProduct y x := by
    simp only [quadForm, hBx, dotProduct_comm]
  have h3 : quadForm B⁻¹ y = dotProduct y x := rfl
  have hsq : 0 ≤ quadForm A (x - A⁻¹.mulVec y) := quadForm_nonneg_of_posDef hA _
  have hexp : quadForm A (x - A⁻¹.mulVec y) =
      quadForm A x - 2 * dotProduct y x + quadForm A⁻¹ y := by
    have hAx : A.mulVec (A⁻¹.mulVec y) = y := posDef_mulVec_inv_mulVec hA y
    have hsym : dotProduct (A⁻¹.mulVec y) (A.mulVec x) = dotProduct x y := by
      rw [dotProduct_mulVec_symm hA.1, hAx]
    have hAinv : dotProduct (A⁻¹.mulVec y) y = dotProduct y (A⁻¹.mulVec y) :=
      dotProduct_comm _ _
    simp only [quadForm, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hAx, hsym, hAinv,
      dotProduct_comm x y]
    ring
  linarith

/-! ## 2. Real Spectral Decomposition Helpers and `kappaSq` -/

lemma real_unitary_mul_transpose {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_real] using h

lemma real_unitary_transpose_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *
      (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have h := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_real] using h

lemma real_spectral_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal hM.eigenvalues *
      (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  have h := hM.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, conjTranspose_real,
    Matrix.mul_assoc] using h

lemma quadForm_conj_transpose {m n : ℕ} (D : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin m) ℝ) (v : Fin n → ℝ) :
    quadForm (U * D * Uᵀ) v = quadForm D (Uᵀ.mulVec v) := by
  have h := quadForm_conj D Uᵀ v
  simpa [Matrix.transpose_transpose] using h

lemma spectral_quadForm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (v : Fin n → ℝ) :
    quadForm M v = ∑ i : Fin n, hM.eigenvalues i *
      ((hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ.mulVec v i) ^ 2 := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set w : Fin n → ℝ := Uᵀ.mulVec v
  have h1 : quadForm M v = quadForm (Matrix.diagonal hM.eigenvalues) w := by
    conv_lhs => rw [real_spectral_eq hM]
    exact quadForm_conj_transpose (Matrix.diagonal hM.eigenvalues) U v
  rw [h1]
  simp only [quadForm, Matrix.mulVec_diagonal, dotProduct, sq]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma spectral_dotProduct {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (v : Fin n → ℝ) :
    dotProduct v v = ∑ i : Fin n,
      ((hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ.mulVec v i) ^ 2 := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have h1 : dotProduct v v = dotProduct (Uᵀ.mulVec v) (Uᵀ.mulVec v) := by
    have hq := quadForm_conj_transpose (1 : Matrix (Fin n) (Fin n) ℝ) U v
    rw [Matrix.mul_one, real_unitary_mul_transpose hM] at hq
    simpa [quadForm] using hq
  rw [h1]
  simp only [dotProduct, sq]

lemma spectral_eigenvector_quadForm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (i : Fin n) :
    let v := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).mulVec (Pi.single i 1)
    M.mulVec v = hM.eigenvalues i • v ∧ quadForm M v = hM.eigenvalues i ∧ dotProduct v v = 1 := by
  intro v
  set U : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUTv : Uᵀ.mulVec v = Pi.single i 1 := by
    dsimp [v, U]
    rw [Matrix.mulVec_mulVec, real_unitary_transpose_mul hM, Matrix.one_mulVec]
  have hMv : M.mulVec v = hM.eigenvalues i • v := by
    conv_lhs => rw [real_spectral_eq hM]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUTv]
    have hdiag : (Matrix.diagonal hM.eigenvalues).mulVec (Pi.single i 1) =
        hM.eigenvalues i • Pi.single i 1 := by
      ext j
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = i <;> simp [hj]
    rw [hdiag, Matrix.mulVec_smul]
  have hvv : dotProduct v v = 1 := by
    rw [spectral_dotProduct hM v]
    simp only [show (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ.mulVec v = Pi.single i 1 from hUTv]
    simp [Pi.single_apply]
  have hqv : quadForm M v = hM.eigenvalues i := by
    rw [quadForm, hMv, dotProduct_smul, smul_eq_mul, hvv, mul_one]
  exact ⟨hMv, hqv, hvv⟩

lemma kappaSq_bddAbove {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    BddAbove { r : ℝ | ∃ η : Fin n → ℝ, η ≠ 0 ∧
      r = quadForm A⁻¹ (M.mulVec η) / quadForm B η } := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, ?_⟩
    rintro r ⟨η, hne, _⟩
    exact False.elim (hne (Subsingleton.elim η 0))
  · have : NeZero n := ⟨hn⟩
    let lamMinB : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n => hB.1.eigenvalues i)
    have hlamMinB_pos : 0 < lamMinB := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hB.eigenvalues_pos i
    have hB_lower : ∀ η : Fin n → ℝ, lamMinB * dotProduct η η ≤ quadForm B η := by
      intro η
      rw [spectral_quadForm hB.1 η, spectral_dotProduct hB.1 η, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : lamMinB ≤ hB.1.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)
      nlinarith [sq_nonneg ((hB.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ.mulVec η i)]
    let Q : Matrix (Fin n) (Fin n) ℝ := Mᵀ * A⁻¹ * M
    have hQ_herm : Q.IsHermitian := by
      rw [isHermitian_iff_transpose]
      have hT : A⁻¹ᵀ = A⁻¹ := (isHermitian_iff_transpose A⁻¹).mp hA.inv.1
      simp [Q, Matrix.transpose_mul, Matrix.mul_assoc, hT]
    let lamMaxQ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n => hQ_herm.eigenvalues i)
    have hQ_upper : ∀ η : Fin n → ℝ, quadForm Q η ≤ lamMaxQ * dotProduct η η := by
      intro η
      rw [spectral_quadForm hQ_herm η, spectral_dotProduct hQ_herm η, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : hQ_herm.eigenvalues i ≤ lamMaxQ := Finset.le_sup' _ (Finset.mem_univ i)
      nlinarith [sq_nonneg ((hQ_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ.mulVec η i)]
    refine ⟨max 0 (lamMaxQ / lamMinB), ?_⟩
    rintro r ⟨η, hne, rfl⟩
    have hBpos : 0 < quadForm B η := quadForm_pos_of_posDef hB hne
    have hvv : 0 < dotProduct η η := dotProduct_self_pos hne
    have hQle : quadForm A⁻¹ (M.mulVec η) ≤ lamMaxQ * dotProduct η η := by
      simpa [Q, quadForm_conj] using hQ_upper η
    have hBle : lamMinB * dotProduct η η ≤ quadForm B η := hB_lower η
    have hQnn : 0 ≤ quadForm A⁻¹ (M.mulVec η) := quadForm_nonneg_of_posDef hA.inv _
    have hratio : quadForm A⁻¹ (M.mulVec η) / quadForm B η ≤ lamMaxQ / lamMinB := by
      rw [div_le_div_iff₀ hBpos hlamMinB_pos]
      have hlamMaxQ_nn : 0 ≤ lamMaxQ := by nlinarith
      nlinarith
    exact hratio.trans (le_max_right _ _)

lemma kappaSq_nonneg {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ kappaSq A B M := by
  let e0 : Fin n → ℝ := Pi.single 0 1
  have he0 : e0 ≠ 0 := by intro h; have := congrFun h 0; simp [e0] at this
  have hmem : quadForm A⁻¹ (M.mulVec e0) / quadForm B e0 ∈
      { r : ℝ | ∃ η : Fin n → ℝ, η ≠ 0 ∧ r = quadForm A⁻¹ (M.mulVec η) / quadForm B η } :=
    ⟨e0, he0, rfl⟩
  have hnn : 0 ≤ quadForm A⁻¹ (M.mulVec e0) / quadForm B e0 :=
    div_nonneg (quadForm_nonneg_of_posDef hA.inv _) (quadForm_nonneg_of_posDef hB _)
  exact hnn.trans (le_csSup (kappaSq_bddAbove hA hB M) hmem)

lemma quadForm_le_kappaSq_mul {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (M : Matrix (Fin m) (Fin n) ℝ) (η : Fin n → ℝ) :
    quadForm A⁻¹ (M.mulVec η) ≤ kappaSq A B M * quadForm B η := by
  by_cases hη : η = 0
  · subst hη; simp [quadForm]
  · have hBpos : 0 < quadForm B η := quadForm_pos_of_posDef hB hη
    have hmem : quadForm A⁻¹ (M.mulVec η) / quadForm B η ∈
        { r : ℝ | ∃ η' : Fin n → ℝ, η' ≠ 0 ∧ r = quadForm A⁻¹ (M.mulVec η') / quadForm B η' } :=
      ⟨η, hη, rfl⟩
    exact (div_le_iff₀ hBpos).mp (le_csSup (kappaSq_bddAbove hA hB M) hmem)

lemma kappaSq_le_iff {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (M : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) :
    kappaSq A B M ≤ c ↔ ∀ η : Fin n → ℝ, quadForm A⁻¹ (M.mulVec η) ≤ c * quadForm B η := by
  constructor
  · intro h η
    have h1 := quadForm_le_kappaSq_mul hA hB M η
    have h2 : 0 ≤ quadForm B η := quadForm_nonneg_of_posDef hB η
    nlinarith
  · intro h
    let e0 : Fin n → ℝ := Pi.single 0 1
    have he0 : e0 ≠ 0 := by intro h0; have := congrFun h0 0; simp [e0] at this
    refine csSup_le ⟨_, ⟨e0, he0, rfl⟩⟩ ?_
    rintro r ⟨η, hη, rfl⟩
    exact (div_le_iff₀ (quadForm_pos_of_posDef hB hη)).mpr (h η)

lemma posDefSqrt_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (posDefSqrt hA).IsHermitian := by
  rw [isHermitian_iff_transpose]
  simp only [posDefSqrt, Matrix.star_eq_conjTranspose, conjTranspose_real,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

lemma posDefSqrt_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    posDefSqrt hA * posDefSqrt hA = A := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  calc
    posDefSqrt hA * posDefSqrt hA
        = U * Matrix.diagonal (fun i => Real.sqrt (hA.1.eigenvalues i)) *
            (Uᵀ * U) * Matrix.diagonal (fun i => Real.sqrt (hA.1.eigenvalues i)) * Uᵀ := by
          simp [posDefSqrt, U, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => Real.sqrt (hA.1.eigenvalues i)) *
            Matrix.diagonal (fun i => Real.sqrt (hA.1.eigenvalues i))) * Uᵀ := by
          rw [real_unitary_transpose_mul hA.1, Matrix.mul_one]
          simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal hA.1.eigenvalues * Uᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext i
          exact Real.mul_self_sqrt (le_of_lt (hA.eigenvalues_pos i))
    _ = A := (real_spectral_eq hA.1).symm

lemma posDefSqrt_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (posDefSqrt hA).PosDef := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨posDefSqrt_isHermitian hA, fun v hv => ?_⟩
  set w : Fin n → ℝ := Uᵀ.mulVec v
  have hw : w ≠ 0 := by
    intro hw0; apply hv
    calc
      v = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec v := (Matrix.one_mulVec v).symm
      _ = (U * Uᵀ).mulVec v := by rw [real_unitary_mul_transpose hA.1]
      _ = U.mulVec w := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by simp [hw0]
  have h1 : quadForm (posDefSqrt hA) v =
      ∑ i : Fin n, Real.sqrt (hA.1.eigenvalues i) * (w i) ^ 2 := by
    have hq : quadForm (posDefSqrt hA) v =
        quadForm (Matrix.diagonal (fun i => Real.sqrt (hA.1.eigenvalues i))) w := by
      simpa [posDefSqrt, U, w, Matrix.star_eq_conjTranspose, conjTranspose_real] using
        quadForm_conj_transpose (Matrix.diagonal (fun i => Real.sqrt (hA.1.eigenvalues i))) U v
    rw [hq]
    simp only [quadForm, Matrix.mulVec_diagonal, dotProduct, sq]
    exact Finset.sum_congr rfl fun i _ => by ring
  change 0 < quadForm (posDefSqrt hA) v
  rw [h1]
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hw
  exact Finset.sum_pos' (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    ⟨i0, Finset.mem_univ _, mul_pos (Real.sqrt_pos.mpr (hA.eigenvalues_pos i0)) (sq_pos_of_ne_zero hi0)⟩

lemma posDefSqrt_inv_mul_mul_self {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    posDefSqrt hB.inv * B * posDefSqrt hB.inv = 1 := by
  have h1 : (posDefSqrt hB.inv * B * posDefSqrt hB.inv) * posDefSqrt hB.inv =
      1 * posDefSqrt hB.inv := by
    calc
      (posDefSqrt hB.inv * B * posDefSqrt hB.inv) * posDefSqrt hB.inv
          = posDefSqrt hB.inv * (B * (posDefSqrt hB.inv * posDefSqrt hB.inv)) := by
            simp [Matrix.mul_assoc]
      _ = posDefSqrt hB.inv * (B * B⁻¹) := by rw [posDefSqrt_mul_self hB.inv]
      _ = 1 * posDefSqrt hB.inv := by rw [posDef_mul_inv_self hB, Matrix.mul_one, Matrix.one_mul]
  have hdet : IsUnit (posDefSqrt hB.inv).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt (posDefSqrt_posDef hB.inv).det_pos)
  have hmul := congrArg (· * (posDefSqrt hB.inv)⁻¹) h1
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet] using hmul

/-- Exact identification of `kappaSq A B M` with `λ_max(A⁻¹/² M B⁻¹ Mᵀ A⁻¹/²)` (Eq. (5.1) / `eq:kappa_def`). -/
theorem kappaSq_eq_max_eigenvalue {m n : ℕ} [NeZero m] [NeZero n]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    let S : Matrix (Fin m) (Fin m) ℝ :=
      posDefSqrt hA.inv * M * B⁻¹ * Mᵀ * posDefSqrt hA.inv
    ∃ hS : S.IsHermitian, kappaSq A B M = maxEigenvalue hS := by
  intro S
  have hAinv_sqrt_T : (posDefSqrt hA.inv)ᵀ = posDefSqrt hA.inv :=
    (isHermitian_iff_transpose _).mp (posDefSqrt_isHermitian hA.inv)
  have hBinv_sqrt_T : (posDefSqrt hB.inv)ᵀ = posDefSqrt hB.inv :=
    (isHermitian_iff_transpose _).mp (posDefSqrt_isHermitian hB.inv)
  have hBinv_T : B⁻¹ᵀ = B⁻¹ := (isHermitian_iff_transpose _).mp hB.inv.1
  have hS : S.IsHermitian := by
    rw [isHermitian_iff_transpose]
    simp [S, Matrix.transpose_mul, Matrix.mul_assoc, hAinv_sqrt_T, hBinv_T]
  refine ⟨hS, ?_⟩
  let X : Matrix (Fin m) (Fin n) ℝ := posDefSqrt hA.inv * M * posDefSqrt hB.inv
  have hS_eq : S = X * Xᵀ := by
    calc
      S = posDefSqrt hA.inv * M * (posDefSqrt hB.inv * posDefSqrt hB.inv) * Mᵀ * posDefSqrt hA.inv := by
            rw [posDefSqrt_mul_self hB.inv]
      _ = X * Xᵀ := by
            simp [X, Matrix.transpose_mul, Matrix.mul_assoc, hAinv_sqrt_T, hBinv_sqrt_T]
  have hXTX : Xᵀ * X = posDefSqrt hB.inv * (Mᵀ * A⁻¹ * M) * posDefSqrt hB.inv := by
    calc
      Xᵀ * X = posDefSqrt hB.inv * Mᵀ * (posDefSqrt hA.inv * posDefSqrt hA.inv) * M * posDefSqrt hB.inv := by
            simp [X, Matrix.transpose_mul, Matrix.mul_assoc, hAinv_sqrt_T, hBinv_sqrt_T]
      _ = posDefSqrt hB.inv * (Mᵀ * A⁻¹ * M) * posDefSqrt hB.inv := by
            rw [posDefSqrt_mul_self hA.inv]; simp [Matrix.mul_assoc]
  have hmax_le : ∀ c : ℝ, maxEigenvalue hS ≤ c ↔ ∀ v : Fin m → ℝ, quadForm S v ≤ c * dotProduct v v := by
    intro c
    constructor
    · intro hc v
      rw [spectral_quadForm hS v, spectral_dotProduct hS v, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : hS.eigenvalues i ≤ c :=
        (le_ciSup (Set.finite_range _).bddAbove i).trans hc
      nlinarith [sq_nonneg ((hS.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ.mulVec v i)]
    · intro hv
      refine ciSup_le fun i => ?_
      have hspec := spectral_eigenvector_quadForm hS i
      have := hv ((hS.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ).mulVec (Pi.single i 1))
      rw [hspec.2.1, hspec.2.2, mul_one] at this
      exact this
  have hnorm_iff : ∀ c : ℝ, 0 ≤ c →
      ((∀ w : Fin n → ℝ, dotProduct (X.mulVec w) (X.mulVec w) ≤ c * dotProduct w w) ↔
       (∀ v : Fin m → ℝ, dotProduct (Xᵀ.mulVec v) (Xᵀ.mulVec v) ≤ c * dotProduct v v)) := by
    intro c hc
    have hdir : ∀ {p q : ℕ} (Y : Matrix (Fin p) (Fin q) ℝ),
        (∀ w : Fin q → ℝ, dotProduct (Y.mulVec w) (Y.mulVec w) ≤ c * dotProduct w w) →
        (∀ v : Fin p → ℝ, dotProduct (Yᵀ.mulVec v) (Yᵀ.mulVec v) ≤ c * dotProduct v v) := by
      intro p q Y hY v
      set u := Yᵀ.mulVec v
      have h1 : dotProduct u u = dotProduct v (Y.mulVec u) := by
        simp [u, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      have hCS : (dotProduct v (Y.mulVec u)) ^ 2 ≤ dotProduct v v * dotProduct (Y.mulVec u) (Y.mulVec u) := by
        simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (Y.mulVec u)
      have hYu : dotProduct (Y.mulVec u) (Y.mulVec u) ≤ c * dotProduct u u := hY u
      have hu_nn : 0 ≤ dotProduct u u := dotProduct_self_nonneg u
      have hv_nn : 0 ≤ dotProduct v v := dotProduct_self_nonneg v
      by_cases hu0 : dotProduct u u = 0
      · rw [hu0]; exact mul_nonneg hc hv_nn
      · have hu_pos : 0 < dotProduct u u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
        rw [← h1] at hCS
        have hmul : dotProduct u u * dotProduct u u ≤ (c * dotProduct v v) * dotProduct u u := by
          calc
            dotProduct u u * dotProduct u u = (dotProduct u u) ^ 2 := by ring
            _ ≤ dotProduct v v * dotProduct (Y.mulVec u) (Y.mulVec u) := hCS
            _ ≤ dotProduct v v * (c * dotProduct u u) := mul_le_mul_of_nonneg_left hYu hv_nn
            _ = (c * dotProduct v v) * dotProduct u u := by ring
        exact le_of_mul_le_mul_right hmul hu_pos
    exact ⟨hdir X, fun h => by simpa using hdir Xᵀ h⟩
  have hkappa_iff : ∀ c : ℝ,
      kappaSq A B M ≤ c ↔ ∀ w : Fin n → ℝ, dotProduct (X.mulVec w) (X.mulVec w) ≤ c * dotProduct w w := by
    intro c
    rw [kappaSq_le_iff hA hB M c]
    have hsqrt_inv := posDefSqrt_inv_mul_mul_self hB
    constructor
    · intro h w
      let η := (posDefSqrt hB.inv).mulVec w
      have hXw : dotProduct (X.mulVec w) (X.mulVec w) = quadForm A⁻¹ (M.mulVec η) := by
        calc
          dotProduct (X.mulVec w) (X.mulVec w) = quadForm (Xᵀ * X) w := by
            simpa [quadForm] using (quadForm_conj (1 : Matrix (Fin m) (Fin m) ℝ) X w).symm
          _ = quadForm (Mᵀ * A⁻¹ * M) η := by
            rw [hXTX]
            have hq := quadForm_conj (Mᵀ * A⁻¹ * M) (posDefSqrt hB.inv) w
            rwa [hBinv_sqrt_T] at hq
          _ = quadForm A⁻¹ (M.mulVec η) := quadForm_conj A⁻¹ M η
      have hBη : quadForm B η = dotProduct w w := by
        have hq := quadForm_conj B (posDefSqrt hB.inv) w
        rw [hBinv_sqrt_T, hsqrt_inv] at hq
        simpa [quadForm, η] using hq.symm
      rw [hXw, ← hBη]; exact h η
    · intro h η
      let w := (posDefSqrt hB.inv)⁻¹.mulVec η
      have hηw : (posDefSqrt hB.inv).mulVec w = η :=
        posDef_mulVec_inv_mulVec (posDefSqrt_posDef hB.inv) η
      have hXw : dotProduct (X.mulVec w) (X.mulVec w) = quadForm A⁻¹ (M.mulVec η) := by
        calc
          dotProduct (X.mulVec w) (X.mulVec w) = quadForm (Xᵀ * X) w := by
            simpa [quadForm] using (quadForm_conj (1 : Matrix (Fin m) (Fin m) ℝ) X w).symm
          _ = quadForm (Mᵀ * A⁻¹ * M) ((posDefSqrt hB.inv).mulVec w) := by
            rw [hXTX]
            have hq := quadForm_conj (Mᵀ * A⁻¹ * M) (posDefSqrt hB.inv) w
            rwa [hBinv_sqrt_T] at hq
          _ = quadForm A⁻¹ (M.mulVec η) := by rw [hηw, quadForm_conj]
      have hBη : quadForm B η = dotProduct w w := by
        have hq := quadForm_conj B (posDefSqrt hB.inv) w
        rw [hBinv_sqrt_T, hsqrt_inv, hηw] at hq
        simpa [quadForm] using hq.symm
      rw [← hXw, hBη]; exact h w
  have hS_quad : ∀ v, quadForm S v = dotProduct (Xᵀ.mulVec v) (Xᵀ.mulVec v) := by
    intro v; rw [hS_eq]
    have hq := quadForm_conj_transpose (1 : Matrix (Fin n) (Fin n) ℝ) X v
    simpa [quadForm] using hq
  have hmax_nn : 0 ≤ maxEigenvalue hS := by
    have hS_psd : S.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      exact ⟨hS, fun v => by
        change 0 ≤ quadForm S v
        rw [hS_quad]; exact dotProduct_self_nonneg _⟩
    exact (hS_psd.eigenvalues_nonneg 0).trans (le_ciSup (Set.finite_range _).bddAbove 0)
  have hk_nn : 0 ≤ kappaSq A B M := kappaSq_nonneg hA hB M
  apply le_antisymm
  · rw [hkappa_iff, hnorm_iff _ hmax_nn]
    intro v; rw [← hS_quad]; exact (hmax_le _).mp le_rfl v
  · rw [hmax_le]
    intro v; rw [hS_quad]; exact (hnorm_iff _ hk_nn).mp ((hkappa_iff _).mp le_rfl) v

/-! ## 3. Theorem 5(a): Pointwise Stability Equivalence -/

lemma epsTot_posDef (m : FlexoMaterialPoint) : m.epsTot.PosDef :=
  m.hEps_b.add m.hChi

lemma H_E_isHermitian (m : FlexoMaterialPoint) : m.H_E.IsHermitian := by
  have hchiT : m.chiᵀ = m.chi := (isHermitian_iff_transpose _).mp m.hChi.1
  have hterm : (m.fᵀ * m.chi * m.f).IsHermitian := by
    rw [isHermitian_iff_transpose]; simp [Matrix.transpose_mul, Matrix.mul_assoc, hchiT]
  exact m.hH.1.sub hterm

lemma H_D_isHermitian (m : FlexoMaterialPoint) : m.H_D.IsHermitian := by
  have hepsT : m.epsTot⁻¹ᵀ = m.epsTot⁻¹ := (isHermitian_iff_transpose _).mp (epsTot_posDef m).inv.1
  have hterm : (m.muᵀ * m.epsTot⁻¹ * m.mu).IsHermitian := by
    rw [isHermitian_iff_transpose]; simp [Matrix.transpose_mul, Matrix.mul_assoc, hepsT]
  exact (H_E_isHermitian m).add hterm

/-- Pointwise algebraic identity `H_D - H_E = μᵀ ε_tot⁻¹ μ`. -/
lemma H_D_sub_H_E (m : FlexoMaterialPoint) :
    m.H_D - m.H_E = m.muᵀ * m.epsTot⁻¹ * m.mu := by
  simp [FlexoMaterialPoint.H_D]

/-- Pointwise Loewner ordering `H_E ⪯ H_D ⪯ H` (unconditionally, from `ε_tot ≻ χ ≻ 0`). -/
lemma H_E_le_H_D_le_H (m : FlexoMaterialPoint) :
    LoewnerLE m.H_E m.H_D ∧ LoewnerLE m.H_D m.H := by
  constructor
  · rw [LoewnerLE, H_D_sub_H_E, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hepsT : m.epsTot⁻¹ᵀ = m.epsTot⁻¹ := (isHermitian_iff_transpose _).mp (epsTot_posDef m).inv.1
    refine ⟨?_, fun η => ?_⟩
    · rw [isHermitian_iff_transpose]; simp [Matrix.transpose_mul, Matrix.mul_assoc, hepsT]
    · have hnn := quadForm_nonneg_of_posDef (epsTot_posDef m).inv (m.mu.mulVec η)
      rw [← quadForm_conj] at hnn
      simpa [quadForm] using hnn
  · rw [loewnerLE_iff (H_D_isHermitian m) m.hH.1]
    intro η
    have hchi_le_eps : LoewnerLE m.chi m.epsTot := by
      rw [LoewnerLE, FlexoMaterialPoint.epsTot, add_sub_cancel_right]
      exact m.hEps_b.posSemidef
    have hinv_le : LoewnerLE m.epsTot⁻¹ m.chi⁻¹ :=
      posDef_inv_anti m.hChi (epsTot_posDef m) hchi_le_eps
    have h1 := (loewnerLE_iff (epsTot_posDef m).inv.1 m.hChi.inv.1).mp hinv_le (m.mu.mulVec η)
    have h2 : quadForm m.chi⁻¹ (m.mu.mulVec η) = quadForm (m.fᵀ * m.chi * m.f) η := by
      rw [quadForm_conj]
      simp only [FlexoMaterialPoint.mu, quadForm, ← Matrix.mulVec_mulVec]
      rw [posDef_inv_mulVec_mulVec m.hChi]
      simp [Matrix.dotProduct_mulVec, dotProduct_comm]
    have h3 : quadForm m.H_D η = quadForm m.H η - quadForm (m.fᵀ * m.chi * m.f) η +
        quadForm m.epsTot⁻¹ (m.mu.mulVec η) := by
      simp only [FlexoMaterialPoint.H_D, FlexoMaterialPoint.H_E, quadForm_add_matrix,
        quadForm_sub_matrix, quadForm_conj]
    linarith

/-- Pointwise Helmholtz square completion Eq. (A.2) / `eq:u_square`:
`u(ε, η, D) = ½ ε:C:ε + ½ η⋮H_E⋮η + ½ (D - μ⋮η) · ε_tot⁻¹ · (D - μ⋮η)`. -/
theorem helmholtzDensity_eq_square (m : FlexoMaterialPoint)
    (ε : Fin 6 → ℝ) (η : Fin 18 → ℝ) (D : Fin 3 → ℝ) :
    m.helmholtzDensity ε η D =
      (1 / 2) * quadForm m.C ε + (1 / 2) * quadForm m.H_E η +
      (1 / 2) * quadForm m.epsTot⁻¹ (D - m.mu.mulVec η) := by
  have heps := epsTot_posDef m
  have hquad_sub :
      quadForm m.epsTot⁻¹ (D - m.mu.mulVec η) =
        quadForm m.epsTot⁻¹ D - 2 * dotProduct D (m.epsTot⁻¹.mulVec (m.mu.mulVec η)) +
        quadForm m.epsTot⁻¹ (m.mu.mulVec η) := by
    have hsym := dotProduct_mulVec_symm heps.inv.1 (m.mu.mulVec η) D
    simp only [quadForm, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsym]
    ring
  have hHD : quadForm m.H_D η = quadForm m.H_E η + quadForm m.epsTot⁻¹ (m.mu.mulVec η) := by
    simp only [FlexoMaterialPoint.H_D, quadForm_add_matrix, quadForm_conj]
  simp only [FlexoMaterialPoint.helmholtzDensity, hHD, hquad_sub]
  ring

/-- Pointwise internal energy square completion at `E = 0`:
`½ ε:C:ε + ½ η⋮H⋮η - P·f⋮η + ½ P·χ⁻¹·P = ½ ε:C:ε + ½ η⋮H_E⋮η + ½ (P - χ f η)ᵀ χ⁻¹ (P - χ f η)`. -/
theorem internalEnergyDensity_eq_square (m : FlexoMaterialPoint)
    (ε : Fin 6 → ℝ) (η : Fin 18 → ℝ) (P : Fin 3 → ℝ) :
    m.internalEnergyDensity ε η P =
      (1 / 2) * quadForm m.C ε + (1 / 2) * quadForm m.H_E η +
      (1 / 2) * quadForm m.chi⁻¹ (P - m.chi.mulVec (m.f.mulVec η)) := by
  have h := schur_square_completion m.H m.f m.hChi.inv η P
  have hinv : (m.chi⁻¹)⁻¹ = m.chi := Matrix.nonsing_inv_nonsing_inv m.chi
    (isUnit_iff_ne_zero.mpr (ne_of_gt m.hChi.det_pos))
  rw [hinv] at h
  simp only [FlexoMaterialPoint.internalEnergyDensity, FlexoMaterialPoint.H_E]
  linarith

/-- Reusable finite-dimensional strict spectral criterion:
for `A ≻ 0`, `B ≻ 0`, `M`, `(B - Mᵀ A⁻¹ M).PosDef ↔ kappaSq A B M < 1`. -/
lemma schur_posDef_iff_kappaSq_lt_one {m n : ℕ} [NeZero m] [NeZero n]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    (B - Mᵀ * A⁻¹ * M).PosDef ↔ kappaSq A B M < 1 := by
  have hMT : (Mᵀ * A⁻¹ * M).IsHermitian := by
    rw [isHermitian_iff_transpose]
    have hT : A⁻¹ᵀ = A⁻¹ := (isHermitian_iff_transpose _).mp hA.inv.1
    simp [Matrix.transpose_mul, Matrix.mul_assoc, hT]
  constructor
  · intro hSchur
    obtain ⟨hS, hkeq⟩ := kappaSq_eq_max_eigenvalue hA hB M
    rw [hkeq]
    set S := posDefSqrt hA.inv * M * B⁻¹ * Mᵀ * posDefSqrt hA.inv
    have hlt : ∀ i : Fin m, hS.eigenvalues i < 1 := by
      intro i
      by_contra hge; push Not at hge
      have hspec := spectral_eigenvector_quadForm hS i
      set v := (hS.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ).mulVec (Pi.single i 1)
      let u : Fin m → ℝ := (posDefSqrt hA.inv).mulVec v
      let η : Fin n → ℝ := B⁻¹.mulVec (Mᵀ.mulVec u)
      have hST : (posDefSqrt hA.inv)ᵀ = posDefSqrt hA.inv :=
        (isHermitian_iff_transpose _).mp (posDefSqrt_isHermitian hA.inv)
      have hBη : quadForm B η = hS.eigenvalues i := by
        rw [← hspec.2.1]
        have hqS : quadForm S v = quadForm (M * B⁻¹ * Mᵀ) u := by
          have hq := quadForm_conj (M * B⁻¹ * Mᵀ) (posDefSqrt hA.inv) v
          rw [hST] at hq
          simpa [S, u, Matrix.mul_assoc] using hq
        rw [hqS]
        have hqM : quadForm (M * B⁻¹ * Mᵀ) u = quadForm B⁻¹ (Mᵀ.mulVec u) :=
          quadForm_conj_transpose B⁻¹ M u
        rw [hqM]
        calc
          quadForm B η = dotProduct η (B.mulVec (B⁻¹.mulVec (Mᵀ.mulVec u))) := rfl
          _ = dotProduct η (Mᵀ.mulVec u) := by rw [posDef_mulVec_inv_mulVec hB]
          _ = quadForm B⁻¹ (Mᵀ.mulVec u) := by
            simp only [η, quadForm]; exact dotProduct_comm _ _
      have hη_ne : η ≠ 0 := by intro h0; rw [h0, quadForm_zero] at hBη; linarith
      have hSpos : 0 < quadForm (B - Mᵀ * A⁻¹ * M) η := quadForm_pos_of_posDef hSchur hη_ne
      have hMη : quadForm A⁻¹ (M.mulVec η) = (hS.eigenvalues i) ^ 2 := by
        have h1 : (posDefSqrt hA.inv).mulVec (M.mulVec η) = S.mulVec v := by
          simp [S, u, η, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        have h2 : quadForm A⁻¹ (M.mulVec η) =
            dotProduct ((posDefSqrt hA.inv).mulVec (M.mulVec η))
              ((posDefSqrt hA.inv).mulVec (M.mulVec η)) := by
          have hq := quadForm_conj (1 : Matrix (Fin m) (Fin m) ℝ) (posDefSqrt hA.inv) (M.mulVec η)
          rw [hST, Matrix.mul_one, posDefSqrt_mul_self hA.inv] at hq
          simpa [quadForm] using hq
        calc
          quadForm A⁻¹ (M.mulVec η)
              = dotProduct (S.mulVec v) (S.mulVec v) := by rw [h2, h1]
          _ = (hS.eigenvalues i) ^ 2 * dotProduct v v := by
                rw [hspec.1, dotProduct_smul, smul_dotProduct]; ring
          _ = (hS.eigenvalues i) ^ 2 := by rw [hspec.2.2, mul_one]
      rw [quadForm_sub_matrix, quadForm_conj, hBη, hMη] at hSpos
      nlinarith
    have heq_sup : maxEigenvalue hS = Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues := by
      apply le_antisymm
      · exact ciSup_le fun i => Finset.le_sup' _ (Finset.mem_univ i)
      · rw [Finset.sup'_le_iff]; intro i _; exact le_ciSup (Set.finite_range _).bddAbove i
    rw [heq_sup, Finset.sup'_lt_iff]
    intro i _; exact hlt i
  · intro hk
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hB.1.sub hMT, fun η hη => ?_⟩
    have hle := quadForm_le_kappaSq_mul hA hB M η
    have hBpos : 0 < quadForm B η := quadForm_pos_of_posDef hB hη
    change 0 < quadForm (B - Mᵀ * A⁻¹ * M) η
    rw [quadForm_sub_matrix, quadForm_conj]
    nlinarith

/-- Pointwise Theorem 5(a) equivalences:
`(1) H_E ≻ 0` iff `(2) κ_P² < 1` iff `(3) H_D ≻ 0 ∧ κ_D² < 1` iff `(4) internalEnergyDensity > 0` for all `(ε, η, P) ≠ 0`. -/
theorem theorem5a_pointwise_equiv (m : FlexoMaterialPoint) :
    (m.H_E.PosDef ↔ m.kappaPSq < 1) ∧
    (m.H_E.PosDef ↔ m.H_D.PosDef ∧ m.kappaDSq < 1) ∧
    (m.H_E.PosDef ↔
      ∀ (ε : Fin 6 → ℝ) (η : Fin 18 → ℝ) (P : Fin 3 → ℝ),
        (ε ≠ 0 ∨ η ≠ 0 ∨ P ≠ 0) → 0 < m.internalEnergyDensity ε η P) := by
  have hinv_chi : (m.chi⁻¹)⁻¹ = m.chi :=
    Matrix.nonsing_inv_nonsing_inv m.chi (isUnit_iff_ne_zero.mpr (ne_of_gt m.hChi.det_pos))
  have h1 : m.H_E.PosDef ↔ m.kappaPSq < 1 := by
    have h := schur_posDef_iff_kappaSq_lt_one m.hChi.inv m.hH m.f
    rwa [hinv_chi] at h
  have h2 : m.H_E.PosDef ↔ m.H_D.PosDef ∧ m.kappaDSq < 1 := by
    constructor
    · intro hHE
      have hHD : m.H_D.PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨H_D_isHermitian m, fun η hη => ?_⟩
        have hle := (loewnerLE_iff (H_E_isHermitian m) (H_D_isHermitian m)).mp (H_E_le_H_D_le_H m).1 η
        change 0 < quadForm m.H_D η
        exact lt_of_lt_of_le (quadForm_pos_of_posDef hHE hη) hle
      refine ⟨hHD, ?_⟩
      have h := schur_posDef_iff_kappaSq_lt_one (epsTot_posDef m) hHD m.mu
      have hHE_eq : m.H_D - m.muᵀ * m.epsTot⁻¹ * m.mu = m.H_E := by
        simp [FlexoMaterialPoint.H_D]
      rw [hHE_eq] at h
      exact h.mp hHE
    · rintro ⟨hHD, hkD⟩
      have h := (schur_posDef_iff_kappaSq_lt_one (epsTot_posDef m) hHD m.mu).mpr hkD
      have hHE_eq : m.H_D - m.muᵀ * m.epsTot⁻¹ * m.mu = m.H_E := by
        simp [FlexoMaterialPoint.H_D]
      rwa [hHE_eq] at h
  have h3 : m.H_E.PosDef ↔
      ∀ (ε : Fin 6 → ℝ) (η : Fin 18 → ℝ) (P : Fin 3 → ℝ),
        (ε ≠ 0 ∨ η ≠ 0 ∨ P ≠ 0) → 0 < m.internalEnergyDensity ε η P := by
    constructor
    · intro hHE ε η P hne
      rw [internalEnergyDensity_eq_square]
      have hCnn := quadForm_nonneg_of_posDef m.hC ε
      have hHnn := quadForm_nonneg_of_posDef hHE η
      have hPnn := quadForm_nonneg_of_posDef m.hChi.inv (P - m.chi.mulVec (m.f.mulVec η))
      rcases hne with hε | hη | hP
      · linarith [quadForm_pos_of_posDef m.hC hε]
      · linarith [quadForm_pos_of_posDef hHE hη]
      · by_cases hη0 : η = 0
        · subst hη0
          simp only [Matrix.mulVec_zero, sub_zero]
          linarith [quadForm_pos_of_posDef m.hChi.inv hP]
        · linarith [quadForm_pos_of_posDef hHE hη0]
    · intro hpos
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨H_E_isHermitian m, fun η hη => ?_⟩
      have h := hpos 0 η (m.chi.mulVec (m.f.mulVec η)) (Or.inr (Or.inl hη))
      rw [internalEnergyDensity_eq_square] at h
      simp only [quadForm_zero, sub_self, mul_zero, zero_add, add_zero] at h
      change 0 < quadForm m.H_E η
      linarith
  exact ⟨h1, h2, h3⟩

/-- Pointwise coupling bounds under stability (`H_E ≻ 0`):
`0 ≤ κ_D² ≤ κ_P² < 1` and `H_D - H_E = μᵀ ε_tot⁻¹ μ ⪯ κ_D² H_D`. -/
theorem theorem5a_pointwise_bounds (m : FlexoMaterialPoint) (hHE : m.H_E.PosDef) :
    0 ≤ m.kappaDSq ∧ m.kappaDSq ≤ m.kappaPSq ∧ m.kappaPSq < 1 ∧
    LoewnerLE (m.H_D - m.H_E) (m.kappaDSq • m.H_D) := by
  have hHD : m.H_D.PosDef := ((theorem5a_pointwise_equiv m).2.1.mp hHE).1
  have hkP_lt : m.kappaPSq < 1 := (theorem5a_pointwise_equiv m).1.mp hHE
  have hkD_nn : 0 ≤ m.kappaDSq := kappaSq_nonneg (epsTot_posDef m) hHD m.mu
  have hinv_chi : (m.chi⁻¹)⁻¹ = m.chi :=
    Matrix.nonsing_inv_nonsing_inv m.chi (isUnit_iff_ne_zero.mpr (ne_of_gt m.hChi.det_pos))
  have hkD_le_kP : m.kappaDSq ≤ m.kappaPSq := by
    rw [FlexoMaterialPoint.kappaDSq, kappaSq_le_iff (epsTot_posDef m) hHD m.mu m.kappaPSq]
    intro η
    have hchi_le_eps : LoewnerLE m.chi m.epsTot := by
      rw [LoewnerLE, FlexoMaterialPoint.epsTot, add_sub_cancel_right]
      exact m.hEps_b.posSemidef
    have hinv_le : LoewnerLE m.epsTot⁻¹ m.chi⁻¹ :=
      posDef_inv_anti m.hChi (epsTot_posDef m) hchi_le_eps
    have hy_le_x : quadForm m.epsTot⁻¹ (m.mu.mulVec η) ≤ quadForm m.chi (m.f.mulVec η) := by
      have h1 := (loewnerLE_iff (epsTot_posDef m).inv.1 m.hChi.inv.1).mp hinv_le (m.mu.mulVec η)
      have h2 : quadForm m.chi⁻¹ (m.mu.mulVec η) = quadForm m.chi (m.f.mulVec η) := by
        simp only [FlexoMaterialPoint.mu, quadForm, ← Matrix.mulVec_mulVec]
        rw [posDef_inv_mulVec_mulVec m.hChi]
        simp [Matrix.dotProduct_mulVec, dotProduct_comm]
      linarith
    have hx_le_kPh : quadForm m.chi (m.f.mulVec η) ≤ m.kappaPSq * quadForm m.H η := by
      have h1 := quadForm_le_kappaSq_mul m.hChi.inv m.hH m.f η
      rwa [hinv_chi] at h1
    have hHD_eq : quadForm m.H_D η =
        quadForm m.H η - quadForm m.chi (m.f.mulVec η) + quadForm m.epsTot⁻¹ (m.mu.mulVec η) := by
      simp only [FlexoMaterialPoint.H_D, FlexoMaterialPoint.H_E, quadForm_add_matrix,
        quadForm_sub_matrix, quadForm_conj]
    have hHE_nn : 0 ≤ quadForm m.H η - quadForm m.chi (m.f.mulVec η) := by
      have := quadForm_nonneg_of_posDef hHE η
      simpa [FlexoMaterialPoint.H_E, quadForm_sub_matrix, quadForm_conj] using this
    rw [hHD_eq]
    nlinarith
  have hLoewner : LoewnerLE (m.H_D - m.H_E) (m.kappaDSq • m.H_D) := by
    rw [loewnerLE_iff ((H_D_isHermitian m).sub (H_E_isHermitian m))
      (isHermitian_smul_real (H_D_isHermitian m) m.kappaDSq)]
    intro η
    rw [H_D_sub_H_E, quadForm_conj, quadForm_smul_matrix]
    exact quadForm_le_kappaSq_mul (epsTot_posDef m) hHD m.mu η
  exact ⟨hkD_nn, hkD_le_kP, hkP_lt, hLoewner⟩

/-- Isotropic scalar relation in Theorem 5(a): `κ_D² = r κ_P² / (1 - (1 - r) κ_P²)`
where `r = χ / ε_tot ∈ (0, 1)`. -/
theorem theorem5a_isotropic_kappaDSq {eps_b chi H f : ℝ}
    (heps : 0 < eps_b) (hchi : 0 < chi) (hH : 0 < H) (hHE : 0 < H - f ^ 2 * chi) :
    let epsTot := eps_b + chi
    let r := chi / epsTot
    let kP2 := chi * f ^ 2 / H
    let mu := chi * f
    let H_D := (H - f ^ 2 * chi) + mu ^ 2 / epsTot
    let kD2 := mu ^ 2 / (epsTot * H_D)
    0 < r ∧ r < 1 ∧ kD2 = r * kP2 / (1 - (1 - r) * kP2) := by
  intro epsTot r kP2 mu H_D kD2
  have hepsTot : 0 < epsTot := by dsimp [epsTot]; linarith
  have hr_pos : 0 < r := div_pos hchi hepsTot
  have hr_lt : r < 1 := by
    dsimp [r, epsTot]; rw [div_lt_one hepsTot]; linarith
  have hHD_pos : 0 < H_D := by dsimp [H_D]; positivity
  refine ⟨hr_pos, hr_lt, ?_⟩
  have hden : 1 - (1 - r) * kP2 ≠ 0 := by
    have hkP_lt : kP2 < 1 := by dsimp [kP2]; rw [div_lt_one hH]; linarith
    have hkP_nn : 0 ≤ kP2 := by dsimp [kP2]; positivity
    nlinarith
  dsimp [kD2, H_D, mu, r, kP2, epsTot] at hden ⊢
  field_simp [ne_of_gt hepsTot, ne_of_gt hH, ne_of_gt hHD_pos, hden]
  ring

/-- Helper: for a bounded-above nonnegative a.e. function on a positive-measure `BoundedDomain`,
`essSupOn D.Ω f < 1` iff there exists a uniform margin `θ < 1` with `f x ≤ θ` a.e. -/
lemma essSupOn_lt_one_iff (D : BoundedDomain) {f : (Fin 3 → ℝ) → ℝ}
    (hf_nn : ∀ᵐ x ∂(volume.restrict D.Ω), 0 ≤ f x)
    (hf_bdd : ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict D.Ω), f x ≤ M) :
    essSupOn D.Ω f < 1 ↔ ∃ θ : ℝ, θ < 1 ∧ ∀ᵐ x ∂(volume.restrict D.Ω), f x ≤ θ := by
  have hne_meas : volume.restrict D.Ω ≠ 0 := by
    intro h0
    have hpos := D.volume_pos
    have : volume D.Ω = 0 := by simpa [Measure.restrict_eq_zero] using h0
    simp [this] at hpos
  have : (ae (volume.restrict D.Ω)).NeBot := MeasureTheory.ae_neBot.mpr hne_meas
  have hbdd_below : BddBelow { M : ℝ | ∀ᵐ x ∂(volume.restrict D.Ω), f x ≤ M } := by
    refine ⟨0, fun M hM => ?_⟩
    obtain ⟨x, hx1, hx2⟩ := (hf_nn.and hM).exists
    linarith
  constructor
  · intro hlt
    rw [essSupOn, csInf_lt_iff hbdd_below hf_bdd] at hlt
    obtain ⟨θ, hθ_mem, hθ_lt⟩ := hlt
    exact ⟨θ, hθ_lt, hθ_mem⟩
  · rintro ⟨θ, hθ_lt, hθ_ae⟩
    rw [essSupOn]
    exact lt_of_le_of_lt (csInf_le hbdd_below hθ_ae) hθ_lt

/-- Theorem 5(a), full uniform 4-way stability equivalence on a bounded domain `D` (TeX Theorem 5(a)):
assuming uniformly bounded, uniformly elliptic constitutive tensors `C, H, χ, f` a.e. on `D.Ω`,
the following four uniform conditions are equivalent:
(1) the local `(ε, η, P)` internal energy at `E = 0` is uniformly strictly positive definite a.e.,
(2) `essSupOn D.Ω κ_P² < 1`,
(3) `∃ δ > 0, H_E(x) ⪰ δ I` a.e.,
(4) `∃ δ' > 0, H_D(x) ⪰ δ' I` a.e. AND `essSupOn D.Ω κ_D² < 1`. -/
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
  intro P_int P_kP P_HE P_HD_kD
  have hne_meas : volume.restrict D.Ω ≠ 0 := by
    intro h0
    have hpos := D.volume_pos
    have : volume D.Ω = 0 := by simpa [Measure.restrict_eq_zero] using h0
    simp [this] at hpos
  have : (ae (volume.restrict D.Ω)).NeBot := MeasureTheory.ae_neBot.mpr hne_meas
  obtain ⟨mC, hmC⟩ := hC_lo
  obtain ⟨mH, hmH⟩ := hH_lo
  obtain ⟨MH, hMH_pos, hMH⟩ := hH_hi
  obtain ⟨Mchi, hMchi_pos, hMchi⟩ := hChi_hi
  obtain ⟨Mf, hMf_nn, hMf⟩ := hf_hi
  have hmC_pos : 0 < mC := by obtain ⟨x, hx⟩ := hmC.exists; exact hx.2.1
  have hmH_pos : 0 < mH := by obtain ⟨x, hx⟩ := hmH.exists; exact hx.2.1
  have hkP_nn : ∀ᵐ x ∂(volume.restrict D.Ω), 0 ≤ (mat x).kappaPSq :=
    Filter.Eventually.of_forall fun x => kappaSq_nonneg (mat x).hChi.inv (mat x).hH (mat x).f
  have hkP_bdd : ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict D.Ω), (mat x).kappaPSq ≤ M := by
    refine ⟨Mchi * Mf / mH, ?_⟩
    filter_upwards [hmH, hMchi, hMf] with x hxH hxChi hxf
    rw [FlexoMaterialPoint.kappaPSq, kappaSq_le_iff (mat x).hChi.inv (mat x).hH (mat x).f]
    intro η
    have hinv_chi : ((mat x).chi⁻¹)⁻¹ = (mat x).chi :=
      Matrix.nonsing_inv_nonsing_inv (mat x).chi (isUnit_iff_ne_zero.mpr (ne_of_gt (mat x).hChi.det_pos))
    rw [hinv_chi]
    have h1 := hxChi ((mat x).f.mulVec η)
    have h2 := hxf η
    have h3 := hxH.2.2 η
    have hle : quadForm (mat x).chi ((mat x).f.mulVec η) ≤ Mchi * Mf * dotProduct η η := by
      have := mul_le_mul_of_nonneg_left h2 (le_of_lt hMchi_pos)
      linarith
    have hdiv : Mchi * Mf * dotProduct η η ≤ (Mchi * Mf / mH) * quadForm (mat x).H η := by
      have hmul := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Mchi * Mf / mH by positivity)
      have hcalc : (Mchi * Mf / mH) * (mH * dotProduct η η) = Mchi * Mf * dotProduct η η := by
        field_simp [ne_of_gt hmH_pos]
      linarith
    exact hle.trans hdiv
  -- (1) `P_int ↔ P_HE`
  have h_int_HE : P_int ↔ P_HE := by
    constructor
    · rintro ⟨δ0, hδ0_pos, hδ0⟩
      refine ⟨δ0, ?_⟩
      filter_upwards [hδ0] with x hx
      refine ⟨H_E_isHermitian (mat x), hδ0_pos, fun η => ?_⟩
      have h1 := hx 0 η ((mat x).chi.mulVec ((mat x).f.mulVec η))
      rw [internalEnergyDensity_eq_square] at h1
      simp only [quadForm_zero, sub_self, mul_zero, zero_add, add_zero, dotProduct_zero] at h1
      have hPnn : 0 ≤ dotProduct ((mat x).chi.mulVec ((mat x).f.mulVec η))
          ((mat x).chi.mulVec ((mat x).f.mulVec η)) := dotProduct_self_nonneg _
      nlinarith
    · rintro ⟨δ, hδ⟩
      have hδ_pos : 0 < δ := by obtain ⟨x, hx⟩ := hδ.exists; exact hx.2.1
      let t : ℝ := δ / (δ + 2 * MH)
      have ht_pos : 0 < t := by dsimp [t]; positivity
      have ht_lt : t < 1 := by dsimp [t]; rw [div_lt_one (by linarith)]; linarith
      let δ0 : ℝ := min mC (min (δ / 2) (t / Mchi))
      have hδ0_pos : 0 < δ0 := by
        dsimp [δ0]
        exact lt_min hmC_pos (lt_min (by linarith) (div_pos ht_pos hMchi_pos))
      refine ⟨δ0, hδ0_pos, ?_⟩
      filter_upwards [hmC, hδ, hMH, hMchi] with x hxC hxHE hxMH hxChi
      intro ε η P
      rw [internalEnergyDensity_eq_square]
      have hC_ge : mC * dotProduct ε ε ≤ quadForm (mat x).C ε := hxC.2.2 ε
      have hHE_ge : δ * dotProduct η η ≤ quadForm (mat x).H_E η := hxHE.2.2 η
      -- `χ ⪯ Mchi I ⇒ χ⁻¹ ⪰ (1 / Mchi) I`:
      have hChi_le : LoewnerLE (mat x).chi (Mchi • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
        rw [loewnerLE_iff (mat x).hChi.1 (isHermitian_smul_real Matrix.isHermitian_one Mchi)]
        intro v; rw [quadForm_smul_matrix]; simpa [quadForm] using hxChi v
      have hMchi_pd : (Mchi • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨isHermitian_smul_real Matrix.isHermitian_one Mchi, fun v hv => ?_⟩
        simpa [Matrix.smul_mulVec, dotProduct_smul] using mul_pos hMchi_pos (dotProduct_self_pos hv)
      have hinv_ge := posDef_inv_anti (mat x).hChi hMchi_pd hChi_le
      have hMchi_inv : (Mchi • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = (1 / Mchi) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        refine Matrix.inv_eq_right_inv ?_
        ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply, ne_of_gt hMchi_pos]
      set v : Fin 3 → ℝ := (mat x).chi.mulVec ((mat x).f.mulVec η)
      have hq_inv : (1 / Mchi) * dotProduct (P - v) (P - v) ≤ quadForm (mat x).chi⁻¹ (P - v) := by
        have h := (loewnerLE_iff hMchi_pd.inv.1 (mat x).hChi.inv.1).mp hinv_ge (P - v)
        rw [hMchi_inv, quadForm_smul_matrix] at h
        simpa [quadForm] using h
      -- Bound `‖v‖² / Mchi ≤ vᵀ χ⁻¹ v = (f η)ᵀ χ (f η) ≤ ηᵀ H η ≤ MH ‖η‖²`:
      have hv_norm : (1 / Mchi) * dotProduct v v ≤ MH * dotProduct η η := by
        have h1 : (1 / Mchi) * dotProduct v v ≤ quadForm (mat x).chi⁻¹ v := by
          have h := (loewnerLE_iff hMchi_pd.inv.1 (mat x).hChi.inv.1).mp hinv_ge v
          rw [hMchi_inv, quadForm_smul_matrix] at h
          simpa [quadForm] using h
        have h2 : quadForm (mat x).chi⁻¹ v = quadForm (mat x).chi ((mat x).f.mulVec η) := by
          dsimp [v, quadForm]
          rw [posDef_inv_mulVec_mulVec (mat x).hChi, dotProduct_comm]
        have h3 : quadForm (mat x).chi ((mat x).f.mulVec η) ≤ quadForm (mat x).H η := by
          have hHE_nn : 0 ≤ quadForm (mat x).H_E η :=
            le_trans (mul_nonneg (le_of_lt hδ_pos) (dotProduct_self_nonneg η)) hHE_ge
          simp only [FlexoMaterialPoint.H_E, quadForm_sub_matrix, quadForm_conj] at hHE_nn
          linarith
        exact (h1.trans (h2.le.trans h3)).trans (hxMH η)
      -- Young's inequality: `‖P - v‖² ≥ t ‖P‖² - (t / (1 - t)) ‖v‖²`:
      have hyoung : t * dotProduct P P - (t / (1 - t)) * dotProduct v v ≤ dotProduct (P - v) (P - v) := by
        have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt
        have hsq : 0 ≤ dotProduct ((1 - t) • P - v) ((1 - t) • P - v) := dotProduct_self_nonneg _
        have hexp : dotProduct ((1 - t) • P - v) ((1 - t) • P - v) =
            (1 - t) ^ 2 * dotProduct P P - 2 * (1 - t) * dotProduct P v + dotProduct v v := by
          simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
            dotProduct_comm v P]; ring
        have hexp2 : dotProduct (P - v) (P - v) = dotProduct P P - 2 * dotProduct P v + dotProduct v v := by
          simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm v P]; ring
        have hmul : (1 - t) * (t * dotProduct P P - (t / (1 - t)) * dotProduct v v) ≤
            (1 - t) * dotProduct (P - v) (P - v) := by
          have hcalc : (1 - t) * (t * dotProduct P P - (t / (1 - t)) * dotProduct v v) =
              t * (1 - t) * dotProduct P P - t * dotProduct v v := by
            field_simp [ne_of_gt h1mt]
          rw [hcalc, hexp2]
          nlinarith [hexp, hsq]
        exact le_of_mul_le_mul_left hmul h1mt
      have ht_ratio : (t / (1 - t)) * MH = δ / 2 := by
        dsimp [t]; field_simp [ne_of_gt hδ_pos, ne_of_gt hMH_pos]; ring
      have hP_ge : (t / Mchi) * dotProduct P P - (δ / 2) * dotProduct η η ≤ quadForm (mat x).chi⁻¹ (P - v) := by
        have h1 : (1 / Mchi) * (t * dotProduct P P - (t / (1 - t)) * dotProduct v v) ≤
            quadForm (mat x).chi⁻¹ (P - v) :=
          (mul_le_mul_of_nonneg_left hyoung (by positivity)).trans hq_inv
        have h2 : (t / (1 - t)) * ((1 / Mchi) * dotProduct v v) ≤ (δ / 2) * dotProduct η η := by
          calc
            (t / (1 - t)) * ((1 / Mchi) * dotProduct v v)
                ≤ (t / (1 - t)) * (MH * dotProduct η η) :=
                  mul_le_mul_of_nonneg_left hv_norm (div_nonneg (le_of_lt ht_pos) (sub_nonneg.mpr (le_of_lt ht_lt)))
            _ = (δ / 2) * dotProduct η η := by rw [← mul_assoc, ht_ratio]
        have hrew : (1 / Mchi) * (t * dotProduct P P - (t / (1 - t)) * dotProduct v v) =
            (t / Mchi) * dotProduct P P - (t / (1 - t)) * ((1 / Mchi) * dotProduct v v) := by ring
        linarith
      have hδ0_C : δ0 ≤ mC := min_le_left _ _
      have hδ0_H : δ0 ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ0_P : δ0 ≤ t / Mchi := (min_le_right _ _).trans (min_le_right _ _)
      nlinarith [dotProduct_self_nonneg ε, dotProduct_self_nonneg η, dotProduct_self_nonneg P]
  -- (2) `P_HE ↔ P_kP`
  have h_HE_kP : P_HE ↔ P_kP := by
    rw [show P_kP ↔ ∃ θ : ℝ, θ < 1 ∧ ∀ᵐ x ∂(volume.restrict D.Ω), (mat x).kappaPSq ≤ θ from
      essSupOn_lt_one_iff D hkP_nn hkP_bdd]
    constructor
    · rintro ⟨δ, hδ⟩
      have hδ_pos : 0 < δ := by obtain ⟨x, hx⟩ := hδ.exists; exact hx.2.1
      refine ⟨1 - δ / MH, by linarith [div_pos hδ_pos hMH_pos], ?_⟩
      filter_upwards [hδ, hMH] with x hxHE hxMH
      rw [FlexoMaterialPoint.kappaPSq, kappaSq_le_iff (mat x).hChi.inv (mat x).hH (mat x).f]
      intro η
      have hinv_chi : ((mat x).chi⁻¹)⁻¹ = (mat x).chi :=
        Matrix.nonsing_inv_nonsing_inv (mat x).chi (isUnit_iff_ne_zero.mpr (ne_of_gt (mat x).hChi.det_pos))
      rw [hinv_chi]
      have hHE_eq : quadForm (mat x).H_E η = quadForm (mat x).H η - quadForm (mat x).chi ((mat x).f.mulVec η) := by
        simp [FlexoMaterialPoint.H_E, quadForm_sub_matrix, quadForm_conj]
      have h1 : δ * dotProduct η η ≤ quadForm (mat x).H_E η := hxHE.2.2 η
      have h2 : quadForm (mat x).H η ≤ MH * dotProduct η η := hxMH η
      have h3 : (δ / MH) * quadForm (mat x).H η ≤ δ * dotProduct η η := by
        have := mul_le_mul_of_nonneg_left h2 (div_nonneg (le_of_lt hδ_pos) (le_of_lt hMH_pos))
        have hcalc : (δ / MH) * (MH * dotProduct η η) = δ * dotProduct η η := by
          field_simp [ne_of_gt hMH_pos]
        linarith
      linarith
    · rintro ⟨θ, hθ_lt, hθ⟩
      refine ⟨(1 - θ) * mH, ?_⟩
      filter_upwards [hmH, hθ] with x hxH hxk
      refine ⟨H_E_isHermitian (mat x), mul_pos (sub_pos.mpr hθ_lt) hmH_pos, fun η => ?_⟩
      have hHE_eq : quadForm (mat x).H_E η = quadForm (mat x).H η - quadForm (mat x).chi ((mat x).f.mulVec η) := by
        simp [FlexoMaterialPoint.H_E, quadForm_sub_matrix, quadForm_conj]
      have hinv_chi : ((mat x).chi⁻¹)⁻¹ = (mat x).chi :=
        Matrix.nonsing_inv_nonsing_inv (mat x).chi (isUnit_iff_ne_zero.mpr (ne_of_gt (mat x).hChi.det_pos))
      have hq : quadForm (mat x).chi ((mat x).f.mulVec η) ≤ θ * quadForm (mat x).H η := by
        have h := (kappaSq_le_iff (mat x).hChi.inv (mat x).hH (mat x).f θ).mp hxk η
        rwa [hinv_chi] at h
      have hH_ge := hxH.2.2 η
      rw [hHE_eq]; nlinarith
  -- (3) `P_HE ↔ P_HD_kD`
  have h_HE_HD : P_HE ↔ P_HD_kD := by
    constructor
    · rintro ⟨δ, hδ⟩
      have hδ_pos : 0 < δ := by obtain ⟨x, hx⟩ := hδ.exists; exact hx.2.1
      have hHD_unif : ∀ᵐ x ∂(volume.restrict D.Ω), MatrixUniformPosDef (mat x).H_D δ := by
        filter_upwards [hδ] with x hxHE
        refine ⟨H_D_isHermitian (mat x), hδ_pos, fun η => ?_⟩
        have hle := (loewnerLE_iff (H_E_isHermitian (mat x)) (H_D_isHermitian (mat x))).mp
          (H_E_le_H_D_le_H (mat x)).1 η
        exact (hxHE.2.2 η).trans hle
      have hkD_nn : ∀ᵐ x ∂(volume.restrict D.Ω), 0 ≤ (mat x).kappaDSq := by
        filter_upwards [hHD_unif] with x hxD
        have hHD : (mat x).H_D.PosDef := by
          rw [Matrix.posDef_iff_dotProduct_mulVec]
          refine ⟨hxD.1, fun v hv => ?_⟩
          change 0 < quadForm (mat x).H_D v
          exact lt_of_lt_of_le (mul_pos hxD.2.1 (dotProduct_self_pos hv)) (hxD.2.2 v)
        exact kappaSq_nonneg (epsTot_posDef (mat x)) hHD (mat x).mu
      have hkD_le : ∀ᵐ x ∂(volume.restrict D.Ω), (mat x).kappaDSq ≤ 1 - δ / MH := by
        filter_upwards [hδ, hHD_unif, hMH] with x hxHE hxD hxMH
        have hHD : (mat x).H_D.PosDef := by
          rw [Matrix.posDef_iff_dotProduct_mulVec]
          refine ⟨hxD.1, fun v hv => ?_⟩
          change 0 < quadForm (mat x).H_D v
          exact lt_of_lt_of_le (mul_pos hxD.2.1 (dotProduct_self_pos hv)) (hxD.2.2 v)
        rw [FlexoMaterialPoint.kappaDSq, kappaSq_le_iff (epsTot_posDef (mat x)) hHD (mat x).mu]
        intro η
        have hHD_le_H := (loewnerLE_iff (H_D_isHermitian (mat x)) (mat x).hH.1).mp
          (H_E_le_H_D_le_H (mat x)).2 η
        have hHD_hi : quadForm (mat x).H_D η ≤ MH * dotProduct η η := hHD_le_H.trans (hxMH η)
        have hdiff : quadForm (mat x).epsTot⁻¹ ((mat x).mu.mulVec η) =
            quadForm (mat x).H_D η - quadForm (mat x).H_E η := by
          have := H_D_sub_H_E (mat x)
          have hq := congrArg (fun M => quadForm M η) this
          rw [quadForm_sub_matrix, quadForm_conj] at hq; linarith
        have h3 : (δ / MH) * quadForm (mat x).H_D η ≤ δ * dotProduct η η := by
          have := mul_le_mul_of_nonneg_left hHD_hi (div_nonneg (le_of_lt hδ_pos) (le_of_lt hMH_pos))
          have hcalc : (δ / MH) * (MH * dotProduct η η) = δ * dotProduct η η := by
            field_simp [ne_of_gt hMH_pos]
          linarith
        linarith [hxHE.2.2 η]
      refine ⟨⟨δ, hHD_unif⟩, ?_⟩
      exact (essSupOn_lt_one_iff D hkD_nn ⟨1 - δ / MH, hkD_le⟩).mpr
        ⟨1 - δ / MH, by linarith [div_pos hδ_pos hMH_pos], hkD_le⟩
    · rintro ⟨⟨δ', hδ'⟩, hkD_lt⟩
      have hδ'_pos : 0 < δ' := by obtain ⟨x, hx⟩ := hδ'.exists; exact hx.2.1
      have hkD_nn : ∀ᵐ x ∂(volume.restrict D.Ω), 0 ≤ (mat x).kappaDSq := by
        filter_upwards [hδ'] with x hxD
        have hHD : (mat x).H_D.PosDef := by
          rw [Matrix.posDef_iff_dotProduct_mulVec]
          refine ⟨hxD.1, fun v hv => ?_⟩
          change 0 < quadForm (mat x).H_D v
          exact lt_of_lt_of_le (mul_pos hxD.2.1 (dotProduct_self_pos hv)) (hxD.2.2 v)
        exact kappaSq_nonneg (epsTot_posDef (mat x)) hHD (mat x).mu
      have hkD_bdd : ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict D.Ω), (mat x).kappaDSq ≤ M := by
        refine ⟨Mchi * Mf / δ', ?_⟩
        filter_upwards [hδ', hMchi, hMf] with x hxD hxChi hxf
        have hHD : (mat x).H_D.PosDef := by
          rw [Matrix.posDef_iff_dotProduct_mulVec]
          refine ⟨hxD.1, fun v hv => ?_⟩
          change 0 < quadForm (mat x).H_D v
          exact lt_of_lt_of_le (mul_pos hxD.2.1 (dotProduct_self_pos hv)) (hxD.2.2 v)
        rw [FlexoMaterialPoint.kappaDSq, kappaSq_le_iff (epsTot_posDef (mat x)) hHD (mat x).mu]
        intro η
        have hchi_le_eps : LoewnerLE (mat x).chi (mat x).epsTot := by
          rw [LoewnerLE, FlexoMaterialPoint.epsTot, add_sub_cancel_right]
          exact (mat x).hEps_b.posSemidef
        have hinv_le := posDef_inv_anti (mat x).hChi (epsTot_posDef (mat x)) hchi_le_eps
        have h1 : quadForm (mat x).epsTot⁻¹ ((mat x).mu.mulVec η) ≤ quadForm (mat x).chi ((mat x).f.mulVec η) := by
          have h := (loewnerLE_iff (epsTot_posDef (mat x)).inv.1 (mat x).hChi.inv.1).mp hinv_le ((mat x).mu.mulVec η)
          have h2 : quadForm (mat x).chi⁻¹ ((mat x).mu.mulVec η) = quadForm (mat x).chi ((mat x).f.mulVec η) := by
            simp only [FlexoMaterialPoint.mu, quadForm, ← Matrix.mulVec_mulVec]
            rw [posDef_inv_mulVec_mulVec (mat x).hChi, dotProduct_comm]
          linarith
        have h2 := hxChi ((mat x).f.mulVec η)
        have h3 := hxf η
        have h4 := hxD.2.2 η
        have hle : quadForm (mat x).epsTot⁻¹ ((mat x).mu.mulVec η) ≤ Mchi * Mf * dotProduct η η := by
          have := mul_le_mul_of_nonneg_left h3 (le_of_lt hMchi_pos)
          linarith
        have hdiv : Mchi * Mf * dotProduct η η ≤ (Mchi * Mf / δ') * quadForm (mat x).H_D η := by
          have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ Mchi * Mf / δ' by positivity)
          have hcalc : (Mchi * Mf / δ') * (δ' * dotProduct η η) = Mchi * Mf * dotProduct η η := by
            field_simp [ne_of_gt hδ'_pos]
          linarith
        exact hle.trans hdiv
      obtain ⟨θ, hθ_lt, hθ⟩ := (essSupOn_lt_one_iff D hkD_nn hkD_bdd).mp hkD_lt
      refine ⟨(1 - θ) * δ', ?_⟩
      filter_upwards [hδ', hθ] with x hxD hxk
      have hHD : (mat x).H_D.PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨hxD.1, fun v hv => ?_⟩
        change 0 < quadForm (mat x).H_D v
        exact lt_of_lt_of_le (mul_pos hxD.2.1 (dotProduct_self_pos hv)) (hxD.2.2 v)
      refine ⟨H_E_isHermitian (mat x), mul_pos (sub_pos.mpr hθ_lt) hδ'_pos, fun η => ?_⟩
      have hq := (kappaSq_le_iff (epsTot_posDef (mat x)) hHD (mat x).mu θ).mp hxk η
      have hdiff : quadForm (mat x).epsTot⁻¹ ((mat x).mu.mulVec η) =
          quadForm (mat x).H_D η - quadForm (mat x).H_E η := by
        have := congrArg (fun M => quadForm M η) (H_D_sub_H_E (mat x))
        rw [quadForm_sub_matrix, quadForm_conj] at this; linarith
      have hHD_ge := hxD.2.2 η
      nlinarith
  exact ⟨h_int_HE, h_HE_kP, h_HE_HD⟩

/-! ## 4. Theorem 5(b): Universal 3D Displacement- & Load-Controlled Ceilings -/

lemma body_E_el_nonneg (B : FlexoBody) (u : B.Disp) : 0 ≤ B.E_el u :=
  integral_nonneg fun x => mul_nonneg (by norm_num) (quadForm_nonneg_of_posDef (B.mat x).hC _)

lemma body_E_SG_D_nonneg (B : FlexoBody) (hStab : B.UniformlyStable) (u : B.Disp) :
    0 ≤ B.E_SG_D u := by
  obtain ⟨_, ⟨δD, hδD⟩, _, _⟩ := hStab
  refine integral_nonneg_of_ae ?_
  filter_upwards [hδD] with x hx
  have hnn : 0 ≤ quadForm (B.mat x).H_D (B.eta u x) :=
    le_trans (mul_nonneg (le_of_lt hx.2.1) (dotProduct_self_nonneg _)) (hx.2.2 _)
  exact mul_nonneg (by norm_num) hnn

lemma body_U_helm_zero_D (B : FlexoBody) (u : B.Disp) :
    B.U_helm u (fun _ => 0) = B.E_el u + B.E_SG_D u := by
  have hpt : ∀ x, (B.mat x).helmholtzDensity (B.eps u x) (B.eta u x) 0 =
      (1 / 2 : ℝ) * quadForm (B.mat x).C (B.eps u x) +
      (1 / 2 : ℝ) * quadForm (B.mat x).H_D (B.eta u x) := by
    intro x; simp [FlexoMaterialPoint.helmholtzDensity, quadForm]
  simp only [FlexoBody.U_helm, hpt, FlexoBody.E_el, FlexoBody.E_SG_D]
  exact integral_add (B.integrable_el u) (B.integrable_sgD u)

lemma body_U_helm_ge_el_plus_sgD_sub_Skappa (B : FlexoBody) (hStab : B.UniformlyStable)
    (u : B.Disp) {D : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hD : D ∈ B.D_SC) :
    B.E_el u + B.E_SG_D u - B.S_kappa u ≤ B.U_helm u D := by
  obtain ⟨_, ⟨δD, hδD⟩, hkle, hklt⟩ := hStab
  have hU_eq : B.U_helm u D =
      B.E_el u +
      (∫ x in B.domain.Ω, (1 / 2 : ℝ) * quadForm (B.mat x).H_E (B.eta u x)) +
      (∫ x in B.domain.Ω, (1 / 2 : ℝ) * quadForm (B.mat x).epsTot⁻¹
        (D x - (B.mat x).mu.mulVec (B.eta u x))) := by
    have hpt : ∀ x, (B.mat x).helmholtzDensity (B.eps u x) (B.eta u x) (D x) =
        ((1 / 2 : ℝ) * quadForm (B.mat x).C (B.eps u x) +
         (1 / 2 : ℝ) * quadForm (B.mat x).H_E (B.eta u x)) +
        (1 / 2 : ℝ) * quadForm (B.mat x).epsTot⁻¹ (D x - (B.mat x).mu.mulVec (B.eta u x)) := by
      intro x; exact helmholtzDensity_eq_square (B.mat x) (B.eps u x) (B.eta u x) (D x)
    have hadd : Integrable (fun x =>
        (1 / 2 : ℝ) * quadForm (B.mat x).C (B.eps u x) +
        (1 / 2 : ℝ) * quadForm (B.mat x).H_E (B.eta u x)) (volume.restrict B.domain.Ω) :=
      (B.integrable_el u).add (B.integrable_sgE u)
    simp only [FlexoBody.U_helm, hpt, FlexoBody.E_el]
    rw [integral_add hadd (B.integrable_elec u D hD),
      integral_add (B.integrable_el u) (B.integrable_sgE u)]
  have helec_nn : 0 ≤ ∫ x in B.domain.Ω,
      (1 / 2 : ℝ) * quadForm (B.mat x).epsTot⁻¹ (D x - (B.mat x).mu.mulVec (B.eta u x)) :=
    integral_nonneg fun x =>
      mul_nonneg (by norm_num) (quadForm_nonneg_of_posDef (epsTot_posDef (B.mat x)).inv _)
  have hSG_ge : B.E_SG_D u - B.S_kappa u ≤
      ∫ x in B.domain.Ω, (1 / 2 : ℝ) * quadForm (B.mat x).H_E (B.eta u x) := by
    rw [FlexoBody.E_SG_D, FlexoBody.S_kappa,
      ← integral_sub (B.integrable_sgD u) (B.integrable_Skappa u)]
    refine integral_mono_ae ((B.integrable_sgD u).sub (B.integrable_Skappa u))
      (B.integrable_sgE u) ?_
    filter_upwards [hδD, hkle] with x hxD hxk
    have hHD : (B.mat x).H_D.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hxD.1, fun v hv => ?_⟩
      change 0 < quadForm (B.mat x).H_D v
      exact lt_of_lt_of_le (mul_pos hxD.2.1 (dotProduct_self_pos hv)) (hxD.2.2 v)
    have hHE : (B.mat x).H_E.PosDef :=
      (theorem5a_pointwise_equiv (B.mat x)).2.1.mpr ⟨hHD, lt_of_le_of_lt hxk hklt⟩
    have hLoew := (theorem5a_pointwise_bounds (B.mat x) hHE).2.2.2
    have hq := (loewnerLE_iff ((H_D_isHermitian (B.mat x)).sub (H_E_isHermitian (B.mat x)))
      (isHermitian_smul_real (H_D_isHermitian (B.mat x)) (B.mat x).kappaDSq)).mp hLoew (B.eta u x)
    rw [quadForm_sub_matrix, quadForm_smul_matrix] at hq
    linarith
  linarith

lemma body_S_kappa_le_kappaMaxSq_mul (B : FlexoBody) (hStab : B.UniformlyStable)
    (u : B.Disp) :
    B.S_kappa u ≤ B.kappaMaxSq * B.E_SG_D u := by
  obtain ⟨_, ⟨δD, hδD⟩, hkle, _⟩ := hStab
  rw [FlexoBody.S_kappa, FlexoBody.E_SG_D, ← integral_const_mul]
  refine integral_mono_ae (B.integrable_Skappa u) ((B.integrable_sgD u).const_mul B.kappaMaxSq) ?_
  filter_upwards [hδD, hkle] with x hxD hxk
  have hnn : 0 ≤ quadForm (B.mat x).H_D (B.eta u x) :=
    le_trans (mul_nonneg (le_of_lt hxD.2.1) (dotProduct_self_nonneg _)) (hxD.2.2 _)
  nlinarith

lemma body_S_kappa_nonneg (B : FlexoBody) (hStab : B.UniformlyStable) (u : B.Disp) :
    0 ≤ B.S_kappa u := by
  obtain ⟨_, ⟨δD, hδD⟩, hkle, _⟩ := hStab
  refine integral_nonneg_of_ae ?_
  filter_upwards [hδD, hkle] with x hxD _
  have hHD : (B.mat x).H_D.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hxD.1, fun v hv => ?_⟩
    change 0 < quadForm (B.mat x).H_D v
    exact lt_of_lt_of_le (mul_pos hxD.2.1 (dotProduct_self_pos hv)) (hxD.2.2 v)
  have hk_nn := kappaSq_nonneg (epsTot_posDef (B.mat x)) hHD (B.mat x).mu
  have hnn := quadForm_nonneg_of_posDef hHD (B.eta u x)
  exact mul_nonneg (mul_nonneg (by norm_num) hk_nn) hnn

lemma body_kappaMaxSq_nonneg (B : FlexoBody) (hStab : B.UniformlyStable) :
    0 ≤ B.kappaMaxSq := by
  obtain ⟨_, ⟨δD, hδD⟩, hkle, _⟩ := hStab
  have hne : volume.restrict B.domain.Ω ≠ 0 := by
    intro h0
    have hpos := B.domain.volume_pos
    have : volume B.domain.Ω = 0 := by simpa [Measure.restrict_eq_zero] using h0
    simp [this] at hpos
  have : (ae (volume.restrict B.domain.Ω)).NeBot := MeasureTheory.ae_neBot.mpr hne
  obtain ⟨x, hxD, hxk⟩ := (hδD.and hkle).exists
  have hHD : (B.mat x).H_D.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hxD.1, fun v hv => ?_⟩
    change 0 < quadForm (B.mat x).H_D v
    exact lt_of_lt_of_le (mul_pos hxD.2.1 (dotProduct_self_pos hv)) (hxD.2.2 v)
  exact (kappaSq_nonneg (epsTot_posDef (B.mat x)) hHD (B.mat x).mu).trans hxk

/-- Theorem 5(b), multiplicative displacement-controlled energy bound Eq. (5.2) / `eq:thm5_mult`,
holding universally (including `U_OC = 0` and with arbitrary nonnegative exterior stray-field energy `E_ext`). -/
theorem theorem5b_displacement_mult (B : FlexoBody) (hStab : B.UniformlyStable)
    (E_ext : ((Fin 3 → ℝ) → (Fin 3 → ℝ)) → ℝ)
    (M : FlexoDispMinAttainment B E_ext) :
    let U_SC := B.U_helm M.u_SC M.D_SC_min + E_ext M.D_SC_min
    let U_OC := B.U_helm M.u_OC M.D_OC_min + E_ext M.D_OC_min
    0 ≤ U_OC - U_SC ∧
    U_OC - U_SC ≤ B.S_kappa M.u_SC ∧
    B.S_kappa M.u_SC ≤ B.kappaMaxSq * B.E_SG_D M.u_SC := by
  intro U_SC U_OC
  have hSC_le_OC : U_SC ≤ U_OC := M.isMin_SC M.u_OC M.D_OC_min (B.D_OC_sub_SC M.D_OC_mem)
  have hOC_le_ES : U_OC ≤ B.E_el M.u_SC + B.E_SG_D M.u_SC := by
    have h1 := M.isMin_OC M.u_SC (fun _ => 0) B.zero_mem_D_OC
    rw [body_U_helm_zero_D, M.E_ext_zero, add_zero] at h1
    exact h1
  have hSC_ge : B.E_el M.u_SC + B.E_SG_D M.u_SC - B.S_kappa M.u_SC ≤ U_SC := by
    have h1 := body_U_helm_ge_el_plus_sgD_sub_Skappa B hStab M.u_SC M.D_SC_mem
    have h2 := M.E_ext_nonneg M.D_SC_min M.D_SC_mem
    dsimp [U_SC]; linarith
  exact ⟨by linarith, by linarith, body_S_kappa_le_kappaMaxSq_mul B hStab M.u_SC⟩

lemma body_E_el_pos_of_U_OC_pos (B : FlexoBody)
    (E_ext : ((Fin 3 → ℝ) → (Fin 3 → ℝ)) → ℝ)
    (M : FlexoDispMinAttainment B E_ext)
    (hOC_pos : 0 < B.U_helm M.u_OC M.D_OC_min + E_ext M.D_OC_min) :
    0 < B.E_el M.u_SC := by
  by_contra hle; push Not at hle
  have hE0 : B.E_el M.u_SC = 0 := le_antisymm hle (body_E_el_nonneg B M.u_SC)
  have hae0 : ∀ᵐ x ∂(volume.restrict B.domain.Ω),
      (1 / 2 : ℝ) * quadForm (B.mat x).C (B.eps M.u_SC x) = 0 := by
    have hnn : 0 ≤ᵐ[volume.restrict B.domain.Ω]
        fun x => (1 / 2 : ℝ) * quadForm (B.mat x).C (B.eps M.u_SC x) :=
      Filter.Eventually.of_forall fun x =>
        mul_nonneg (by norm_num) (quadForm_nonneg_of_posDef (B.mat x).hC _)
    exact (integral_eq_zero_iff_of_nonneg_ae hnn (B.integrable_el M.u_SC)).mp hE0
  have heps0 : ∀ᵐ x ∂(volume.restrict B.domain.Ω), B.eps M.u_SC x = 0 := by
    filter_upwards [hae0] with x hx
    exact eq_zero_of_quadForm_eq_zero (B.mat x).hC (by linarith)
  have heta0 : ∀ᵐ x ∂(volume.restrict B.domain.Ω), B.eta M.u_SC x = 0 :=
    B.eta_zero_of_eps_zero M.u_SC heps0
  have hS0 : B.E_SG_D M.u_SC = 0 := by
    rw [FlexoBody.E_SG_D]
    have hfun : (fun x => (1 / 2 : ℝ) * quadForm (B.mat x).H_D (B.eta M.u_SC x)) =ᵐ[volume.restrict B.domain.Ω]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [heta0] with x hx; simp [hx, quadForm]
    rw [integral_congr_ae hfun, integral_zero]
  have hOC_le : B.U_helm M.u_OC M.D_OC_min + E_ext M.D_OC_min ≤ B.E_el M.u_SC + B.E_SG_D M.u_SC := by
    have h1 := M.isMin_OC M.u_SC (fun _ => 0) B.zero_mem_D_OC
    rwa [body_U_helm_zero_D, M.E_ext_zero, add_zero] at h1
  linarith

/-- Theorem 5(b), universal 3D displacement-controlled flexoelectric coupling ceiling Eq. (5.3) / `eq:thm5_keff`,
including exterior stray fields, strict inequality `< κ_max²` when `κ_max² > 0`, and `θ_SG` / `R` identity. -/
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
  intro U_SC U_OC E S S_k k_eff2
  have hE_pos : 0 < E := body_E_el_pos_of_U_OC_pos B E_ext M hOC_pos
  have hS_nn : 0 ≤ S := body_E_SG_D_nonneg B hStab M.u_SC
  have hES_pos : 0 < E + S := by linarith
  have hmult := theorem5b_displacement_mult B hStab E_ext M
  have hSk_nn : 0 ≤ S_k := body_S_kappa_nonneg B hStab M.u_SC
  have hkm_lt : B.kappaMaxSq < 1 := hStab.2.2.2
  have hSC_ge : E + S - S_k ≤ U_SC := by
    have h1 := body_U_helm_ge_el_plus_sgD_sub_Skappa B hStab M.u_SC M.D_SC_mem
    have h2 := M.E_ext_nonneg M.D_SC_min M.D_SC_mem
    dsimp [U_SC, E, S, S_k]; linarith
  have hESSk_pos : 0 < E + S - S_k := by
    have h1 : S_k ≤ B.kappaMaxSq * S := hmult.2.2
    nlinarith
  have hstep1 : k_eff2 ≤ S_k / (E + S) := by
    have hOC_ne : U_OC ≠ 0 := ne_of_gt hOC_pos
    have hkeq : k_eff2 = (U_OC - U_SC) / U_OC := by
      dsimp [k_eff2]; field_simp [hOC_ne]
    rw [hkeq, div_le_div_iff₀ hOC_pos hES_pos]
    have hA_le : U_OC - U_SC ≤ S_k := hmult.2.1
    nlinarith
  have hstep2 : S_k / (E + S) ≤ B.kappaMaxSq * B.thetaSG M.u_SC := by
    have : B.kappaMaxSq * B.thetaSG M.u_SC = (B.kappaMaxSq * S) / (E + S) := by
      dsimp [FlexoBody.thetaSG, E, S]; ring
    rw [this]
    exact div_le_div_of_nonneg_right hmult.2.2 (le_of_lt hES_pos)
  have hstep3 : B.kappaMaxSq * B.thetaSG M.u_SC =
      (B.kappaMaxSq * l_SG ^ 2 * B.ratioR l_SG M.u_SC) / (1 + l_SG ^ 2 * B.ratioR l_SG M.u_SC) := by
    dsimp [FlexoBody.thetaSG, FlexoBody.ratioR, E, S]
    have hl2 : l_SG ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hl_SG)
    have hEne : B.E_el M.u_SC ≠ 0 := ne_of_gt hE_pos
    have hden1 : B.E_el M.u_SC + B.E_SG_D M.u_SC ≠ 0 := ne_of_gt hES_pos
    have hden2 : 1 + l_SG ^ 2 * (B.E_SG_D M.u_SC / (l_SG ^ 2 * B.E_el M.u_SC)) ≠ 0 := by
      have : 0 ≤ l_SG ^ 2 * (B.E_SG_D M.u_SC / (l_SG ^ 2 * B.E_el M.u_SC)) := by positivity
      linarith
    field_simp [hl2, hEne, hden1, hden2]
  have htheta_lt : B.thetaSG M.u_SC < 1 := by
    dsimp [FlexoBody.thetaSG]; rw [div_lt_one hES_pos]; linarith
  have hkm_nn : 0 ≤ B.kappaMaxSq := body_kappaMaxSq_nonneg B hStab
  have hstep4 : B.kappaMaxSq * B.thetaSG M.u_SC ≤ B.kappaMaxSq := by nlinarith
  have hstrict : 0 < B.kappaMaxSq → k_eff2 < B.kappaMaxSq := fun hkp => by
    have hlt : B.kappaMaxSq * B.thetaSG M.u_SC < B.kappaMaxSq := by nlinarith
    exact lt_of_le_of_lt (hstep1.trans hstep2) hlt
  exact ⟨hE_pos, hstep1, hstep2, hstep3, hstep4, hkm_lt, hstrict⟩

/-- Theorem 5(b), strict positivity of load-controlled `W_SC` for any nonzero load `ℓ ≠ 0`:
if `∃ u₀, L.load u₀ ≠ 0`, then `0 < W_SC` automatically (eliminating the need to assume `W_SC > 0`). -/
theorem theorem5b_load_W_SC_pos (B : FlexoBody) (hStab : B.UniformlyStable)
    (E_ext : ((Fin 3 → ℝ) → (Fin 3 → ℝ)) → ℝ)
    (L : FlexoLoadAttainment B E_ext)
    (hload_ne : ∃ u0 : B.Disp, L.load u0 ≠ 0) :
    0 < L.load L.u_SC - (B.U_helm L.u_SC L.D_SC_max + E_ext L.D_SC_max) := by
  obtain ⟨u0, hu0⟩ := hload_ne
  set W_SC := L.load L.u_SC - (B.U_helm L.u_SC L.D_SC_max + E_ext L.D_SC_max)
  set E0 := B.E_el u0 + B.E_SG_D u0
  have hE0_nn : 0 ≤ E0 := add_nonneg (body_E_el_nonneg B u0) (body_E_SG_D_nonneg B hStab u0)
  have hU_zero : ∀ α : ℝ, B.U_helm (L.smulDisp α u0) (fun _ => 0) = α ^ 2 * E0 := by
    intro α
    rw [body_U_helm_zero_D]
    have hEα : B.E_el (L.smulDisp α u0) = α ^ 2 * B.E_el u0 := by
      simp only [FlexoBody.E_el, L.eps_smul, quadForm_smul]
      rw [← integral_const_mul]; congr 1; ext x; ring
    have hSα : B.E_SG_D (L.smulDisp α u0) = α ^ 2 * B.E_SG_D u0 := by
      simp only [FlexoBody.E_SG_D, L.eta_smul, quadForm_smul]
      rw [← integral_const_mul]; congr 1; ext x; ring
    rw [hEα, hSα]; dsimp [E0]; ring
  have htest : ∀ α : ℝ, α * L.load u0 - α ^ 2 * E0 ≤ W_SC := by
    intro α
    have h := L.isMax_SC (L.smulDisp α u0) (fun _ => 0) (B.D_OC_sub_SC B.zero_mem_D_OC)
    rw [L.load_smul, hU_zero α, L.E_ext_zero, add_zero] at h
    exact h
  by_cases hE0_zero : E0 = 0
  · exfalso
    have h := htest ((W_SC + 1) / L.load u0)
    rw [hE0_zero, mul_zero, sub_zero, div_mul_cancel₀ _ hu0] at h
    linarith
  · have hE0_pos : 0 < E0 := lt_of_le_of_ne hE0_nn (Ne.symm hE0_zero)
    have h := htest (L.load u0 / (2 * E0))
    have hcalc : (L.load u0 / (2 * E0)) * L.load u0 - (L.load u0 / (2 * E0)) ^ 2 * E0 =
        (L.load u0) ^ 2 / (4 * E0) := by
      field_simp [ne_of_gt hE0_pos]; ring
    rw [hcalc] at h
    exact lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero hu0) (by linarith)) h

/-- Theorem 5(b), load-controlled universal 3D flexoelectric coupling ceiling:
for any nonzero load (`∃ u₀, L.load u₀ ≠ 0`), `W_SC > 0` and
`1 - W_OC / W_SC ≤ S_κ / (E + S) ≤ κ_max² θ_SG(u_SC) ≤ κ_max² < 1`. -/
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
  have hSC_pos : 0 < L.load L.u_SC - (B.U_helm L.u_SC L.D_SC_max + E_ext L.D_SC_max) :=
    theorem5b_load_W_SC_pos B hStab E_ext L hload_ne
  intro W_SC W_OC E S S_k k_load2
  have hU_smul : ∀ α : ℝ,
      B.U_helm (L.smulDisp α L.u_SC) (fun x => α • L.D_SC_max x) =
        α ^ 2 * B.U_helm L.u_SC L.D_SC_max := by
    intro α
    have hpt : ∀ x,
        (B.mat x).helmholtzDensity (B.eps (L.smulDisp α L.u_SC) x)
          (B.eta (L.smulDisp α L.u_SC) x) (α • L.D_SC_max x) =
        α ^ 2 * (B.mat x).helmholtzDensity (B.eps L.u_SC x) (B.eta L.u_SC x) (L.D_SC_max x) := by
      intro x
      rw [L.eps_smul, L.eta_smul]
      simp only [FlexoMaterialPoint.helmholtzDensity, quadForm_smul, Matrix.mulVec_smul,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    simp only [FlexoBody.U_helm, hpt, integral_const_mul]
  set U_tot := B.U_helm L.u_SC L.D_SC_max + E_ext L.D_SC_max
  have hopt : ∀ α : ℝ, α * L.load L.u_SC - α ^ 2 * U_tot ≤ L.load L.u_SC - U_tot := by
    intro α
    have hDα := hE_ext_quad α L.D_SC_max L.D_SC_mem
    have h := L.isMax_SC (L.smulDisp α L.u_SC) (fun x => α • L.D_SC_max x) hDα.1
    rw [L.load_smul, hU_smul, hDα.2] at h
    dsimp [U_tot]; linarith
  have hEuler : L.load L.u_SC = 2 * U_tot := by
    by_contra hne
    set d := L.load L.u_SC - 2 * U_tot
    have hd : d ≠ 0 := sub_ne_zero.mpr hne
    have hU_nn : 0 ≤ U_tot := by
      have h1 := body_U_helm_ge_el_plus_sgD_sub_Skappa B hStab L.u_SC L.D_SC_mem
      have h2 := L.E_ext_nonneg L.D_SC_max L.D_SC_mem
      have h3 := body_E_el_nonneg B L.u_SC
      have h4 := body_E_SG_D_nonneg B hStab L.u_SC
      have h5 := body_S_kappa_le_kappaMaxSq_mul B hStab L.u_SC
      have h6 := hStab.2.2.2
      dsimp [U_tot]; nlinarith
    set t := d / (2 * (U_tot + 1))
    have h := hopt (1 + t)
    have hle0 : t * d - t ^ 2 * U_tot ≤ 0 := by
      have hsimp : (1 + t) * L.load L.u_SC - (1 + t) ^ 2 * U_tot - (L.load L.u_SC - U_tot) =
          t * d - t ^ 2 * U_tot := by dsimp [d]; ring
      linarith
    have hden_pos : 0 < 2 * (U_tot + 1) := by linarith
    have htd : t * d - t ^ 2 * U_tot = d ^ 2 * (U_tot + 2) / (2 * (U_tot + 1)) ^ 2 := by
      dsimp [t]; field_simp [ne_of_gt hden_pos]; ring
    have hpos : 0 < d ^ 2 * (U_tot + 2) / (2 * (U_tot + 1)) ^ 2 :=
      div_pos (mul_pos (sq_pos_of_ne_zero hd) (by linarith)) (sq_pos_of_pos hden_pos)
    linarith
  have hW_eq : W_SC = U_tot := by dsimp [W_SC, U_tot]; linarith
  have hE_pos : 0 < E := by
    by_contra hle; push Not at hle
    have hE0 : E = 0 := le_antisymm hle (body_E_el_nonneg B L.u_SC)
    have hae0 : ∀ᵐ x ∂(volume.restrict B.domain.Ω),
        (1 / 2 : ℝ) * quadForm (B.mat x).C (B.eps L.u_SC x) = 0 := by
      have hnn : 0 ≤ᵐ[volume.restrict B.domain.Ω]
          fun x => (1 / 2 : ℝ) * quadForm (B.mat x).C (B.eps L.u_SC x) :=
        Filter.Eventually.of_forall fun x =>
          mul_nonneg (by norm_num) (quadForm_nonneg_of_posDef (B.mat x).hC _)
      exact (integral_eq_zero_iff_of_nonneg_ae hnn (B.integrable_el L.u_SC)).mp hE0
    have heps0 : ∀ᵐ x ∂(volume.restrict B.domain.Ω), B.eps L.u_SC x = 0 := by
      filter_upwards [hae0] with x hx
      exact eq_zero_of_quadForm_eq_zero (B.mat x).hC (by linarith)
    have heta0 : ∀ᵐ x ∂(volume.restrict B.domain.Ω), B.eta L.u_SC x = 0 :=
      B.eta_zero_of_eps_zero L.u_SC heps0
    have h2 := L.isMax_SC (L.smulDisp 2 L.u_SC) (fun _ => 0) (B.D_OC_sub_SC B.zero_mem_D_OC)
    have hU0 : B.U_helm (L.smulDisp 2 L.u_SC) (fun _ => 0) = 0 := by
      have hpt : (fun x => (B.mat x).helmholtzDensity (B.eps (L.smulDisp 2 L.u_SC) x)
          (B.eta (L.smulDisp 2 L.u_SC) x) 0) =ᵐ[volume.restrict B.domain.Ω] (fun _ => (0 : ℝ)) := by
        filter_upwards [heps0, heta0] with x hx1 hx2
        simp [FlexoMaterialPoint.helmholtzDensity, L.eps_smul, L.eta_smul, hx1, hx2, quadForm]
      rw [FlexoBody.U_helm, integral_congr_ae hpt, integral_zero]
    rw [L.load_smul, hU0, L.E_ext_zero, add_zero, sub_zero] at h2
    linarith
  have hS_nn : 0 ≤ S := body_E_SG_D_nonneg B hStab L.u_SC
  have hES_pos : 0 < E + S := by linarith
  have hWOC_ge : W_SC ^ 2 / (E + S) ≤ W_OC := by
    let α := W_SC / (E + S)
    have h := L.isMax_OC (L.smulDisp α L.u_SC) (fun _ => 0) B.zero_mem_D_OC
    have hUα : B.U_helm (L.smulDisp α L.u_SC) (fun _ => 0) = α ^ 2 * (E + S) := by
      rw [body_U_helm_zero_D]
      have hEα : B.E_el (L.smulDisp α L.u_SC) = α ^ 2 * E := by
        simp only [FlexoBody.E_el, E, L.eps_smul, quadForm_smul]
        rw [← integral_const_mul]
        congr 1; ext x; ring
      have hSα : B.E_SG_D (L.smulDisp α L.u_SC) = α ^ 2 * S := by
        simp only [FlexoBody.E_SG_D, S, L.eta_smul, quadForm_smul]
        rw [← integral_const_mul]
        congr 1; ext x; ring
      rw [hEα, hSα]; ring
    rw [L.load_smul, hUα, L.E_ext_zero, add_zero, hEuler, ← hW_eq] at h
    have hcalc : α * (2 * W_SC) - α ^ 2 * (E + S) = W_SC ^ 2 / (E + S) := by
      dsimp [α]; field_simp [ne_of_gt hES_pos]; ring
    linarith
  have hWSC_ge : E + S - S_k ≤ W_SC := by
    have h1 := body_U_helm_ge_el_plus_sgD_sub_Skappa B hStab L.u_SC L.D_SC_mem
    have h2 := L.E_ext_nonneg L.D_SC_max L.D_SC_mem
    rw [hW_eq]; dsimp [U_tot, E, S, S_k]; linarith
  have hstep1 : k_load2 ≤ S_k / (E + S) := by
    dsimp [k_load2]
    have h1 : W_SC / (E + S) ≤ W_OC / W_SC := by
      rw [div_le_div_iff₀ hES_pos hSC_pos]
      have := (div_le_iff₀ hES_pos).mp hWOC_ge
      nlinarith
    have h2 : 1 - W_SC / (E + S) ≤ S_k / (E + S) := by
      have : 1 - W_SC / (E + S) = (E + S - W_SC) / (E + S) := by
        field_simp [ne_of_gt hES_pos]
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hES_pos)
    linarith
  have hSk_le := body_S_kappa_le_kappaMaxSq_mul B hStab L.u_SC
  have hstep2 : S_k / (E + S) ≤ B.kappaMaxSq * B.thetaSG L.u_SC := by
    have : B.kappaMaxSq * B.thetaSG L.u_SC = (B.kappaMaxSq * S) / (E + S) := by
      dsimp [FlexoBody.thetaSG, E, S]; ring
    rw [this]
    exact div_le_div_of_nonneg_right hSk_le (le_of_lt hES_pos)
  have htheta_lt : B.thetaSG L.u_SC < 1 := by
    dsimp [FlexoBody.thetaSG]; rw [div_lt_one hES_pos]; linarith
  have hkm_nn : 0 ≤ B.kappaMaxSq := body_kappaMaxSq_nonneg B hStab
  have hstep3 : B.kappaMaxSq * B.thetaSG L.u_SC ≤ B.kappaMaxSq := by nlinarith
  have hstrict : 0 < B.kappaMaxSq → k_load2 < B.kappaMaxSq := fun hkp => by
    have hlt : B.kappaMaxSq * B.thetaSG L.u_SC < B.kappaMaxSq := by nlinarith
    exact lt_of_le_of_lt (hstep1.trans hstep2) hlt
  exact ⟨hSC_pos, hE_pos, hstep1, hstep2, hstep3, hStab.2.2.2, hstrict⟩

/-- Theorem 5(b), `M`-phase composite decomposition:
if `Ω = ⋃ m : Fin M, Ω_m` is a measurable pairwise-disjoint partition and `κ_D²(x) = κ_{D,m}²`
a.e. on each phase `Ω_m`, then `S_κ[u] = ∑ m, κ_{D,m}² E_{SG,m}^D[u]`. -/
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
  rw [FlexoBody.S_kappa, hcover]
  have hint_m : ∀ m : Fin M,
      IntegrableOn (fun x => (1 / 2 : ℝ) * (B.mat x).kappaDSq * quadForm (B.mat x).H_D (B.eta u x))
        (phases m) volume := by
    intro m
    have hsub : phases m ⊆ B.domain.Ω := by rw [hcover]; exact Set.subset_iUnion phases m
    exact IntegrableOn.mono_set (B.integrable_Skappa u) hsub
  have hsum := integral_iUnion_fintype (μ := volume) (f := fun x =>
      (1 / 2 : ℝ) * (B.mat x).kappaDSq * quadForm (B.mat x).H_D (B.eta u x))
    hmeas hdisj hint_m
  rw [hsum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hconst m] with x hx
  rw [hx]; ring

/-! ## 5. Theorem 5(c): Active Bending-Channel Plate Saturation -/

/-- Exact through-thickness integral ratio for constrained cylindrical bending of a plate
of thickness `h > 0` (`ε₁₁ = -K x₃`, `η₁₁₃ = -K`, `x₃ ∈ [-h/2, h/2]`):
`E_el = ½ c K² (h³/12)` and `E_SG^D = ½ H_{D,bend} K² h`, giving Eq. (5.4) / `eq:thm5_plate`. -/
theorem theorem5c_plate_bending {c H_D_bend eps_tot mu K h : ℝ}
    (hc : 0 < c) (hHD : 0 < H_D_bend) (heps : 0 < eps_tot) (hK : K ≠ 0) (hh : 0 < h)
    (_hstab : mu ^ 2 / (eps_tot * H_D_bend) < 1) :
    let l_SG := Real.sqrt (H_D_bend / c)
    let kappa_bend2 := mu ^ 2 / (eps_tot * H_D_bend)
    let E_el := ∫ x3 in (-h / 2)..(h / 2), (1 / 2 : ℝ) * c * (-K * x3) ^ 2
    let E_SG_D := ∫ _x3 in (-h / 2)..(h / 2), (1 / 2 : ℝ) * H_D_bend * (-K) ^ 2
    let U_OC := E_el + E_SG_D
    let U_SC := E_el + (1 - kappa_bend2) * E_SG_D
    let k_eff2 := 1 - U_SC / U_OC
    E_el = (1 / 2 : ℝ) * c * K ^ 2 * (h ^ 3 / 12) ∧
    E_SG_D = (1 / 2 : ℝ) * H_D_bend * K ^ 2 * h ∧
    E_SG_D / (l_SG ^ 2 * E_el) = 12 / h ^ 2 ∧
    k_eff2 = (12 * kappa_bend2 * l_SG ^ 2) / (h ^ 2 + 12 * l_SG ^ 2) ∧
    k_eff2 = (12 * mu ^ 2) / (eps_tot * c * (h ^ 2 + 12 * l_SG ^ 2)) ∧
    (mu ≠ 0 → k_eff2 < kappa_bend2) := by
  intro l_SG kappa_bend2 E_el E_SG_D U_OC U_SC k_eff2
  have hE : E_el = (1 / 2 : ℝ) * c * K ^ 2 * (h ^ 3 / 12) := by
    have hfun : (fun x3 : ℝ => (1 / 2 : ℝ) * c * (-K * x3) ^ 2) =
        fun x3 => ((1 / 2 : ℝ) * c * K ^ 2) * x3 ^ 2 := by ext x3; ring
    dsimp [E_el]
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
    ring
  have hS : E_SG_D = (1 / 2 : ℝ) * H_D_bend * K ^ 2 * h := by
    dsimp [E_SG_D]
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  have hl_sq : l_SG ^ 2 = H_D_bend / c := Real.sq_sqrt (le_of_lt (div_pos hHD hc))
  have hK2 : 0 < K ^ 2 := sq_pos_of_ne_zero hK
  have hR : E_SG_D / (l_SG ^ 2 * E_el) = 12 / h ^ 2 := by
    rw [hE, hS, hl_sq]
    field_simp [ne_of_gt hc, ne_of_gt hHD, ne_of_gt hK2, ne_of_gt hh]
  have hden : h ^ 2 + 12 * l_SG ^ 2 > 0 := by rw [hl_sq]; positivity
  have hk1 : k_eff2 = (12 * kappa_bend2 * l_SG ^ 2) / (h ^ 2 + 12 * l_SG ^ 2) := by
    dsimp [k_eff2, U_SC, U_OC]
    rw [hE, hS, hl_sq]
    have hUOC_ne : (1 / 2 : ℝ) * c * K ^ 2 * (h ^ 3 / 12) + (1 / 2 : ℝ) * H_D_bend * K ^ 2 * h ≠ 0 :=
      ne_of_gt (by positivity)
    field_simp [ne_of_gt hc, ne_of_gt hHD, ne_of_gt hK2, ne_of_gt hh, hUOC_ne, ne_of_gt hden]
    ring
  have hk2 : k_eff2 = (12 * mu ^ 2) / (eps_tot * c * (h ^ 2 + 12 * l_SG ^ 2)) := by
    rw [hk1]; dsimp [kappa_bend2]; rw [hl_sq]
    field_simp [ne_of_gt hc, ne_of_gt hHD, ne_of_gt heps, ne_of_gt hden]
  refine ⟨hE, hS, hR, hk1, hk2, fun hmu => ?_⟩
  rw [hk1, div_lt_iff₀ hden]
  have hkb_pos : 0 < kappa_bend2 := div_pos (sq_pos_of_ne_zero hmu) (mul_pos heps hHD)
  have hl2_pos : 0 < l_SG ^ 2 := by rw [hl_sq]; exact div_pos hHD hc
  nlinarith [sq_pos_of_pos hh]

/-- Nanoscale limit of Theorem 5(c): as `h → 0⁺`, `k_eff²(h) → κ_bend²`. -/
theorem theorem5c_plate_limit {kappa_bend2 l_SG : ℝ} (hl : 0 < l_SG) :
    Tendsto (fun h : ℝ => (12 * kappa_bend2 * l_SG ^ 2) / (h ^ 2 + 12 * l_SG ^ 2))
      (𝓝[>] 0) (𝓝 kappa_bend2) := by
  have hden0 : (0 : ℝ) ^ 2 + 12 * l_SG ^ 2 ≠ 0 := by positivity
  have hcont : ContinuousAt
      (fun h : ℝ => (12 * kappa_bend2 * l_SG ^ 2) / (h ^ 2 + 12 * l_SG ^ 2)) 0 := by
    fun_prop (disch := simpa using hden0)
  have hval : (12 * kappa_bend2 * l_SG ^ 2) / ((0 : ℝ) ^ 2 + 12 * l_SG ^ 2) = kappa_bend2 := by
    field_simp [ne_of_gt (sq_pos_of_pos hl)]
    ring
  have htend := hcont.tendsto
  rw [hval] at htend
  exact htend.mono_left nhdsWithin_le_nhds

/-- 3D box divergence-free lemma for Theorem 5(c): on `Ω = (0, L₁) × (0, L₂) × (-h/2, h/2)`,
any `C¹` electric displacement `D` with `∇·D = 0`, zero lateral flux on `x₁ ∈ {0, L₁}` and
`x₂ ∈ {0, L₂}`, and zero net bottom-electrode charge (`∫∫ D₃(x₁, x₂, -h/2) = 0`) has
`∫_Ω D₃ dV = 0` (proved directly by 1D FTC and Fubini). -/
lemma plate_div_free_integral_D3_zero {L1 L2 h : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2) (hh : 0 < h)
    (D : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (d1 d2 d3 : (Fin 3 → ℝ) → ℝ)
    (hD_cont : ContinuousOn D (Set.univ.pi ![Set.Icc 0 L1, Set.Icc 0 L2, Set.Icc (-h / 2) (h / 2)]))
    (hd1_cont : ContinuousOn d1 (Set.univ.pi ![Set.Icc 0 L1, Set.Icc 0 L2, Set.Icc (-h / 2) (h / 2)]))
    (hd2_cont : ContinuousOn d2 (Set.univ.pi ![Set.Icc 0 L1, Set.Icc 0 L2, Set.Icc (-h / 2) (h / 2)]))
    (hd3_cont : ContinuousOn d3 (Set.univ.pi ![Set.Icc 0 L1, Set.Icc 0 L2, Set.Icc (-h / 2) (h / 2)]))
    (hd1 : ∀ x ∈ Set.univ.pi ![Set.Icc 0 L1, Set.Icc 0 L2, Set.Icc (-h / 2) (h / 2)],
      HasDerivAt (fun t => D ![t, x 1, x 2] 0) (d1 x) (x 0))
    (hd2 : ∀ x ∈ Set.univ.pi ![Set.Icc 0 L1, Set.Icc 0 L2, Set.Icc (-h / 2) (h / 2)],
      HasDerivAt (fun t => D ![x 0, t, x 2] 1) (d2 x) (x 1))
    (hd3 : ∀ x ∈ Set.univ.pi ![Set.Icc 0 L1, Set.Icc 0 L2, Set.Icc (-h / 2) (h / 2)],
      HasDerivAt (fun t => D ![x 0, x 1, t] 2) (d3 x) (x 2))
    (hdiv : ∀ x ∈ Set.univ.pi ![Set.Icc 0 L1, Set.Icc 0 L2, Set.Icc (-h / 2) (h / 2)],
      d1 x + d2 x + d3 x = 0)
    (hlat1 : ∀ x1 ∈ Set.Icc 0 L2, ∀ z ∈ Set.Icc (-h / 2) (h / 2),
      D ![0, x1, z] 0 = 0 ∧ D ![L1, x1, z] 0 = 0)
    (hlat2 : ∀ x0 ∈ Set.Icc 0 L1, ∀ z ∈ Set.Icc (-h / 2) (h / 2),
      D ![x0, 0, z] 1 = 0 ∧ D ![x0, L2, z] 1 = 0)
    (hbot : (∫ x0 in (0 : ℝ)..L1, ∫ x1 in (0 : ℝ)..L2, D ![x0, x1, -h / 2] 2) = 0) :
    (∫ x in Set.univ.pi ![Set.Ioo 0 L1, Set.Ioo 0 L2, Set.Ioo (-h / 2) (h / 2)], D x 2) = 0 := by
  let Ωbar : Set (Fin 3 → ℝ) := Set.univ.pi ![Set.Icc 0 L1, Set.Icc 0 L2, Set.Icc (-h / 2) (h / 2)]
  let Ω : Set (Fin 3 → ℝ) := Set.univ.pi ![Set.Ioo 0 L1, Set.Ioo 0 L2, Set.Ioo (-h / 2) (h / 2)]
  let B2_cc : Set (ℝ × ℝ) := Set.Icc 0 L1 ×ˢ Set.Icc 0 L2
  let B2_oc : Set (ℝ × ℝ) := Set.Ioc 0 L1 ×ˢ Set.Ioc 0 L2
  have hB2_sub : B2_oc ⊆ B2_cc := Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hB2_comp : IsCompact B2_cc := isCompact_Icc.prod isCompact_Icc
  have hmem : ∀ {x0 x1 z : ℝ}, x0 ∈ Set.Icc 0 L1 → x1 ∈ Set.Icc 0 L2 →
      z ∈ Set.Icc (-h / 2) (h / 2) → (![x0, x1, z] : Fin 3 → ℝ) ∈ Ωbar := by
    intro x0 x1 z h0 h1 h2 i _
    fin_cases i <;> simpa [Ωbar]
  have hvec_cont : Continuous (fun p : ℝ × ℝ × ℝ => (![p.1, p.2.1, p.2.2] : Fin 3 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;> fun_prop
  -- Helper: 2D integral over `B2_oc` equals iterated interval integral for continuous functions on `B2_cc`.
  have hprod_eq_iter : ∀ (g : ℝ × ℝ → ℝ), ContinuousOn g B2_cc →
      (∫ p in B2_oc, g p) = ∫ x0 in (0 : ℝ)..L1, ∫ x1 in (0 : ℝ)..L2, g (x0, x1) := by
    intro g hg
    have hint : IntegrableOn g B2_oc volume := (hg.integrableOn_compact hB2_comp).mono_set hB2_sub
    have hvol : (volume : Measure (ℝ × ℝ)).restrict B2_oc =
        (volume.restrict (Set.Ioc 0 L1)).prod (volume.restrict (Set.Ioc 0 L2)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    dsimp only [IntegrableOn] at hint
    rw [hvol] at hint ⊢
    rw [MeasureTheory.integral_prod g hint]
    rw [intervalIntegral.integral_of_le (le_of_lt hL1)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x0 _ => ?_
    rw [intervalIntegral.integral_of_le (le_of_lt hL2)]
  -- Step 1: For every `z ∈ [-h/2, h/2]`, `∫ p in B2_oc, d3 ![p.1, p.2, z] = 0`.
  have hslice_d3 : ∀ z ∈ Set.Icc (-h / 2) (h / 2),
      (∫ p in B2_oc, d3 ![p.1, p.2, z]) = 0 := by
    intro z hz
    have hc1 : ContinuousOn (fun p : ℝ × ℝ => d1 ![p.1, p.2, z]) B2_cc :=
      hd1_cont.comp (hvec_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).continuousOn
        fun p hp => hmem hp.1 hp.2 hz
    have hc2 : ContinuousOn (fun p : ℝ × ℝ => d2 ![p.1, p.2, z]) B2_cc :=
      hd2_cont.comp (hvec_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).continuousOn
        fun p hp => hmem hp.1 hp.2 hz
    have hi1 : IntegrableOn (fun p : ℝ × ℝ => d1 ![p.1, p.2, z]) B2_oc volume :=
      (hc1.integrableOn_compact hB2_comp).mono_set hB2_sub
    have hi2 : IntegrableOn (fun p : ℝ × ℝ => d2 ![p.1, p.2, z]) B2_oc volume :=
      (hc2.integrableOn_compact hB2_comp).mono_set hB2_sub
    have hvol2 : (volume : Measure (ℝ × ℝ)).restrict B2_oc =
        (volume.restrict (Set.Ioc 0 L1)).prod (volume.restrict (Set.Ioc 0 L2)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have h1_zero : (∫ p in B2_oc, d1 ![p.1, p.2, z]) = 0 := by
      have hi1' : Integrable (fun p : ℝ × ℝ => d1 ![p.1, p.2, z])
          ((volume.restrict (Set.Ioc 0 L1)).prod (volume.restrict (Set.Ioc 0 L2))) := by
        simpa [IntegrableOn, hvol2] using hi1
      rw [hvol2, MeasureTheory.integral_prod_symm _ hi1']
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x1 hx1 => ?_
      have hx1' : x1 ∈ Set.Icc 0 L2 := Set.Ioc_subset_Icc_self hx1
      rw [← intervalIntegral.integral_of_le (le_of_lt hL1)]
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => D ![t, x1, z] 0) (f' := fun t => d1 ![t, x1, z]) (a := 0) (b := L1)
        (fun t ht => by
          rw [Set.uIcc_of_le (le_of_lt hL1)] at ht
          simpa using hd1 ![t, x1, z] (hmem ht hx1' hz))
        (by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le (le_of_lt hL1)]
          exact hd1_cont.comp (hvec_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
            fun t ht => hmem ht hx1' hz)
      rw [hsub, (hlat1 x1 hx1' z hz).1, (hlat1 x1 hx1' z hz).2, sub_self]
    have h2_zero : (∫ p in B2_oc, d2 ![p.1, p.2, z]) = 0 := by
      have hi2' : Integrable (fun p : ℝ × ℝ => d2 ![p.1, p.2, z])
          ((volume.restrict (Set.Ioc 0 L1)).prod (volume.restrict (Set.Ioc 0 L2))) := by
        simpa [IntegrableOn, hvol2] using hi2
      rw [hvol2, MeasureTheory.integral_prod _ hi2']
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x0 hx0 => ?_
      have hx0' : x0 ∈ Set.Icc 0 L1 := Set.Ioc_subset_Icc_self hx0
      rw [← intervalIntegral.integral_of_le (le_of_lt hL2)]
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => D ![x0, t, z] 1) (f' := fun t => d2 ![x0, t, z]) (a := 0) (b := L2)
        (fun t ht => by
          rw [Set.uIcc_of_le (le_of_lt hL2)] at ht
          simpa using hd2 ![x0, t, z] (hmem hx0' ht hz))
        (by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le (le_of_lt hL2)]
          exact hd2_cont.comp (hvec_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousOn
            fun t ht => hmem hx0' ht hz)
      rw [hsub, (hlat2 x0 hx0' z hz).1, (hlat2 x0 hx0' z hz).2, sub_self]
    have heq : Set.EqOn (fun p : ℝ × ℝ => d3 ![p.1, p.2, z])
        (fun p : ℝ × ℝ => -(d1 ![p.1, p.2, z]) - d2 ![p.1, p.2, z]) B2_oc := by
      intro p hp
      have hp' := hB2_sub hp
      have := hdiv ![p.1, p.2, z] (hmem hp'.1 hp'.2 hz); linarith
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) heq]
    have hsub_int : (∫ p in B2_oc, (-(d1 ![p.1, p.2, z]) - d2 ![p.1, p.2, z])) =
        (∫ p in B2_oc, -(d1 ![p.1, p.2, z])) - (∫ p in B2_oc, d2 ![p.1, p.2, z]) :=
      MeasureTheory.integral_sub hi1.neg hi2
    rw [hsub_int, MeasureTheory.integral_neg, h1_zero, h2_zero]
    ring
  -- Step 2: By 1D FTC in `z` + Fubini, `∫ p in B2_oc, D ![p.1, p.2, t] 2 = 0` for all `t ∈ [-h/2, h/2]`.
  have hslice_D3 : ∀ t ∈ Set.Icc (-h / 2) (h / 2),
      (∫ p in B2_oc, D ![p.1, p.2, t] 2) = 0 := by
    intro t ht
    have hD_bot_cont : ContinuousOn (fun p : ℝ × ℝ => D ![p.1, p.2, -h / 2] 2) B2_cc :=
      ((continuous_apply 2).continuousOn.comp hD_cont (fun _ _ => Set.mem_univ _)).comp
        (hvec_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).continuousOn
        fun p hp => hmem hp.1 hp.2 ⟨le_refl _, by linarith⟩
    have hD_bot_zero : (∫ p in B2_oc, D ![p.1, p.2, -h / 2] 2) = 0 := by
      rw [hprod_eq_iter _ hD_bot_cont]; exact hbot
    have hD_bot_int : IntegrableOn (fun p : ℝ × ℝ => D ![p.1, p.2, -h / 2] 2) B2_oc volume :=
      (hD_bot_cont.integrableOn_compact hB2_comp).mono_set hB2_sub
    have hd3_3d_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => d3 ![q.1.1, q.1.2, q.2])
        (B2_cc ×ˢ Set.Icc (-h / 2) t) :=
      hd3_cont.comp (hvec_cont.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).continuousOn
        fun q hq => hmem hq.1.1 hq.1.2 ⟨hq.2.1, le_trans hq.2.2 ht.2⟩
    have hd3_3d_int : IntegrableOn (fun q : (ℝ × ℝ) × ℝ => d3 ![q.1.1, q.1.2, q.2])
        (B2_oc ×ˢ Set.Ioc (-h / 2) t) volume :=
      (hd3_3d_cont.integrableOn_compact (hB2_comp.prod isCompact_Icc)).mono_set
        (Set.prod_mono hB2_sub Set.Ioc_subset_Icc_self)
    have hd3_3d_prod : Integrable (fun q : (ℝ × ℝ) × ℝ => d3 ![q.1.1, q.1.2, q.2])
        ((volume.restrict B2_oc).prod (volume.restrict (Set.Ioc (-h / 2) t))) := by
      simpa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using hd3_3d_int
    have hftc : Set.EqOn (fun p : ℝ × ℝ => D ![p.1, p.2, t] 2)
        (fun p : ℝ × ℝ => D ![p.1, p.2, -h / 2] 2 + ∫ z in Set.Ioc (-h / 2) t, d3 ![p.1, p.2, z]) B2_oc := by
      intro p hp
      have hp' := hB2_sub hp
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun z => D ![p.1, p.2, z] 2) (f' := fun z => d3 ![p.1, p.2, z]) (a := -h / 2) (b := t)
        (fun z hz => by
          rw [Set.uIcc_of_le ht.1] at hz
          simpa using hd3 ![p.1, p.2, z] (hmem hp'.1 hp'.2 ⟨hz.1, le_trans hz.2 ht.2⟩))
        (by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le ht.1]
          exact hd3_cont.comp (hvec_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
            fun z hz => hmem hp'.1 hp'.2 ⟨hz.1, le_trans hz.2 ht.2⟩)
      dsimp only
      rw [← intervalIntegral.integral_of_le ht.1, hsub]; ring
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) hftc,
      MeasureTheory.integral_add hD_bot_int hd3_3d_prod.integral_prod_left, hD_bot_zero, zero_add]
    rw [MeasureTheory.integral_integral_swap hd3_3d_prod]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
    exact hslice_d3 z ⟨le_of_lt hz.1, le_trans hz.2 ht.2⟩
  -- Step 3: Integrate `t` over `(-h/2, h/2)` via `volume_preserving_piFinSuccAbove`.
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hmp1 : MeasurePreserving e1 volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  have hmp2 : MeasurePreserving e2 volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    e1.trans ((MeasurableEquiv.refl ℝ).prodCongr (e2.trans ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ))))
  have hmp3 : MeasurePreserving e3 volume (volume.prod (volume.prod volume)) := by
    refine (hmp1.trans ?_)
    refine (MeasurePreserving.id volume).prod ?_
    refine hmp2.trans ((MeasurePreserving.id volume).prod ?_)
    exact MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have he3_apply : ∀ x : Fin 3 → ℝ, e3 x = (x 2, (x 0, x 1)) := by
    intro x
    rfl
  let S3 : Set (ℝ × (ℝ × ℝ)) := Set.Ioo (-h / 2) (h / 2) ×ˢ (Set.Ioo 0 L1 ×ˢ Set.Ioo 0 L2)
  have hpre : Ω = e3 ⁻¹' S3 := by
    ext x
    simp only [Ω, S3, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_imp_iff, he3_apply]
    constructor
    · intro hx
      exact ⟨by simpa [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using hx 2,
        by simpa [Matrix.cons_val_zero] using hx 0,
        by simpa [Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] using hx 1⟩
    · rintro ⟨h2, h0, h1⟩ i
      fin_cases i
      · simpa [Matrix.cons_val_zero] using h0
      · simpa [Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] using h1
      · simpa [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h2
  have hfun : ∀ x : Fin 3 → ℝ, D x 2 = (fun q : ℝ × (ℝ × ℝ) => D ![q.2.1, q.2.2, q.1] 2) (e3 x) := by
    intro x; rw [he3_apply]; congr 1; ext i; fin_cases i <;> rfl
  have hset_eq : (∫ x in Ω, D x 2) = ∫ q in S3, D ![q.2.1, q.2.2, q.1] 2 := by
    rw [hpre]
    have hfun' : (fun x : Fin 3 → ℝ => D x 2) =
        fun x => (fun q : ℝ × (ℝ × ℝ) => D ![q.2.1, q.2.2, q.1] 2) (e3 x) := funext hfun
    rw [hfun']
    exact hmp3.setIntegral_preimage_emb e3.measurableEmbedding (fun q => D ![q.2.1, q.2.2, q.1] 2) S3
  rw [hset_eq]
  have hS3_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => D ![q.2.1, q.2.2, q.1] 2)
      (Set.Icc (-h / 2) (h / 2) ×ˢ B2_cc) :=
    ((continuous_apply 2).continuousOn.comp hD_cont (fun _ _ => Set.mem_univ _)).comp
      (hvec_cont.comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_fst))).continuousOn
      fun q hq => hmem hq.2.1 hq.2.2 hq.1
  have hS3_int : IntegrableOn (fun q : ℝ × (ℝ × ℝ) => D ![q.2.1, q.2.2, q.1] 2) S3 volume :=
    (hS3_cont.integrableOn_compact (isCompact_Icc.prod hB2_comp)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))
  have hvol3 : (volume : Measure (ℝ × (ℝ × ℝ))).restrict S3 =
      (volume.restrict (Set.Ioo (-h / 2) (h / 2))).prod
        (volume.restrict (Set.Ioo 0 L1 ×ˢ Set.Ioo 0 L2)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  dsimp only [IntegrableOn] at hS3_int
  rw [hvol3] at hS3_int ⊢
  rw [MeasureTheory.integral_prod _ hS3_int]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
  have hrestr_eq : (volume : Measure (ℝ × ℝ)).restrict (Set.Ioo 0 L1 ×ˢ Set.Ioo 0 L2) =
      (volume : Measure (ℝ × ℝ)).restrict B2_oc := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  rw [hrestr_eq]
  exact hslice_D3 z (Set.Ioo_subset_Icc_self hz)

/-- Theorem 5(c), exact 3D variational plate equilibrium minimization (covering both constrained
cylindrical bending and Poisson-relaxed bending):
on the plate `Ω_plate = (0, L₁) × (0, L₂) × (-h/2, h/2)` with homogeneous stable material `m`
(`H_E ≻ 0`) and uniform-curvature bending field `ε(x) = (-K x₃) e_ε`, `η(x) = (-K) e_η` (`K ≠ 0`,
`e_ε ≠ 0`, `e_η ≠ 0`),
(i) `D_SC(x) ≡ (-K) (μ e_η)` is an exact global minimizer of the 3D Helmholtz energy over all
    admissible `D` (with `E_SC ≡ 0`), attaining `U_SC = E_el + (1 - κ_bend²) E_SG^D`,
(ii) `D_OC(x) ≡ 0` is an exact global minimizer of the 3D Helmholtz energy over all zero-flux
    admissible `D` satisfying `∫_Ω D(x) · (ε_tot⁻¹ μ e_η) dV = 0`, attaining `U_OC = E_el + E_SG^D`,
(iii) the exact 3D integrals evaluate to `E_el = ½ c K² (L₁ L₂ h³ / 12)`,
    `E_SG^D = ½ H_{D,bend} K² (L₁ L₂ h)`, `κ_bend² ≤ κ_D² < 1`, and
    `1 - U_SC / U_OC = 12 κ_bend² ℓ_SG² / (h² + 12 ℓ_SG²)`. -/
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
  intro Ω epsF etaF U D_SC_star D_OC_star c H_D_bend kappa_bend2 l_SG
  have hHD : m.H_D.PosDef := ((theorem5a_pointwise_equiv m).2.1.mp hHE).1
  have hkD_lt : m.kappaDSq < 1 := ((theorem5a_pointwise_equiv m).2.1.mp hHE).2
  have hc_pos : 0 < c := quadForm_pos_of_posDef m.hC he_eps
  have hHD_pos : 0 < H_D_bend := quadForm_pos_of_posDef hHD he_eta
  have hk_le : kappa_bend2 ≤ m.kappaDSq := by
    dsimp [kappa_bend2, H_D_bend]
    exact (div_le_iff₀ hHD_pos).mpr (quadForm_le_kappaSq_mul (epsTot_posDef m) hHD m.mu e_eta)
  -- Measure of `Ω`:
  have hvol_Ω : volume Ω = ENNReal.ofReal (L1 * L2 * h) := by
    dsimp [Ω]
    rw [MeasureTheory.volume_pi_pi]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Real.volume_Ioo, sub_zero, Function.comp_apply, Fin.succ_zero_eq_one,
      Fin.isValue]
    rw [show h / 2 - -h / 2 = h by ring, ← ENNReal.ofReal_mul (le_of_lt hL1),
      ← ENNReal.ofReal_mul (mul_nonneg (le_of_lt hL1) (le_of_lt hL2))]
  have hvol_ne_top : volume Ω ≠ ⊤ := by rw [hvol_Ω]; exact ENNReal.ofReal_ne_top
  have hvol_real : (volume Ω).toReal = L1 * L2 * h := by
    rw [hvol_Ω, ENNReal.toReal_ofReal (by positivity)]
  -- Integrability of the elastic term `(x 2)²` on `Ω`:
  have hint_x2sq : Integrable (fun x : Fin 3 → ℝ => (x 2) ^ 2) (volume.restrict Ω) := by
    have hcont : Continuous (fun x : Fin 3 → ℝ => (x 2) ^ 2) := by fun_prop
    let closedBox : Set (Fin 3 → ℝ) :=
      Set.univ.pi ![Set.Icc 0 L1, Set.Icc 0 L2, Set.Icc (-h / 2) (h / 2)]
    have hcomp : IsCompact closedBox :=
      isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
    have hsub : Ω ⊆ closedBox := by
      intro x hx i hi
      have hxi := hx i hi
      fin_cases i <;> dsimp at hxi ⊢ <;> exact Set.Ioo_subset_Icc_self hxi
    exact (hcont.continuousOn.integrableOn_compact hcomp).mono_set hsub
  -- Exact integral `∫ x in Ω, (x 2)² = L1 * L2 * h³ / 12` via `volume_preserving_piFinSuccAbove`:
  have hint_x2sq_val : (∫ x in Ω, (x 2) ^ 2) = L1 * L2 * h ^ 3 / 12 := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
    let A : Set ℝ := Set.Ioo (-h / 2) (h / 2)
    let B2 : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Ioo 0 L1, Set.Ioo 0 L2]
    have hpre : Ω = e ⁻¹' (A ×ˢ B2) := by
      ext x
      simp only [Ω, A, B2, e, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_imp_iff,
        MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · intro hx
        refine ⟨hx 2, fun i => ?_⟩
        fin_cases i
        · simpa [Fin.removeNth, Fin.succAbove] using hx 0
        · simpa [Fin.removeNth, Fin.succAbove] using hx 1
      · rintro ⟨h2, h01⟩ i
        fin_cases i
        · simpa [Fin.removeNth, Fin.succAbove] using h01 0
        · simpa [Fin.removeNth, Fin.succAbove] using h01 1
        · exact h2
    have hset : (∫ x in Ω, (x 2) ^ 2) = ∫ p in (A ×ˢ B2), p.1 ^ 2 ∂(volume.prod volume) := by
      rw [hpre]
      have h := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p : ℝ × (Fin 2 → ℝ) => p.1 ^ 2) (A ×ˢ B2)
      simpa [e, MeasurableEquiv.piFinSuccAbove_apply] using h
    have hprod : (∫ p in (A ×ˢ B2), p.1 ^ 2 ∂(volume.prod volume)) =
        (∫ z in A, z ^ 2) * (∫ _y in B2, (1 : ℝ)) := by
      simpa using MeasureTheory.setIntegral_prod_mul (μ := volume) (ν := volume)
        (f := fun z : ℝ => z ^ 2) (g := fun _ : Fin 2 → ℝ => (1 : ℝ)) (s := A) (t := B2)
    rw [hset, hprod]
    simp only [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    have hB2_vol : (volume B2).toReal = L1 * L2 := by
      dsimp [B2]
      rw [MeasureTheory.volume_pi_pi]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Ioo, sub_zero]
      rw [← ENNReal.ofReal_mul (le_of_lt hL1), ENNReal.toReal_ofReal (by positivity)]
    have hA_int : (∫ z in A, z ^ 2) = h ^ 3 / 12 := by
      dsimp [A]
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : -h / 2 ≤ h / 2), integral_pow]; ring
    rw [hA_int, show volume.real B2 = (volume B2).toReal from rfl, hB2_vol]
    ring
  -- Integrability of `eps` and constant `eta` energy terms:
  have hint_el : Integrable (fun x => (1 / 2 : ℝ) * quadForm m.C (epsF x)) (volume.restrict Ω) := by
    have hfun : (fun x => (1 / 2 : ℝ) * quadForm m.C (epsF x)) =
        fun x => ((1 / 2 : ℝ) * c * K ^ 2) * (x 2) ^ 2 := by
      ext x; dsimp [epsF, c]; rw [quadForm_smul]; ring
    rw [hfun]; exact hint_x2sq.const_mul _
  have hint_sgD : Integrable (fun x => (1 / 2 : ℝ) * quadForm m.H_D (etaF x)) (volume.restrict Ω) := by
    change IntegrableOn (fun _ : Fin 3 → ℝ => (1 / 2 : ℝ) * quadForm m.H_D ((-K) • e_eta)) Ω volume
    exact integrableOn_const hvol_ne_top
  have hint_sgE : Integrable (fun x => (1 / 2 : ℝ) * quadForm m.H_E (etaF x)) (volume.restrict Ω) := by
    change IntegrableOn (fun _ : Fin 3 → ℝ => (1 / 2 : ℝ) * quadForm m.H_E ((-K) • e_eta)) Ω volume
    exact integrableOn_const hvol_ne_top
  have hE_el_val : (∫ x in Ω, (1 / 2 : ℝ) * quadForm m.C (epsF x)) =
      (1 / 2 : ℝ) * c * K ^ 2 * (L1 * L2 * h ^ 3 / 12) := by
    have hfun : (fun x => (1 / 2 : ℝ) * quadForm m.C (epsF x)) =
        fun x => ((1 / 2 : ℝ) * c * K ^ 2) * (x 2) ^ 2 := by
      ext x; dsimp [epsF, c]; rw [quadForm_smul]; ring
    rw [hfun, integral_const_mul, hint_x2sq_val]
  have hE_sgD_val : (∫ x in Ω, (1 / 2 : ℝ) * quadForm m.H_D (etaF x)) =
      (1 / 2 : ℝ) * H_D_bend * K ^ 2 * (L1 * L2 * h) := by
    have hfun : (fun x : Fin 3 → ℝ => (1 / 2 : ℝ) * quadForm m.H_D (etaF x)) =
        fun _ => (1 / 2 : ℝ) * H_D_bend * K ^ 2 := by
      ext x; dsimp [etaF, H_D_bend]; rw [quadForm_smul]; ring
    rw [hfun, MeasureTheory.setIntegral_const, smul_eq_mul,
      show volume.real Ω = (volume Ω).toReal from rfl, hvol_real]
    ring
  have hE_sgE_val : (∫ x in Ω, (1 / 2 : ℝ) * quadForm m.H_E (etaF x)) =
      (1 - kappa_bend2) * ((1 / 2 : ℝ) * H_D_bend * K ^ 2 * (L1 * L2 * h)) := by
    have hdiff : quadForm m.H_E e_eta = (1 - kappa_bend2) * H_D_bend := by
      have hsub := congrArg (fun M => quadForm M e_eta) (H_D_sub_H_E m)
      rw [quadForm_sub_matrix, quadForm_conj] at hsub
      dsimp [kappa_bend2, H_D_bend]
      have h1 : (1 - quadForm m.epsTot⁻¹ (m.mu.mulVec e_eta) / quadForm m.H_D e_eta) * quadForm m.H_D e_eta =
          quadForm m.H_D e_eta - quadForm m.epsTot⁻¹ (m.mu.mulVec e_eta) := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hHD_pos)]
      linarith
    have hfun : (fun x : Fin 3 → ℝ => (1 / 2 : ℝ) * quadForm m.H_E (etaF x)) =
        fun _ => (1 - kappa_bend2) * ((1 / 2 : ℝ) * H_D_bend * K ^ 2) := by
      ext x; dsimp [etaF]; rw [quadForm_smul, hdiff]; ring
    rw [hfun, MeasureTheory.setIntegral_const, smul_eq_mul,
      show volume.real Ω = (volume Ω).toReal from rfl, hvol_real]
    ring
  -- Exact values of `U D_OC_star` and `U D_SC_star`:
  have hU_OC_eq : U D_OC_star =
      (1 / 2 : ℝ) * c * K ^ 2 * (L1 * L2 * h ^ 3 / 12) +
      (1 / 2 : ℝ) * H_D_bend * K ^ 2 * (L1 * L2 * h) := by
    have hpt : ∀ x, m.helmholtzDensity (epsF x) (etaF x) (D_OC_star x) =
        (1 / 2 : ℝ) * quadForm m.C (epsF x) + (1 / 2 : ℝ) * quadForm m.H_D (etaF x) := by
      intro x; simp [FlexoMaterialPoint.helmholtzDensity, D_OC_star, quadForm]
    dsimp [U]; simp_rw [hpt]
    rw [integral_add hint_el hint_sgD, hE_el_val, hE_sgD_val]
  have hU_SC_eq : U D_SC_star =
      (1 / 2 : ℝ) * c * K ^ 2 * (L1 * L2 * h ^ 3 / 12) +
      (1 - kappa_bend2) * ((1 / 2 : ℝ) * H_D_bend * K ^ 2 * (L1 * L2 * h)) := by
    have hpt : ∀ x, m.helmholtzDensity (epsF x) (etaF x) (D_SC_star x) =
        (1 / 2 : ℝ) * quadForm m.C (epsF x) + (1 / 2 : ℝ) * quadForm m.H_E (etaF x) := by
      intro x
      rw [helmholtzDensity_eq_square]
      have hzero : D_SC_star x - m.mu.mulVec (etaF x) = 0 := by
        dsimp [D_SC_star, etaF]; rw [Matrix.mulVec_smul, sub_self]
      rw [hzero, quadForm_zero, mul_zero, add_zero]
    dsimp [U]; simp_rw [hpt]
    rw [integral_add hint_el hint_sgE, hE_el_val, hE_sgE_val]
  -- (i) Exact SC minimization over all integrable `D`:
  have hmin_SC : ∀ D : (Fin 3 → ℝ) → (Fin 3 → ℝ),
      Integrable (fun x => m.helmholtzDensity (epsF x) (etaF x) (D x)) (volume.restrict Ω) →
      U D_SC_star ≤ U D := by
    intro D hD_int
    have hint_SC : Integrable (fun x => m.helmholtzDensity (epsF x) (etaF x) (D_SC_star x))
        (volume.restrict Ω) := by
      have hpt : (fun x => m.helmholtzDensity (epsF x) (etaF x) (D_SC_star x)) =
          fun x => (1 / 2 : ℝ) * quadForm m.C (epsF x) + (1 / 2 : ℝ) * quadForm m.H_E (etaF x) := by
        ext x; rw [helmholtzDensity_eq_square]
        have hzero : D_SC_star x - m.mu.mulVec (etaF x) = 0 := by
          dsimp [D_SC_star, etaF]; rw [Matrix.mulVec_smul, sub_self]
        rw [hzero, quadForm_zero, mul_zero, add_zero]
      rw [hpt]; exact hint_el.add hint_sgE
    refine integral_mono hint_SC hD_int fun x => ?_
    rw [helmholtzDensity_eq_square, helmholtzDensity_eq_square]
    have hzero : D_SC_star x - m.mu.mulVec (etaF x) = 0 := by
      dsimp [D_SC_star, etaF]; rw [Matrix.mulVec_smul, sub_self]
    rw [hzero, quadForm_zero, mul_zero, add_zero]
    linarith [quadForm_nonneg_of_posDef (epsTot_posDef m).inv (D x - m.mu.mulVec (etaF x))]
  -- (ii) Exact OC minimization over all zero-flux `D`:
  have hmin_OC : ∀ D : (Fin 3 → ℝ) → (Fin 3 → ℝ),
      Integrable (fun x => (1 / 2 : ℝ) * quadForm m.epsTot⁻¹ (D x)) (volume.restrict Ω) →
      Integrable (fun x => dotProduct (D x) (m.epsTot⁻¹.mulVec (m.mu.mulVec ((-K) • e_eta)))) (volume.restrict Ω) →
      (∫ x in Ω, dotProduct (D x) (m.epsTot⁻¹.mulVec (m.mu.mulVec ((-K) • e_eta)))) = 0 →
      U D_OC_star ≤ U D := by
    intro D hD_sq hD_cross hflux0
    have hpt_D : ∀ x, m.helmholtzDensity (epsF x) (etaF x) (D x) =
        (((1 / 2 : ℝ) * quadForm m.C (epsF x) + (1 / 2 : ℝ) * quadForm m.H_D (etaF x)) +
          (1 / 2 : ℝ) * quadForm m.epsTot⁻¹ (D x)) -
        dotProduct (D x) (m.epsTot⁻¹.mulVec (m.mu.mulVec ((-K) • e_eta))) := by
      intro x; dsimp [FlexoMaterialPoint.helmholtzDensity, etaF]
    have hint_base : Integrable (fun x => (1 / 2 : ℝ) * quadForm m.C (epsF x) +
        (1 / 2 : ℝ) * quadForm m.H_D (etaF x)) (volume.restrict Ω) :=
      hint_el.add hint_sgD
    have hUD : U D = U D_OC_star + ∫ x in Ω, (1 / 2 : ℝ) * quadForm m.epsTot⁻¹ (D x) := by
      dsimp [U]
      simp_rw [hpt_D]
      have hsub_int := integral_sub (hint_base.add hD_sq) hD_cross
      have hadd_int := integral_add hint_base hD_sq
      simp only [Pi.add_apply] at hsub_int
      rw [hsub_int, hflux0, sub_zero, hadd_int]
      congr 1
      have hpt0 : ∀ x, m.helmholtzDensity (epsF x) (etaF x) (D_OC_star x) =
          (1 / 2 : ℝ) * quadForm m.C (epsF x) + (1 / 2 : ℝ) * quadForm m.H_D (etaF x) := by
        intro x; simp [FlexoMaterialPoint.helmholtzDensity, D_OC_star, quadForm]
      simp_rw [hpt0]
    have hnn : 0 ≤ ∫ x in Ω, (1 / 2 : ℝ) * quadForm m.epsTot⁻¹ (D x) :=
      integral_nonneg fun x => mul_nonneg (by norm_num) (quadForm_nonneg_of_posDef (epsTot_posDef m).inv _)
    linarith
  -- (iii) Exact plate coupling formula:
  have hkeff_eq : 1 - U D_SC_star / U D_OC_star =
      (12 * kappa_bend2 * l_SG ^ 2) / (h ^ 2 + 12 * l_SG ^ 2) := by
    rw [hU_SC_eq, hU_OC_eq]
    have hl_sq : l_SG ^ 2 = H_D_bend / c := Real.sq_sqrt (le_of_lt (div_pos hHD_pos hc_pos))
    have hK2 : 0 < K ^ 2 := sq_pos_of_ne_zero hK
    have hUOC_pos : 0 < (1 / 2 : ℝ) * c * K ^ 2 * (L1 * L2 * h ^ 3 / 12) +
        (1 / 2 : ℝ) * H_D_bend * K ^ 2 * (L1 * L2 * h) := by positivity
    have hden_pos : 0 < h ^ 2 + 12 * l_SG ^ 2 := by rw [hl_sq]; positivity
    rw [hl_sq] at hden_pos ⊢
    field_simp [ne_of_gt hc_pos, ne_of_gt hHD_pos, ne_of_gt hL1, ne_of_gt hL2, ne_of_gt hh,
      ne_of_gt hK2, ne_of_gt hUOC_pos, ne_of_gt hden_pos]
    ring
  have hkeff_eq2 : 1 - U D_SC_star / U D_OC_star =
      (12 * quadForm m.epsTot⁻¹ (m.mu.mulVec e_eta)) / (c * (h ^ 2 + 12 * l_SG ^ 2)) := by
    rw [hkeff_eq]
    have hl_sq : l_SG ^ 2 = H_D_bend / c := Real.sq_sqrt (le_of_lt (div_pos hHD_pos hc_pos))
    have hden_pos : 0 < h ^ 2 + 12 * l_SG ^ 2 := by rw [hl_sq]; positivity
    dsimp [kappa_bend2]
    rw [hl_sq] at hden_pos ⊢
    field_simp [ne_of_gt hc_pos, ne_of_gt hHD_pos, ne_of_gt hden_pos]
  -- (iv) Orthotropic `C¹` divergence-free open-circuit optimality without assumed cross-flux:
  have hmin_OC_divfree :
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
    rintro ⟨hortho0, hortho1⟩ D d1 d2 d3 Ωbar hDc hd1c hd2c hd3c hd1 hd2 hd3 hdiv hlat1 hlat2 hbot
    have hcomp_bar : IsCompact Ωbar :=
      isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
    have hsub_bar : Ω ⊆ Ωbar := by
      intro x hx i hi; have hxi := hx i hi
      fin_cases i <;> dsimp [Ω, Ωbar] at hxi ⊢ <;> exact Set.Ioo_subset_Icc_self hxi
    have hD_sq_int : Integrable (fun x => (1 / 2 : ℝ) * quadForm m.epsTot⁻¹ (D x)) (volume.restrict Ω) := by
      have hc : ContinuousOn (fun x => (1 / 2 : ℝ) * quadForm m.epsTot⁻¹ (D x)) Ωbar := by
        have hq : Continuous (fun v : Fin 3 → ℝ => (1 / 2 : ℝ) * quadForm m.epsTot⁻¹ v) := by
          unfold quadForm Matrix.mulVec dotProduct; fun_prop
        exact hq.continuousOn.comp hDc (fun _ _ => Set.mem_univ _)
      exact (hc.integrableOn_compact hcomp_bar).mono_set hsub_bar
    have hD_cross_int : Integrable
        (fun x => dotProduct (D x) (m.epsTot⁻¹.mulVec (m.mu.mulVec ((-K) • e_eta)))) (volume.restrict Ω) := by
      have hc : ContinuousOn (fun x => dotProduct (D x) (m.epsTot⁻¹.mulVec (m.mu.mulVec ((-K) • e_eta)))) Ωbar := by
        have hl : Continuous (fun v : Fin 3 → ℝ => dotProduct v (m.epsTot⁻¹.mulVec (m.mu.mulVec ((-K) • e_eta)))) := by
          unfold dotProduct; fun_prop
        exact hl.continuousOn.comp hDc (fun _ _ => Set.mem_univ _)
      exact (hc.integrableOn_compact hcomp_bar).mono_set hsub_bar
    have hflux0 : (∫ x in Ω, dotProduct (D x) (m.epsTot⁻¹.mulVec (m.mu.mulVec ((-K) • e_eta)))) = 0 := by
      set w := m.epsTot⁻¹.mulVec (m.mu.mulVec e_eta)
      have hdot : ∀ x, dotProduct (D x) (m.epsTot⁻¹.mulVec (m.mu.mulVec ((-K) • e_eta))) =
          (-K * w 2) * D x 2 := by
        intro x
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, w, hortho0, hortho1]
        ring
      simp_rw [hdot, MeasureTheory.integral_const_mul]
      rw [plate_div_free_integral_D3_zero hL1 hL2 hh D d1 d2 d3 hDc hd1c hd2c hd3c hd1 hd2 hd3 hdiv hlat1 hlat2 hbot,
        mul_zero]
    exact hmin_OC D hD_sq_int hD_cross_int hflux0
  exact ⟨hmin_SC, hmin_OC, hU_OC_eq, hU_SC_eq, hk_le, hkD_lt, hkeff_eq, hkeff_eq2, hmin_OC_divfree⟩

/-- Theorem 5(c), exact maximizing-eigenspace saturation characterization (TeX Theorem 5(c)):
for any `m : FlexoMaterialPoint` with `H_D ≻ 0` and nonzero bending strain-gradient tensor
`η_bend : Fin 18 → ℝ`, the bending-channel coupling `κ_bend²` satisfies `κ_bend² ≤ κ_D²`, and
saturates the full tensor ceiling (`κ_bend² = κ_D²`) if and only if the weighted bending vector
`v = H_D^{1/2} η_bend` lies in the maximizing eigenspace of
`S_op = H_D^{-1/2} μᵀ ε_tot⁻¹ μ H_D^{-1/2}`, i.e., `S_op v = κ_D² v`. -/
theorem theorem5c_saturation_iff (m : FlexoMaterialPoint) (hHD : m.H_D.PosDef)
    (η_bend : Fin 18 → ℝ) (hη : η_bend ≠ 0) :
    let kappa_bend2 := quadForm m.epsTot⁻¹ (m.mu.mulVec η_bend) / quadForm m.H_D η_bend
    let S_op : Matrix (Fin 18) (Fin 18) ℝ :=
      (posDefSqrt hHD)⁻¹ * m.muᵀ * m.epsTot⁻¹ * m.mu * (posDefSqrt hHD)⁻¹
    let v : Fin 18 → ℝ := (posDefSqrt hHD).mulVec η_bend
    kappa_bend2 ≤ m.kappaDSq ∧
    (kappa_bend2 = m.kappaDSq ↔ S_op.mulVec v = m.kappaDSq • v) := by
  intro kappa_bend2 S_op v
  have hHD_pos : 0 < quadForm m.H_D η_bend := quadForm_pos_of_posDef hHD hη
  have hsqrt_pd : (posDefSqrt hHD).PosDef := posDefSqrt_posDef hHD
  have hsqrt_T : (posDefSqrt hHD)ᵀ = posDefSqrt hHD :=
    (isHermitian_iff_transpose _).mp (posDefSqrt_isHermitian hHD)
  have hsqrt_inv_T : (posDefSqrt hHD)⁻¹ᵀ = (posDefSqrt hHD)⁻¹ :=
    (isHermitian_iff_transpose _).mp hsqrt_pd.inv.1
  have hS_herm : S_op.IsHermitian := by
    rw [isHermitian_iff_transpose]
    have heps_T : m.epsTot⁻¹ᵀ = m.epsTot⁻¹ := (isHermitian_iff_transpose _).mp (epsTot_posDef m).inv.1
    simp [S_op, Matrix.transpose_mul, Matrix.mul_assoc, hsqrt_inv_T, heps_T]
  have hvv : dotProduct v v = quadForm m.H_D η_bend := by
    dsimp [v]
    have h1 : quadForm (1 : Matrix (Fin 18) (Fin 18) ℝ) ((posDefSqrt hHD).mulVec η_bend) =
        quadForm ((posDefSqrt hHD)ᵀ * 1 * (posDefSqrt hHD)) η_bend :=
      (quadForm_conj 1 (posDefSqrt hHD) η_bend).symm
    rw [Matrix.mul_one, hsqrt_T, posDefSqrt_mul_self hHD] at h1
    simpa [quadForm] using h1
  have hquad_S : ∀ w : Fin 18 → ℝ,
      quadForm S_op w = quadForm m.epsTot⁻¹ (m.mu.mulVec ((posDefSqrt hHD)⁻¹.mulVec w)) := by
    intro w
    dsimp [S_op]
    have h1 : (posDefSqrt hHD)⁻¹ * m.muᵀ * m.epsTot⁻¹ * m.mu * (posDefSqrt hHD)⁻¹ =
        (m.mu * (posDefSqrt hHD)⁻¹)ᵀ * m.epsTot⁻¹ * (m.mu * (posDefSqrt hHD)⁻¹) := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc, hsqrt_inv_T]
    rw [h1, quadForm_conj, Matrix.mulVec_mulVec]
  have hquad_Sv : quadForm S_op v = quadForm m.epsTot⁻¹ (m.mu.mulVec η_bend) := by
    rw [hquad_S v]
    dsimp [v]
    rw [posDef_inv_mulVec_mulVec hsqrt_pd]
  have hle : kappa_bend2 ≤ m.kappaDSq :=
    (div_le_iff₀ hHD_pos).mpr (quadForm_le_kappaSq_mul (epsTot_posDef m) hHD m.mu η_bend)
  -- `P := κ_D² I - S_op` is real symmetric PSD:
  let P : Matrix (Fin 18) (Fin 18) ℝ := m.kappaDSq • (1 : Matrix (Fin 18) (Fin 18) ℝ) - S_op
  have hP_herm : P.IsHermitian :=
    (isHermitian_smul_real Matrix.isHermitian_one m.kappaDSq).sub hS_herm
  have hP_nn : ∀ w : Fin 18 → ℝ, 0 ≤ quadForm P w := by
    intro w
    dsimp [P]
    rw [quadForm_sub_matrix, quadForm_smul_matrix, hquad_S w]
    set η := (posDefSqrt hHD)⁻¹.mulVec w
    have hww : dotProduct w w = quadForm m.H_D η := by
      have hw : w = (posDefSqrt hHD).mulVec η := (posDef_mulVec_inv_mulVec hsqrt_pd w).symm
      have h1 : quadForm (1 : Matrix (Fin 18) (Fin 18) ℝ) ((posDefSqrt hHD).mulVec η) =
          quadForm ((posDefSqrt hHD)ᵀ * 1 * (posDefSqrt hHD)) η :=
        (quadForm_conj 1 (posDefSqrt hHD) η).symm
      rw [Matrix.mul_one, hsqrt_T, posDefSqrt_mul_self hHD] at h1
      rw [hw]; simpa [quadForm] using h1
    have h1 : quadForm (1 : Matrix (Fin 18) (Fin 18) ℝ) w = dotProduct w w := by simp [quadForm]
    rw [h1, hww]
    have hq_le := quadForm_le_kappaSq_mul (epsTot_posDef m) hHD m.mu η
    change 0 ≤ m.kappaDSq * quadForm m.H_D η - quadForm m.epsTot⁻¹ (m.mu.mulVec η)
    dsimp [FlexoMaterialPoint.kappaDSq]
    linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have hPv0 : quadForm P v = 0 := by
      dsimp [P]
      rw [quadForm_sub_matrix, quadForm_smul_matrix, hquad_Sv]
      have h1 : quadForm (1 : Matrix (Fin 18) (Fin 18) ℝ) v = quadForm m.H_D η_bend := by
        simpa [quadForm] using hvv
      rw [h1]
      have hmul := (div_eq_iff (ne_of_gt hHD_pos)).mp heq
      linarith
    -- For any symmetric PSD matrix `P`, `quadForm P v = 0 → P.mulVec v = 0`:
    have hPmul0 : P.mulVec v = 0 := by
      by_contra hne
      set w := P.mulVec v
      have hww_pos : 0 < dotProduct w w := dotProduct_self_pos hne
      have hq_exp : ∀ t : ℝ, quadForm P (v + t • w) =
          2 * t * dotProduct w w + t ^ 2 * quadForm P w := by
        intro t
        have hsym : dotProduct w (P.mulVec v) = dotProduct v (P.mulVec w) :=
          dotProduct_mulVec_symm hP_herm w v
        have h1 : quadForm P (v + t • w) =
            quadForm P v + 2 * t * dotProduct v (P.mulVec w) + t ^ 2 * quadForm P w := by
          simp only [quadForm, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
            add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]
          ring
        rw [h1, hPv0, ← hsym]
        dsimp [w]; ring
      let t0 : ℝ := -(dotProduct w w) / (quadForm P w + 1)
      have hden : 0 < quadForm P w + 1 := by linarith [hP_nn w]
      have hnn := hP_nn (v + t0 • w)
      rw [hq_exp t0] at hnn
      have hcalc : 2 * t0 * dotProduct w w + t0 ^ 2 * quadForm P w =
          -(dotProduct w w) ^ 2 * (quadForm P w + 2) / (quadForm P w + 1) ^ 2 := by
        dsimp [t0]; field_simp [ne_of_gt hden]; ring
      rw [hcalc] at hnn
      have hneg : -(dotProduct w w) ^ 2 * (quadForm P w + 2) / (quadForm P w + 1) ^ 2 < 0 := by
        have hnum : 0 < (dotProduct w w) ^ 2 * (quadForm P w + 2) := by
          nlinarith [sq_pos_of_pos hww_pos, hP_nn w]
        exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hden)
      linarith
    have hsub : m.kappaDSq • v - S_op.mulVec v = 0 := by
      simpa [P, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hPmul0
    exact (sub_eq_zero.mp hsub).symm
  · intro heig
    dsimp [kappa_bend2]
    rw [div_eq_iff (ne_of_gt hHD_pos), ← hquad_Sv, ← hvv]
    simp [quadForm, heig, dotProduct_smul, smul_eq_mul]

/-! ## 6. Theorem 5(d): Christoffel–Lifshitz Stability, Exact `m3̄m` Gap & Spinodal -/

/-- Theorem 5(d)(i): Pointwise Lifshitz energy square completion in strain `ε`. -/
theorem theorem5d_i_lifshitz_coercivity {nP : ℕ}
    {C : Matrix (Fin 6) (Fin 6) ℝ} (hC : C.PosDef)
    (G : Matrix (Fin nP) (Fin nP) ℝ) (fL : Matrix (Fin 6) (Fin nP) ℝ)
    {δ : ℝ} (hGeff : MatrixUniformPosDef (G - fLᵀ * C⁻¹ * fL) δ)
    {γ4 : ℝ} (_hγ4 : 0 ≤ γ4)
    {α : Matrix (Fin 3) (Fin 3) ℝ} (_hα : α.PosDef)
    (ε : Fin 6 → ℝ) (gradP : Fin nP → ℝ) (hessPNormSq : ℝ) (_hhess : 0 ≤ hessPNormSq)
    (P : Fin 3 → ℝ) :
    (1 / 2) * δ * dotProduct gradP gradP + (γ4 / 2) * hessPNormSq + (1 / 2) * quadForm α P ≤
      (1 / 2) * quadForm C ε + (1 / 2) * quadForm G gradP + (γ4 / 2) * hessPNormSq -
        dotProduct ε (fL.mulVec gradP) + (1 / 2) * quadForm α P := by
  have hsq := schur_square_completion G fL hC gradP ε
  have hCnn : 0 ≤ quadForm C (ε - C⁻¹.mulVec (fL.mulVec gradP)) :=
    quadForm_nonneg_of_posDef hC _
  have hGge : δ * dotProduct gradP gradP ≤ quadForm (G - fLᵀ * C⁻¹ * fL) gradP := hGeff.2.2 gradP
  linarith

/-- Exact injectivity of the 3D Saint-Venant symmetric-gradient compatibility matrix `S(n)`
for every nonzero wavevector `n ≠ 0` (`n_i u_j + n_j u_i = 0 ⇒ u = 0`). -/
theorem strainCompatMatrix_injective (n : Fin 3 → ℝ) (hn : n ≠ 0) :
    Function.Injective (strainCompatMatrix n).mulVec := by
  intro u v huv
  have hdiff : (strainCompatMatrix n).mulVec (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  suffices h0 : u - v = 0 from sub_eq_zero.mp h0
  set w := u - v
  have hrows : ∀ i : Fin 6, ((strainCompatMatrix n).mulVec w) i = 0 := fun i => congrFun hdiff i
  have r0 : n 0 * w 0 = 0 := by
    simpa [strainCompatMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hrows 0
  have r1 : n 1 * w 1 = 0 := by
    simpa [strainCompatMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hrows 1
  have r2 : n 2 * w 2 = 0 := by
    simpa [strainCompatMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hrows 2
  have r3 : n 2 * w 1 + n 1 * w 2 = 0 := by
    simpa [strainCompatMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hrows 3
  have r4 : n 2 * w 0 + n 0 * w 2 = 0 := by
    simpa [strainCompatMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hrows 4
  have r5 : n 1 * w 0 + n 0 * w 1 = 0 := by
    simpa [strainCompatMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hrows 5
  have hne : n 0 ≠ 0 ∨ n 1 ≠ 0 ∨ n 2 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hn; ext i; fin_cases i <;> tauto
  rcases hne with h0ne | h1ne | h2ne
  · have hw0 : w 0 = 0 := (mul_eq_zero.mp r0).resolve_left h0ne
    have hw1 : w 1 = 0 := by rw [hw0, mul_zero, zero_add] at r5; exact (mul_eq_zero.mp r5).resolve_left h0ne
    have hw2 : w 2 = 0 := by rw [hw0, mul_zero, zero_add] at r4; exact (mul_eq_zero.mp r4).resolve_left h0ne
    ext i; fin_cases i <;> assumption
  · have hw1 : w 1 = 0 := (mul_eq_zero.mp r1).resolve_left h1ne
    have hw0 : w 0 = 0 := by rw [hw1, mul_zero, add_zero] at r5; exact (mul_eq_zero.mp r5).resolve_left h1ne
    have hw2 : w 2 = 0 := by rw [hw1, mul_zero, zero_add] at r3; exact (mul_eq_zero.mp r3).resolve_left h1ne
    ext i; fin_cases i <;> assumption
  · have hw2 : w 2 = 0 := (mul_eq_zero.mp r2).resolve_left h2ne
    have hw0 : w 0 = 0 := by rw [hw2, mul_zero, add_zero] at r4; exact (mul_eq_zero.mp r4).resolve_left h2ne
    have hw1 : w 1 = 0 := by rw [hw2, mul_zero, add_zero] at r3; exact (mul_eq_zero.mp r3).resolve_left h2ne
    ext i; fin_cases i <;> assumption

/-- Helper: general compatibility inequality for an abstract `ChristoffelData`. -/
theorem theorem5d_ii_compatibility_le_abstract (d : ChristoffelData) :
    LoewnerLE d.M_comp d.M_unconstrained := by
  have hGamma : d.Gamma.PosDef := posDef_congr_inj d.hC d.hS_inj
  have hMcompH : d.M_comp.IsHermitian := by
    rw [isHermitian_iff_transpose]
    have hGT : d.Gamma⁻¹ᵀ = d.Gamma⁻¹ := (isHermitian_iff_transpose _).mp hGamma.inv.1
    simp [ChristoffelData.M_comp, Matrix.transpose_mul, Matrix.mul_assoc, hGT]
  have hMunH : d.M_unconstrained.IsHermitian := by
    rw [isHermitian_iff_transpose]
    have hCT : d.C⁻¹ᵀ = d.C⁻¹ := (isHermitian_iff_transpose _).mp d.hC.inv.1
    simp [ChristoffelData.M_unconstrained, Matrix.transpose_mul, Matrix.mul_assoc, hCT]
  rw [loewnerLE_iff hMcompH hMunH]
  intro p
  let u : Fin 3 → ℝ := d.Gamma⁻¹.mulVec (d.Bmat.mulVec p)
  let r : Fin 6 → ℝ := d.S.mulVec u - d.C⁻¹.mulVec (d.fL.mulVec p)
  have hr_nn : 0 ≤ quadForm d.C r := quadForm_nonneg_of_posDef d.hC r
  have hGamma_u : d.Gamma.mulVec u = d.Bmat.mulVec p := posDef_mulVec_inv_mulVec hGamma _
  have h1 : quadForm d.C (d.S.mulVec u) = quadForm d.M_comp p := by
    calc
      quadForm d.C (d.S.mulVec u) = quadForm d.Gamma u := by
        rw [ChristoffelData.Gamma, quadForm_conj]
      _ = dotProduct u (d.Bmat.mulVec p) := by simp [quadForm, hGamma_u]
      _ = quadForm d.Gamma⁻¹ (d.Bmat.mulVec p) := by
        simp only [u, quadForm]; exact dotProduct_comm _ _
      _ = quadForm d.M_comp p := (quadForm_conj d.Gamma⁻¹ d.Bmat p).symm
  have h2 : dotProduct (d.S.mulVec u) (d.fL.mulVec p) = quadForm d.M_comp p := by
    calc
      dotProduct (d.S.mulVec u) (d.fL.mulVec p) = dotProduct u (d.Bmat.mulVec p) := by
        simp [ChristoffelData.Bmat, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
          ← Matrix.mulVec_mulVec]
      _ = quadForm d.Gamma⁻¹ (d.Bmat.mulVec p) := by
        simp only [u, quadForm]; exact dotProduct_comm _ _
      _ = quadForm d.M_comp p := (quadForm_conj d.Gamma⁻¹ d.Bmat p).symm
  have h3 : quadForm d.C (d.C⁻¹.mulVec (d.fL.mulVec p)) = quadForm d.M_unconstrained p := by
    rw [ChristoffelData.M_unconstrained, quadForm_conj]
    simp only [quadForm, posDef_mulVec_inv_mulVec d.hC, dotProduct_comm]
  have h4 : dotProduct (d.C⁻¹.mulVec (d.fL.mulVec p)) (d.C.mulVec (d.S.mulVec u)) =
      quadForm d.M_comp p := by
    rw [dotProduct_mulVec_symm d.hC.1, posDef_mulVec_inv_mulVec d.hC]; exact h2
  have hexp : quadForm d.C r = quadForm d.M_unconstrained p - quadForm d.M_comp p := by
    have hsym : dotProduct (d.S.mulVec u) (d.C.mulVec (d.C⁻¹.mulVec (d.fL.mulVec p))) =
        quadForm d.M_comp p := by
      rw [posDef_mulVec_inv_mulVec d.hC]; exact h2
    simp only [quadForm, r, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct] at h1 h3 h4 hsym ⊢
    linarith
  linarith

/-- Theorem 5(d)(ii), general 3D anisotropic Christoffel–Lifshitz compatibility inequality:
for ANY `6 × 6` SPD elastic stiffness `C`, ANY `6 × 3` directional coupling `f_L`, and ANY nonzero
wavevector `n : Fin 3 → ℝ`, with the explicit 3D Saint-Venant symmetric-gradient matrix
`S = strainCompatMatrix n`, the acoustic tensor `Γ = Sᵀ C S` is strictly positive definite and
`M_comp = Bᵀ Γ⁻¹ B ⪯ f_Lᵀ C⁻¹ f_L` in the Loewner order on `3 × 3` symmetric matrices. -/
theorem theorem5d_ii_compatibility_le
    (C : Matrix (Fin 6) (Fin 6) ℝ) (hC : C.PosDef)
    (fL : Matrix (Fin 6) (Fin 3) ℝ) (n : Fin 3 → ℝ) (hn : n ≠ 0) :
    let S := strainCompatMatrix n
    let Gamma := Sᵀ * C * S
    let B := Sᵀ * fL
    let M_comp := Bᵀ * Gamma⁻¹ * B
    Gamma.PosDef ∧ LoewnerLE M_comp (fLᵀ * C⁻¹ * fL) := by
  intro S Gamma B M_comp
  let d : ChristoffelData := ⟨C, hC, fL, S, strainCompatMatrix_injective n hn⟩
  exact ⟨posDef_congr_inj hC (strainCompatMatrix_injective n hn),
    theorem5d_ii_compatibility_le_abstract d⟩

/-- Theorem 5(d)(ii), exact holohedral cubic (`m3̄m`) Saint-Venant compatibility gap along `[100]`
(Eq. (7.5) / `eq:thm5_christoffel`): proved directly from the full `6 × 6` cubic stiffness
`cubicC6 c11 c12 c44`, the `6 × 3` `[100]` coupling `cubicFL6 f11 f12 f44`, and the 3D
compatibility matrix `S = strainCompatMatrix ![1, 0, 0]`. -/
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
  intro C fL S Gamma B M_comp gap
  have hc11 : 0 < c11 := by linarith
  have hne1 : c11 ≠ 0 := ne_of_gt hc11
  have hne2 : c11 - c12 ≠ 0 := ne_of_gt hc_shear
  have hne3 : c11 + 2 * c12 ≠ 0 := ne_of_gt hc_bulk
  have hne44 : c44 ≠ 0 := ne_of_gt hc44
  have hC_pd : C.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [isHermitian_iff_transpose]; ext i j; fin_cases i <;> fin_cases j <;> rfl
    · intro v hv
      have hquad : star v ⬝ᵥ C.mulVec v =
          ((c11 + 2 * c12) / 3) * (v 0 + v 1 + v 2) ^ 2 +
          ((c11 - c12) / 3) * ((v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 0) ^ 2) +
          c44 * ((v 3) ^ 2 + (v 4) ^ 2 + (v 5) ^ 2) := by
        simp [C, cubicC6, Matrix.mulVec, dotProduct, Fin.sum_univ_six, star_trivial]
        ring
      rw [hquad]
      by_contra hle; push Not at hle
      have ht1 : 0 ≤ ((c11 + 2 * c12) / 3) * (v 0 + v 1 + v 2) ^ 2 := by positivity
      have ht2 : 0 ≤ ((c11 - c12) / 3) * ((v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 0) ^ 2) := by positivity
      have ht3 : 0 ≤ c44 * ((v 3) ^ 2 + (v 4) ^ 2 + (v 5) ^ 2) := by positivity
      have hz1 : v 0 + v 1 + v 2 = 0 := by
        by_contra h; nlinarith [mul_pos (div_pos hc_bulk (by norm_num : (0 : ℝ) < 3)) (sq_pos_of_ne_zero h)]
      have hz2 : (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 0) ^ 2 = 0 := by
        by_contra h
        have hpos : 0 < (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 0) ^ 2 :=
          lt_of_le_of_ne (by positivity) (Ne.symm h)
        nlinarith [mul_pos (div_pos hc_shear (by norm_num : (0 : ℝ) < 3)) hpos]
      have hz3 : (v 3) ^ 2 + (v 4) ^ 2 + (v 5) ^ 2 = 0 := by
        by_contra h
        have hpos : 0 < (v 3) ^ 2 + (v 4) ^ 2 + (v 5) ^ 2 :=
          lt_of_le_of_ne (by positivity) (Ne.symm h)
        nlinarith [mul_pos hc44 hpos]
      have h01 : v 0 = v 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
        linarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 0), hz2]))
      have h12 : v 1 = v 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
        linarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 0), hz2]))
      have hv0 : v 0 = 0 := by linarith
      have hv1 : v 1 = 0 := by linarith
      have hv2 : v 2 = 0 := by linarith
      have hv3 : v 3 = 0 := sq_eq_zero_iff.mp (by
        linarith [sq_nonneg (v 3), sq_nonneg (v 4), sq_nonneg (v 5), hz3])
      have hv4 : v 4 = 0 := sq_eq_zero_iff.mp (by
        linarith [sq_nonneg (v 3), sq_nonneg (v 4), sq_nonneg (v 5), hz3])
      have hv5 : v 5 = 0 := sq_eq_zero_iff.mp (by
        linarith [sq_nonneg (v 3), sq_nonneg (v 4), sq_nonneg (v 5), hz3])
      apply hv; ext i; fin_cases i <;> assumption
  have hn_ne : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := by
    intro h; have := congrFun h 0; norm_num at this
  have hGamma_pd : Gamma.PosDef := posDef_congr_inj hC_pd (strainCompatMatrix_injective _ hn_ne)
  have hGamma_eq : Gamma = Matrix.diagonal ![c11, c44, c44] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Gamma, S, C, strainCompatMatrix, cubicC6, Matrix.mul_apply, Fin.sum_univ_six]
  have hGamma_inv : Gamma⁻¹ = Matrix.diagonal ![c11⁻¹, c44⁻¹, c44⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hGamma_eq, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hne1, hne44]
  have hB_eq : B = Matrix.diagonal ![f11, f44, f44] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, S, fL, strainCompatMatrix, cubicFL6, Matrix.mul_apply, Fin.sum_univ_six]
  have hMcomp_eq : M_comp = Matrix.diagonal ![f11 ^ 2 / c11, f44 ^ 2 / c44, f44 ^ 2 / c44] := by
    dsimp [M_comp]
    rw [hB_eq, hGamma_inv, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [div_eq_mul_inv, pow_two, mul_comm, mul_assoc]
  -- Explicit inverse of `cubicC6 c11 c12 c44`:
  let a := (c11 + c12) / ((c11 - c12) * (c11 + 2 * c12))
  let b := -c12 / ((c11 - c12) * (c11 + 2 * c12))
  let Cinv : Matrix (Fin 6) (Fin 6) ℝ :=
    !![a, b, b, 0, 0, 0;
       b, a, b, 0, 0, 0;
       b, b, a, 0, 0, 0;
       0, 0, 0, c44⁻¹, 0, 0;
       0, 0, 0, 0, c44⁻¹, 0;
       0, 0, 0, 0, 0, c44⁻¹]
  have hne3' : c11 + c12 * 2 ≠ 0 := by linarith
  have hab1 : c11 * a + c12 * b + c12 * b = 1 := by
    dsimp [a, b]; field_simp [hne2, hne3, hne3']; ring
  have hab0 : c12 * a + c11 * b + c12 * b = 0 := by
    dsimp [a, b]; field_simp [hne2, hne3, hne3']; ring
  have hC_inv : C⁻¹ = Cinv := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, Cinv, cubicC6, Matrix.mul_apply, Fin.sum_univ_six, hne44] <;>
      linarith [hab1, hab0]
  have hgap_alg : (f11 * a + f12 * b + f12 * b) * f11 + (f11 * b + f12 * a + f12 * b) * f12 +
      (f11 * b + f12 * b + f12 * a) * f12 - f11 ^ 2 / c11 = gap := by
    dsimp [a, b, gap]; field_simp [hne1, hne2, hne3, hne3']; ring
  have hdiff_eq : fLᵀ * C⁻¹ * fL - M_comp = Matrix.diagonal ![gap, 0, 0] := by
    rw [hC_inv, hMcomp_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [fL, Cinv, cubicFL6, Matrix.mul_apply, Fin.sum_univ_six]
    all_goals first | linarith [hgap_alg] | (field_simp [hne44]; ring)
  have hgap_nn : 0 ≤ gap := by dsimp [gap]; positivity
  exact ⟨hC_pd, hGamma_pd, hMcomp_eq, hdiff_eq, hgap_nn⟩

/-- Theorem 5(d)(ii), exact `γ₄ > 0` biquadratic mode-competition criterion. -/
theorem theorem5d_ii_gamma4_criterion {α_eff g_eff γ4 : ℝ}
    (hα : 0 < α_eff) (hγ4 : 0 < γ4) :
    (∃ k : ℝ, 0 ≤ k ∧ α_eff + g_eff * k ^ 2 + γ4 * k ^ 4 < 0) ↔
      g_eff < -2 * Real.sqrt (γ4 * α_eff) := by
  constructor
  · rintro ⟨k, _, hk⟩
    have hsq : 0 ≤ (Real.sqrt γ4 * k ^ 2 - Real.sqrt α_eff) ^ 2 := sq_nonneg _
    have h1 : (Real.sqrt γ4 * k ^ 2 - Real.sqrt α_eff) ^ 2 =
        γ4 * k ^ 4 - 2 * Real.sqrt (γ4 * α_eff) * k ^ 2 + α_eff := by
      have hsr : Real.sqrt γ4 * Real.sqrt α_eff = Real.sqrt (γ4 * α_eff) :=
        (Real.sqrt_mul (le_of_lt hγ4) α_eff).symm
      calc
        (Real.sqrt γ4 * k ^ 2 - Real.sqrt α_eff) ^ 2
            = (Real.sqrt γ4) ^ 2 * k ^ 4 - 2 * (Real.sqrt γ4 * Real.sqrt α_eff) * k ^ 2 +
                (Real.sqrt α_eff) ^ 2 := by ring
        _ = γ4 * k ^ 4 - 2 * Real.sqrt (γ4 * α_eff) * k ^ 2 + α_eff := by
            rw [Real.sq_sqrt (le_of_lt hγ4), Real.sq_sqrt (le_of_lt hα), hsr]
    have h2 : (g_eff + 2 * Real.sqrt (γ4 * α_eff)) * k ^ 2 < 0 := by linarith
    have hk2 : 0 < k ^ 2 := by
      by_contra hle; push Not at hle
      have hk0 : k = 0 := by nlinarith
      subst hk0; linarith
    have : g_eff + 2 * Real.sqrt (γ4 * α_eff) < 0 := by nlinarith
    linarith
  · intro hg
    have hg_neg : g_eff < 0 := by linarith [Real.sqrt_nonneg (γ4 * α_eff)]
    let kstar := Real.sqrt (-g_eff / (2 * γ4))
    refine ⟨kstar, Real.sqrt_nonneg _, ?_⟩
    have hk2 : kstar ^ 2 = -g_eff / (2 * γ4) :=
      Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
    have hval : α_eff + g_eff * kstar ^ 2 + γ4 * kstar ^ 4 = α_eff - g_eff ^ 2 / (4 * γ4) := by
      have hk4 : kstar ^ 4 = (kstar ^ 2) ^ 2 := by ring
      rw [hk4, hk2]
      field_simp [ne_of_gt hγ4]; ring
    rw [hval]
    have hsq_gt : 4 * (γ4 * α_eff) < g_eff ^ 2 := by
      have h1 : 2 * Real.sqrt (γ4 * α_eff) < -g_eff := by linarith
      have h2 : 0 ≤ 2 * Real.sqrt (γ4 * α_eff) := by positivity
      have h3 : (2 * Real.sqrt (γ4 * α_eff)) ^ 2 < (-g_eff) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt (le_of_lt (mul_pos hγ4 hα))] at h3
      linarith
    have hdiv : α_eff < g_eff ^ 2 / (4 * γ4) := by rw [lt_div_iff₀ (by linarith)]; linarith
    linarith

/-- Theorem 5(d)(iii), uniform-curvature homogeneous axial spinodal threshold `K_c(λ₀)`. -/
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
      (|K| < Kc → 0 < |K| → ∃ p, W' p = 0 ∧ 0 < W'' p ∧ f_eff * K * p < 0)) := by
  intro W' W''
  have hderiv : ∀ p, HasDerivAt (axialFlexoPotential β P_s lam0 f_eff K) (W' p) p := by
    intro p
    unfold axialFlexoPotential
    have hp2 : HasDerivAt (fun x : ℝ => x ^ 2 - P_s ^ 2) (2 * p) p := by
      simpa using (hasDerivAt_pow 2 p).sub_const (P_s ^ 2)
    have hsq : HasDerivAt (fun x : ℝ => (x ^ 2 - P_s ^ 2) ^ 2) (2 * (p ^ 2 - P_s ^ 2) ^ 1 * (2 * p)) p :=
      hp2.pow 2
    have hterm1 : HasDerivAt (fun x : ℝ => (β / 4) * (x ^ 2 - P_s ^ 2) ^ 2)
        ((β / 4) * (2 * (p ^ 2 - P_s ^ 2) ^ 1 * (2 * p))) p := hsq.const_mul (β / 4)
    have hterm2 : HasDerivAt (fun x : ℝ => (lam0 / 2) * x ^ 2)
        ((lam0 / 2) * (2 * p ^ 1)) p := (hasDerivAt_pow 2 p).const_mul (lam0 / 2)
    have hterm3 : HasDerivAt (fun x : ℝ => f_eff * K * x) (f_eff * K * 1) p :=
      (hasDerivAt_id p).const_mul (f_eff * K)
    have hcomb := (hterm1.add hterm2).sub hterm3
    convert hcomb using 1
    dsimp [W']; ring
  have hnodw : β * P_s ^ 2 ≤ lam0 → ∀ p, 0 ≤ W'' p := fun h p => by
    dsimp [W'']; nlinarith [sq_nonneg p]
  refine ⟨hderiv, hnodw, fun hlam => ?_⟩
  intro a Kc
  have ha : 0 < a := sub_pos.mpr hlam
  have h3β : 0 < 3 * β := by linarith
  have hsq3β : 0 < Real.sqrt (3 * β) := Real.sqrt_pos.mpr h3β
  have hf_pos : 0 < |f_eff| := abs_pos.mpr hf
  set p_spin := Real.sqrt (a / (3 * β))
  have hp_spin_pos : 0 < p_spin := Real.sqrt_pos.mpr (div_pos ha h3β)
  have hp_spin_sq : p_spin ^ 2 = a / (3 * β) := Real.sq_sqrt (le_of_lt (div_pos ha h3β))
  have hEspin : 2 * a * p_spin / 3 = |f_eff| * Kc := by
    have ha32 : a ^ (3 / 2 : ℝ) = a * Real.sqrt a := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one, Real.sqrt_eq_rpow]
    dsimp [Kc, p_spin]
    rw [ha32, Real.sqrt_div (le_of_lt ha)]
    field_simp [ne_of_gt hsq3β, ne_of_gt hf_pos]
  constructor
  · intro p hW' hW'' hopp
    have hfk_eq : f_eff * K = p * (β * p ^ 2 - a) := by dsimp [W', a] at hW'; linarith
    have hp_ne : p ≠ 0 := by intro h0; subst h0; simp at hopp
    have habs_p : p_spin < |p| := by
      have h1 : p_spin ^ 2 < |p| ^ 2 := by
        rw [hp_spin_sq, sq_abs]
        dsimp [W'', a] at hW''
        rw [div_lt_iff₀ h3β]; linarith
      nlinarith [abs_nonneg p, hp_spin_pos]
    have hfk_abs : |f_eff| * |K| = a * |p| - β * |p| ^ 3 := by
      have hneg : β * p ^ 2 - a < 0 := by
        rw [hfk_eq] at hopp
        have : p ^ 2 * (β * p ^ 2 - a) < 0 := by linarith
        nlinarith [sq_pos_of_ne_zero hp_ne]
      have h1 : |f_eff * K| = |p| * |β * p ^ 2 - a| := by rw [hfk_eq, abs_mul]
      rw [abs_mul, abs_of_neg hneg] at h1
      rw [h1, ← sq_abs p]; ring
    have hcubic : 2 * a * p_spin / 3 - (a * |p| - β * |p| ^ 3) =
        β * (|p| - p_spin) ^ 2 * (|p| + 2 * p_spin) := by
      have ha_eq : a = 3 * β * p_spin ^ 2 := by
        have := congrArg (· * (3 * β)) hp_spin_sq
        field_simp [ne_of_gt h3β] at this; linarith
      rw [ha_eq]; ring
    have hdiff_pos : 0 < β * (|p| - p_spin) ^ 2 * (|p| + 2 * p_spin) := by
      have h1 : 0 < (|p| - p_spin) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt habs_p))
      have h2 : 0 < |p| + 2 * p_spin := by linarith [abs_nonneg p]
      exact mul_pos (mul_pos hβ h1) h2
    have hlt : |f_eff| * |K| < |f_eff| * Kc := by linarith
    exact lt_of_mul_lt_mul_left hlt (le_of_lt hf_pos)
  · intro hKlt hKpos
    set p_max := Real.sqrt (a / β)
    have hp_max_sq : p_max ^ 2 = a / β := Real.sq_sqrt (le_of_lt (div_pos ha hβ))
    have hp_spin_lt_max : p_spin < p_max := by
      refine Real.sqrt_lt_sqrt (le_of_lt (div_pos ha h3β)) ?_
      rw [div_lt_div_iff₀ h3β hβ]; nlinarith
    let g : ℝ → ℝ := fun x => a * x - β * x ^ 3
    have hg_cont : ContinuousOn g (Set.Icc p_spin p_max) := by fun_prop
    have hg_left : g p_spin = |f_eff| * Kc := by
      have ha_eq : a = 3 * β * p_spin ^ 2 := by
        have := congrArg (· * (3 * β)) hp_spin_sq
        field_simp [ne_of_gt h3β] at this; linarith
      dsimp [g]; rw [← hEspin, ha_eq]; ring
    have hg_right : g p_max = 0 := by
      dsimp [g]
      have : p_max ^ 3 = p_max ^ 2 * p_max := by ring
      rw [this, hp_max_sq]; field_simp [ne_of_gt hβ]; ring
    have hval_mem : |f_eff * K| ∈ Set.Ioo (g p_max) (g p_spin) := by
      rw [hg_right, hg_left, abs_mul]
      exact ⟨mul_pos hf_pos hKpos, mul_lt_mul_of_pos_left hKlt hf_pos⟩
    obtain ⟨x, hxIcc, hgx⟩ :=
      intermediate_value_Icc' (le_of_lt hp_spin_lt_max) hg_cont (Set.Ioo_subset_Icc_self hval_mem)
    have hx_gt : p_spin < x := by
      refine lt_of_le_of_ne hxIcc.1 ?_
      intro heq
      have h1 : |f_eff * K| = g p_spin := by rw [← hgx, ← heq]
      exact ne_of_lt hval_mem.2 h1
    have hx_pos : 0 < x := lt_trans hp_spin_pos hx_gt
    have hfk_ne : f_eff * K ≠ 0 := mul_ne_zero hf (abs_pos.mp hKpos)
    by_cases hfk_pos : 0 < f_eff * K
    · refine ⟨-x, ?_, ?_, ?_⟩
      · have hgx' : a * x - β * x ^ 3 = f_eff * K := by simpa [g, abs_of_pos hfk_pos] using hgx
        dsimp [W', a]; linarith
      · dsimp [W'', a]
        have : p_spin ^ 2 < x ^ 2 := by nlinarith
        rw [hp_spin_sq, div_lt_iff₀ h3β] at this; nlinarith
      · nlinarith
    · have hfk_neg : f_eff * K < 0 := lt_of_le_of_ne (not_lt.mp hfk_pos) hfk_ne
      refine ⟨x, ?_, ?_, ?_⟩
      · have hgx' : a * x - β * x ^ 3 = -(f_eff * K) := by simpa [g, abs_of_neg hfk_neg] using hgx
        dsimp [W', a]; linarith
      · dsimp [W'', a]
        have : p_spin ^ 2 < x ^ 2 := by nlinarith
        rw [hp_spin_sq, div_lt_iff₀ h3β] at this; nlinarith
      · nlinarith

end FerroelectricLimits.Theorem5
