-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FerroelectricLimits.Defs
public import FerroelectricLimits.Proofs.Theorem5Flexo
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic

/-!
# Concrete Compiled Non-Vacuous Witnesses for `FerroelectricLimits`

Demonstrates in Lean that all abstract hypotheses of Theorem 5 (`FlexoMaterialPoint`,
`FlexoBody`, `FlexoBody.UniformlyStable`, `FlexoDispMinAttainment`, `FlexoLoadAttainment`,
`ChristoffelData`) as well as the typed input setups for Theorems 1–2 (`BallSpectralSetup`,
`LipschitzDepolSetup`, `VoigtClampedData`) are jointly satisfiable on concrete non-degenerate
examples (with nonzero coupling, strictly positive energies, and non-trivial strict inequalities).
Note: these are witnesses for the abstract structures (for instance, the constant-`D` examples
have nonzero `x₁`-face flux and do not model the insulated lateral faces of the plate in
Theorem 5(c), and the ball/Lipschitz setups use finite-dimensional spectral models).

All proofs are complete and use only standard Lean foundations.
-/

@[expose] public section

namespace FerroelectricLimits.Witness

open scoped BigOperators Matrix
open MeasureTheory FerroelectricLimits.Theorem5

/-! ## 1. Unit-Area 3D Plate Domain `(0, 1) × (0, 1) × (-1/2, 1/2)` -/

/-- The open 3D box `Ω_box = (0, 1) × (0, 1) × (-1/2, 1/2) ⊂ ℝ³`. -/
noncomputable def unitBoxSet : Set (Fin 3 → ℝ) :=
  Set.univ.pi ![Set.Ioo (0 : ℝ) 1, Set.Ioo (0 : ℝ) 1, Set.Ioo (-1 / 2 : ℝ) (1 / 2)]

lemma unitBoxSet_volume : volume unitBoxSet = 1 := by
  rw [unitBoxSet, MeasureTheory.volume_pi_pi]
  simp [Fin.prod_univ_three, Real.volume_Ioo]
  norm_num

lemma unitBoxSet_isOpen : IsOpen unitBoxSet := by
  refine isOpen_set_pi Set.finite_univ fun i _ => ?_
  fin_cases i <;> exact isOpen_Ioo

lemma unitBoxSet_isConnected : IsConnected unitBoxSet := by
  refine ⟨⟨![1 / 2, 1 / 2, 0], ?_⟩, ?_⟩
  · intro i _
    fin_cases i <;> simp <;> norm_num
  · refine isPreconnected_univ_pi fun i => ?_
    fin_cases i <;> exact isPreconnected_Ioo

lemma unitBoxSet_isBounded : Bornology.IsBounded unitBoxSet := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  have hi := hx i (Set.mem_univ i)
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> dsimp at hi ⊢
  · have h0 : x 0 ∈ Set.Ioo (0 : ℝ) 1 := hi
    constructor <;> linarith [h0.1, h0.2]
  · have h1 : x 1 ∈ Set.Ioo (0 : ℝ) 1 := hi
    constructor <;> linarith [h1.1, h1.2]
  · have h2 : x 2 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := hi
    constructor <;> linarith [h2.1, h2.2]

/-- Concrete `BoundedDomain` instance on `(0, 1) × (0, 1) × (-1/2, 1/2)` with volume `1`. -/
noncomputable def unitBoxDomain : BoundedDomain where
  Ω := unitBoxSet
  isOpen := unitBoxSet_isOpen
  isConnected := unitBoxSet_isConnected
  isBounded := unitBoxSet_isBounded
  measurableSet := unitBoxSet_isOpen.measurableSet
  volume_pos := by rw [unitBoxSet_volume]; norm_num
  volume_ne_top := by rw [unitBoxSet_volume]; exact ENNReal.one_ne_top

/-! ## 2. Concrete Coupled Material Point (`κ_P² = 1/2`, `κ_D² = 1/3`) -/

/-- Nonzero flexocoupling matrix `f` with `f_{0,0} = 1` and all other entries `0`. -/
def witnessF : Matrix (Fin 3) (Fin 18) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

lemma posDef_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_smul_real Matrix.isHermitian_one c, fun v hv => ?_⟩
  simpa [Matrix.smul_mulVec, dotProduct_smul] using mul_pos hc (dotProduct_self_pos hv)

lemma posDef_one_real {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  simpa using posDef_smul_one (n := n) (c := 1) (by norm_num)

/-- Concrete Mindlin flexoelectric material point with `C = I`, `H = 2I`, `ε_b = I`,
`χ = I` (`ε_tot = 2I`), and nonzero coupling `f_{0,0} = 1`. -/
def witnessMat : FlexoMaterialPoint where
  C := 1
  H := (2 : ℝ) • 1
  eps_b := 1
  chi := 1
  f := witnessF
  hC := posDef_one_real
  hH := posDef_smul_one (by norm_num)
  hEps_b := posDef_one_real
  hChi := posDef_one_real

lemma witnessMat_epsTot : witnessMat.epsTot = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  simp [FlexoMaterialPoint.epsTot, witnessMat, two_smul]
  ring

lemma witnessMat_epsTot_inv :
    witnessMat.epsTot⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hmul : witnessMat.epsTot * ((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 1 := by
    rw [witnessMat_epsTot]
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  exact Matrix.inv_eq_right_inv hmul

lemma witnessMat_mu : witnessMat.mu = witnessF := by
  simp [FlexoMaterialPoint.mu, witnessMat]

lemma witnessMat_f_mulVec (η : Fin 18 → ℝ) :
    witnessF.mulVec η = Pi.single 0 (η 0) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, witnessF, Matrix.of_apply]
  by_cases hi : i = 0
  · subst hi; simp [Finset.sum_ite_eq']
  · simp [hi]

lemma quadForm_one_single {n : ℕ} (i : Fin n) (a : ℝ) :
    quadForm (1 : Matrix (Fin n) (Fin n) ℝ) (Pi.single i a) = a ^ 2 := by
  simp [quadForm, dotProduct, Pi.single_apply, sq]

lemma witnessMat_quadForm_H_E (η : Fin 18 → ℝ) :
    quadForm witnessMat.H_E η = 2 * dotProduct η η - (η 0) ^ 2 := by
  simp only [FlexoMaterialPoint.H_E, witnessMat, quadForm_sub_matrix, quadForm_conj,
    quadForm_smul_matrix, witnessMat_f_mulVec, quadForm_one_single]
  simp [quadForm]

lemma witnessMat_quadForm_H_D (η : Fin 18 → ℝ) :
    quadForm witnessMat.H_D η = 2 * dotProduct η η - (1 / 2 : ℝ) * (η 0) ^ 2 := by
  simp only [FlexoMaterialPoint.H_D, quadForm_add_matrix, quadForm_conj,
    witnessMat_quadForm_H_E, witnessMat_mu, witnessMat_epsTot_inv,
    quadForm_smul_matrix, witnessMat_f_mulVec, quadForm_one_single]
  ring

lemma witnessMat_H_D_uniformPosDef : MatrixUniformPosDef witnessMat.H_D (3 / 2) := by
  refine ⟨H_D_isHermitian witnessMat, by norm_num, fun η => ?_⟩
  rw [witnessMat_quadForm_H_D]
  have h0 : (η 0) ^ 2 ≤ dotProduct η η := by
    simpa [dotProduct, sq] using
      Finset.single_le_sum (fun i _ => sq_nonneg (η i)) (Finset.mem_univ (0 : Fin 18))
  linarith

lemma witnessMat_H_D_posDef : witnessMat.H_D.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨H_D_isHermitian witnessMat, fun η hη => ?_⟩
  change 0 < quadForm witnessMat.H_D η
  exact lt_of_lt_of_le (mul_pos (by norm_num) (dotProduct_self_pos hη))
    (witnessMat_H_D_uniformPosDef.2.2 η)

/-- Exact non-degenerate coupling factor `κ_D² = 1/3 ∈ (0, 1)` on `witnessMat`. -/
theorem witnessMat_kappaDSq : witnessMat.kappaDSq = 1 / 3 := by
  apply le_antisymm
  · rw [FlexoMaterialPoint.kappaDSq,
      kappaSq_le_iff (epsTot_posDef witnessMat) witnessMat_H_D_posDef witnessMat.mu (1 / 3)]
    intro η
    rw [witnessMat_epsTot_inv, witnessMat_mu, quadForm_smul_matrix,
      witnessMat_f_mulVec, quadForm_one_single, witnessMat_quadForm_H_D]
    have h0 : (η 0) ^ 2 ≤ dotProduct η η := by
      simpa [dotProduct, sq] using
        Finset.single_le_sum (fun i _ => sq_nonneg (η i)) (Finset.mem_univ (0 : Fin 18))
    linarith
  · let e0 : Fin 18 → ℝ := Pi.single 0 1
    have he0 : e0 ≠ 0 := by intro h; have := congrFun h 0; simp [e0] at this
    have hmem : quadForm witnessMat.epsTot⁻¹ (witnessMat.mu.mulVec e0) /
        quadForm witnessMat.H_D e0 ∈
        { r : ℝ | ∃ η : Fin 18 → ℝ, η ≠ 0 ∧
          r = quadForm witnessMat.epsTot⁻¹ (witnessMat.mu.mulVec η) / quadForm witnessMat.H_D η } :=
      ⟨e0, he0, rfl⟩
    have hval : quadForm witnessMat.epsTot⁻¹ (witnessMat.mu.mulVec e0) /
        quadForm witnessMat.H_D e0 = 1 / 3 := by
      rw [witnessMat_epsTot_inv, witnessMat_mu, quadForm_smul_matrix,
        witnessMat_f_mulVec, quadForm_one_single, witnessMat_quadForm_H_D]
      have h2 : dotProduct e0 e0 = 1 := by simp [e0, dotProduct, Pi.single_apply]
      have h3 : e0 0 = 1 := by simp [e0]
      rw [h2, h3]; norm_num
    rw [← hval]
    exact le_csSup (kappaSq_bddAbove (epsTot_posDef witnessMat) witnessMat_H_D_posDef witnessMat.mu) hmem

/-! ## 3. Concrete Non-Vacuous `FlexoBody` + `FlexoDispMinAttainment` Witness -/

/-- Concrete 3D unit-plate flexoelectric body with homogeneous `witnessMat` (`κ_D² = 1/3`),
single fixed unit-curvature bending displacement (`ε₁₁ = -x₃`, `η₁₁₃ = -1`),
`D_OC = {0}`, `D_SC = {constant fields}` (attaining `D_SC = μ η = Pi.single 0 (-1)`). -/
noncomputable def witnessFlexoBody : FlexoBody where
  domain := unitBoxDomain
  mat := fun _ => witnessMat
  Disp := Unit
  eps := fun _ x => Pi.single (0 : Fin 6) (-x 2)
  eta := fun _ _ => Pi.single (0 : Fin 18) (-1)
  eta_zero_of_eps_zero := by
    intro _ heps
    exfalso
    have hzero : volume { x : Fin 3 → ℝ | x ∈ unitBoxSet ∧ x 2 ≠ 0 } = 0 := by
      have hsub : { x : Fin 3 → ℝ | x ∈ unitBoxSet ∧ x 2 ≠ 0 } ⊆
          unitBoxSet ∩ { x : Fin 3 → ℝ | Pi.single (M := fun _ : Fin 6 => ℝ) 0 (-x 2) ≠ 0 } := by
        intro x ⟨hx, hx2⟩
        refine ⟨hx, fun h0 => hx2 ?_⟩
        have := congrFun h0 0
        simp at this
        exact this
      have hmeas0 : volume (unitBoxSet ∩ { x : Fin 3 → ℝ | Pi.single (M := fun _ : Fin 6 => ℝ) 0 (-x 2) ≠ 0 }) = 0 := by
        rw [MeasureTheory.ae_restrict_iff' unitBoxDomain.measurableSet] at heps
        have hcompl : volume { x : Fin 3 → ℝ | ¬ (x ∈ unitBoxSet → Pi.single (M := fun _ : Fin 6 => ℝ) 0 (-x 2) = 0) } = 0 := by
          exact MeasureTheory.ae_iff.mp heps
        have heq : unitBoxSet ∩ { x : Fin 3 → ℝ | Pi.single (M := fun _ : Fin 6 => ℝ) 0 (-x 2) ≠ 0 } =
            { x : Fin 3 → ℝ | ¬ (x ∈ unitBoxSet → Pi.single (M := fun _ : Fin 6 => ℝ) 0 (-x 2) = 0) } := by
          ext x; simp [not_imp]
        rw [heq]; exact hcompl
      exact measure_mono_null hsub hmeas0
    let halfBox : Set (Fin 3 → ℝ) :=
      Set.univ.pi ![Set.Ioo (0 : ℝ) 1, Set.Ioo (0 : ℝ) 1, Set.Ioo (0 : ℝ) (1 / 2)]
    have hsub_half : halfBox ⊆ { x : Fin 3 → ℝ | x ∈ unitBoxSet ∧ x 2 ≠ 0 } := by
      intro x hx
      refine ⟨?_, ?_⟩
      · intro i _
        have hi := hx i (Set.mem_univ i)
        fin_cases i <;> dsimp at hi ⊢
        · exact hi
        · exact hi
        · exact ⟨by linarith [hi.1], hi.2⟩
      · have h2 : x 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := hx 2 (Set.mem_univ 2)
        exact ne_of_gt h2.1
    have hvol_half : volume halfBox = 1 / 2 := by
      rw [MeasureTheory.volume_pi_pi]
      simp [Fin.prod_univ_three, Real.volume_Ioo]
    have hnull := measure_mono_null hsub_half hzero
    rw [hvol_half] at hnull
    norm_num at hnull
  D_SC := { D | ∃ c : Fin 3 → ℝ, D = fun _ => c }
  D_OC := { fun _ => 0 }
  D_OC_sub_SC := by rintro D rfl; exact ⟨0, rfl⟩
  zero_mem_D_OC := rfl
  integrable_el := by
    intro _
    have hcont : Continuous (fun x : Fin 3 → ℝ => (1 / 2 : ℝ) * quadForm witnessMat.C (Pi.single (0 : Fin 6) (-x 2))) := by
      have hsimp : (fun x : Fin 3 → ℝ => (1 / 2 : ℝ) * quadForm witnessMat.C (Pi.single (0 : Fin 6) (-x 2))) =
          fun x => (1 / 2 : ℝ) * (x 2) ^ 2 := by
        ext x; simp [witnessMat, quadForm_one_single]
      rw [hsimp]; fun_prop
    let closedBox : Set (Fin 3 → ℝ) :=
      Set.univ.pi ![Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1, Set.Icc (-1 / 2 : ℝ) (1 / 2)]
    have hcomp : IsCompact closedBox :=
      isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
    have hsub : unitBoxSet ⊆ closedBox := by
      intro x hx i hi
      have hxi := hx i hi
      fin_cases i <;> dsimp at hxi ⊢ <;> exact Set.Ioo_subset_Icc_self hxi
    exact (hcont.continuousOn.integrableOn_compact hcomp).mono_set hsub
  integrable_sgD := fun _ => integrableOn_const (by rw [unitBoxDomain, unitBoxSet_volume]; exact ENNReal.one_ne_top)
  integrable_sgE := fun _ => integrableOn_const (by rw [unitBoxDomain, unitBoxSet_volume]; exact ENNReal.one_ne_top)
  integrable_Skappa := fun _ => integrableOn_const (by rw [unitBoxDomain, unitBoxSet_volume]; exact ENNReal.one_ne_top)
  integrable_elec := by
    rintro _ D ⟨c, rfl⟩
    exact integrableOn_const (by rw [unitBoxDomain, unitBoxSet_volume]; exact ENNReal.one_ne_top)

/-- `witnessFlexoBody` satisfies `FlexoBody.UniformlyStable` with `κ_max² = 1/3 ∈ (0, 1)`. -/
theorem witnessFlexoBody_kappaMaxSq : witnessFlexoBody.kappaMaxSq = 1 / 3 := by
  rw [FlexoBody.kappaMaxSq, essSupOn]
  have hconst : ∀ᵐ x ∂(volume.restrict unitBoxSet), (witnessFlexoBody.mat x).kappaDSq = 1 / 3 :=
    Filter.Eventually.of_forall fun _ => witnessMat_kappaDSq
  have hne : volume.restrict unitBoxSet ≠ 0 := by
    intro h0; have : volume unitBoxSet = 0 := by simpa [Measure.restrict_eq_zero] using h0
    rw [unitBoxSet_volume] at this; exact one_ne_zero this
  have : (ae (volume.restrict unitBoxSet)).NeBot := MeasureTheory.ae_neBot.mpr hne
  apply le_antisymm
  · refine csInf_le ⟨1 / 3, ?_⟩ ?_
    · intro M hM
      obtain ⟨x, hx1, hx2⟩ := (hconst.and hM).exists
      linarith
    · filter_upwards [hconst] with x hx; linarith
  · refine le_csInf ⟨1 / 3, by filter_upwards [hconst] with x hx; linarith⟩ ?_
    intro M hM
    obtain ⟨x, hx1, hx2⟩ := (hconst.and hM).exists
    linarith

theorem witnessFlexoBody_stable : witnessFlexoBody.UniformlyStable := by
  refine ⟨⟨1, Filter.Eventually.of_forall fun _ => ?_⟩,
          ⟨3 / 2, Filter.Eventually.of_forall fun _ => witnessMat_H_D_uniformPosDef⟩,
          Filter.Eventually.of_forall fun _ => by
            change witnessMat.kappaDSq ≤ witnessFlexoBody.kappaMaxSq
            rw [witnessFlexoBody_kappaMaxSq, witnessMat_kappaDSq],
          by rw [witnessFlexoBody_kappaMaxSq]; norm_num⟩
  exact ⟨Matrix.isHermitian_one, by norm_num, fun v => by simp [witnessFlexoBody, witnessMat, quadForm]⟩

/-- Concrete `FlexoDispMinAttainment` witness on `witnessFlexoBody` with `E_ext = 0`,
`D_SC_min = μ η = Pi.single 0 (-1)` and `D_OC_min = 0`. -/
noncomputable def witnessFlexoDispMin : FlexoDispMinAttainment witnessFlexoBody (fun _ => 0) where
  E_ext_nonneg := fun _ _ => le_rfl
  E_ext_zero := rfl
  u_SC := ()
  D_SC_min := fun _ => Pi.single 0 (-1)
  D_SC_mem := ⟨Pi.single 0 (-1), rfl⟩
  isMin_SC := by
    rintro ⟨⟩ D ⟨c, rfl⟩
    simp only [add_zero, FlexoBody.U_helm]
    refine integral_mono_of_nonneg ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun x => by
        change 0 ≤ witnessMat.helmholtzDensity (witnessFlexoBody.eps () x) (witnessFlexoBody.eta () x) (Pi.single 0 (-1))
        rw [helmholtzDensity_eq_square]
        have h1 := quadForm_nonneg_of_posDef witnessMat.hC (witnessFlexoBody.eps () x)
        have h2 : 0 ≤ quadForm witnessMat.H_E (witnessFlexoBody.eta () x) := by
          rw [witnessMat_quadForm_H_E]
          have h0 : (witnessFlexoBody.eta () x 0) ^ 2 ≤ dotProduct (witnessFlexoBody.eta () x) (witnessFlexoBody.eta () x) := by
            simpa [dotProduct, sq] using
              Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 18))
          have hnn : 0 ≤ dotProduct (witnessFlexoBody.eta () x) (witnessFlexoBody.eta () x) :=
            dotProduct_self_nonneg _
          linarith
        have h3 := quadForm_nonneg_of_posDef (epsTot_posDef witnessMat).inv
          (Pi.single 0 (-1) - witnessMat.mu.mulVec (witnessFlexoBody.eta () x))
        linarith
    · have hpt : ∀ x, (witnessFlexoBody.mat x).helmholtzDensity (witnessFlexoBody.eps () x) (witnessFlexoBody.eta () x) c =
          ((1 / 2 : ℝ) * quadForm (witnessFlexoBody.mat x).C (witnessFlexoBody.eps () x) +
           (1 / 2 : ℝ) * quadForm (witnessFlexoBody.mat x).H_E (witnessFlexoBody.eta () x)) +
          (1 / 2 : ℝ) * quadForm (witnessFlexoBody.mat x).epsTot⁻¹
            (c - (witnessFlexoBody.mat x).mu.mulVec (witnessFlexoBody.eta () x)) :=
        fun x => helmholtzDensity_eq_square (witnessFlexoBody.mat x) _ _ _
      have hint : Integrable (fun x =>
          ((1 / 2 : ℝ) * quadForm (witnessFlexoBody.mat x).C (witnessFlexoBody.eps () x) +
           (1 / 2 : ℝ) * quadForm (witnessFlexoBody.mat x).H_E (witnessFlexoBody.eta () x)) +
          (1 / 2 : ℝ) * quadForm (witnessFlexoBody.mat x).epsTot⁻¹
            (c - (witnessFlexoBody.mat x).mu.mulVec (witnessFlexoBody.eta () x)))
          (volume.restrict witnessFlexoBody.domain.Ω) :=
        ((witnessFlexoBody.integrable_el ()).add (witnessFlexoBody.integrable_sgE ())).add
          (witnessFlexoBody.integrable_elec () (fun _ => c) ⟨c, rfl⟩)
      exact hint.congr (Filter.Eventually.of_forall fun x => (hpt x).symm)
    · exact Filter.Eventually.of_forall fun x => by
        change witnessMat.helmholtzDensity (witnessFlexoBody.eps () x) (witnessFlexoBody.eta () x) (Pi.single 0 (-1)) ≤
          witnessMat.helmholtzDensity (witnessFlexoBody.eps () x) (witnessFlexoBody.eta () x) c
        rw [helmholtzDensity_eq_square, helmholtzDensity_eq_square]
        have hmu : witnessMat.mu.mulVec (witnessFlexoBody.eta () x) = Pi.single 0 (-1) := by
          rw [witnessMat_mu, witnessMat_f_mulVec]; simp [witnessFlexoBody]
        rw [hmu, sub_self, quadForm_zero, mul_zero, add_zero]
        linarith [quadForm_nonneg_of_posDef (epsTot_posDef witnessMat).inv (c - Pi.single 0 (-1))]
  u_OC := ()
  D_OC_min := fun _ => 0
  D_OC_mem := rfl
  isMin_OC := by rintro ⟨⟩ D hD; rw [Set.mem_singleton_iff.mp hD]

/-! ## 4. Concrete Non-Vacuous `ChristoffelData` Witness (`[100]` in Cubic Crystal) -/

/-- Kinematic strain-compatibility matrix `S(e₁) : ℝ³ → ℝ⁶` mapping `(u₁, u₂, u₃)`
to Voigt strain `(u₁, 0, 0, 0, u₃, u₂)`. -/
def witnessS_e1 : Matrix (Fin 6) (Fin 3) ℝ :=
  !![1, 0, 0;
     0, 0, 0;
     0, 0, 0;
     0, 0, 0;
     0, 0, 1;
     0, 1, 0]

/-- Non-vacuous `ChristoffelData` witness for `[100]` wave propagation with `C = I`,
nonzero transverse flexocoupling `f₁₂ = 1`. -/
def witnessChristoffel : ChristoffelData where
  C := 1
  hC := posDef_one_real
  fL := !![1, 0, 0;
           1, 0, 0;
           1, 0, 0;
           0, 0, 0;
           0, 0, 0;
           0, 0, 0]
  S := witnessS_e1
  hS_inj := by
    intro u v huv
    ext i
    have h0 := congrFun huv 0
    have h4 := congrFun huv 4
    have h5 := congrFun huv 5
    simp [witnessS_e1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h4 h5
    fin_cases i
    · exact h0
    · exact h5
    · exact h4

/-! ## 5. Concrete Non-Vacuous Witnesses for Theorems 1–2 Input Setups -/

/-- Non-vacuous `VoigtClampedData` witness (`C_ff = I`, `C_fc = I`, `q_c = e₁`, `q_f = e₁`). -/
def witnessVoigt : VoigtClampedData where
  C_cc := (2 : ℝ) • 1
  C_fc := 1
  C_ff := 1
  hC_ff := posDef_one_real
  q_c := ![1, 0, 0]
  q_f := ![1, 0, 0]

/-- Non-vacuous `BallSpectralSetup` witness (`g = 1, R = 1, λ_unif = 1/3, β₁₁ = 2`),
modeling `Field = ℝ × ℝ` (mean amplitude `p₀`, toroidal vortex amplitude `p₁`). -/
noncomputable def witnessBallSpectral : BallSpectralSetup 1 1 (1 / 3) 2 where
  Field := ℝ × ℝ
  zeroField := (0, 0)
  normSq := fun p => p.1 ^ 2 + p.2 ^ 2
  gradSq := fun p => 4 * p.2 ^ 2
  depEnergy := fun p => (1 / 6 : ℝ) * p.1 ^ 2
  meanPart := fun p => (p.1, 0)
  fluctPart := fun p => (0, p.2)
  normSq_nonneg := fun p => by positivity
  gradSq_nonneg := fun p => by positivity
  depEnergy_nonneg := fun p => by positivity
  normSq_split := fun p => by ring
  gradSq_split := fun p => by ring
  depEnergy_split := fun p => by ring
  neumann_poincare := fun p => by norm_num
  unifMode := (1, 0)
  unif_normSq_pos := by norm_num
  unif_gradSq := by norm_num
  unif_dep := by norm_num
  vortMode := (0, 1)
  vort_normSq_pos := by norm_num
  vort_dep := by norm_num
  vort_gradSq := by norm_num

/-- Non-vacuous `LipschitzDepolSetup` witness (`a = 1/3, b = 1, c = 1`),
modeling `Field = ℝ × ℝ` with orthogonal mean/fluctuation depolarization. -/
noncomputable def witnessLipschitzDepol : LipschitzDepolSetup (1 / 3) 1 1 where
  Field := ℝ × ℝ
  normSq := fun p => p.1 ^ 2 + p.2 ^ 2
  gradEnergy := fun p => p.2 ^ 2
  depBilin := fun p q => (1 / 3 : ℝ) * p.1 * q.1 + (1 / 2 : ℝ) * p.2 * q.2
  meanPart := fun p => (p.1, 0)
  fluctPart := fun p => (0, p.2)
  normSq_nonneg := fun p => by positivity
  normSq_split := fun p => by ring
  grad_lower := fun p => by norm_num
  dep_symm := fun p q => by ring
  dep_nonneg := fun p => by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  dep_split := fun p => by ring
  dep_cauchy_schwarz := fun p q => by
    have : ((1 / 3 : ℝ) * p.1 * p.1 + (1 / 2 : ℝ) * p.2 * p.2) *
        ((1 / 3 : ℝ) * q.1 * q.1 + (1 / 2 : ℝ) * q.2 * q.2) -
        ((1 / 3 : ℝ) * p.1 * q.1 + (1 / 2 : ℝ) * p.2 * q.2) ^ 2 =
        (1 / 6 : ℝ) * (p.1 * q.2 - p.2 * q.1) ^ 2 := by ring
    nlinarith [sq_nonneg (p.1 * q.2 - p.2 * q.1)]
  dep_mean_lower := fun p => by nlinarith [sq_nonneg p.1]
  dep_upper := fun p => by nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- Concrete linear-scaling `FlexoBody` with `Disp = ℝ` (uniform curvature `K ∈ ℝ`)
for the non-vacuous `FlexoLoadAttainment` witness (`κ_D² = 1/3`, `ℓ(K) = K`). -/
noncomputable def witnessFlexoLoadBody : FlexoBody where
  domain := unitBoxDomain
  mat := fun _ => witnessMat
  Disp := ℝ
  eps := fun K x => Pi.single (0 : Fin 6) (-K * x 2)
  eta := fun K _ => Pi.single (0 : Fin 18) (-K)
  eta_zero_of_eps_zero := by
    intro K heps
    by_cases hK : K = 0
    · subst hK
      exact Filter.Eventually.of_forall fun _ => by simp
    · exfalso
      have hzero : volume { x : Fin 3 → ℝ | x ∈ unitBoxSet ∧ x 2 ≠ 0 } = 0 := by
        have hsub : { x : Fin 3 → ℝ | x ∈ unitBoxSet ∧ x 2 ≠ 0 } ⊆
            unitBoxSet ∩ { x : Fin 3 → ℝ | Pi.single (M := fun _ : Fin 6 => ℝ) 0 (-K * x 2) ≠ 0 } := by
          intro x ⟨hx, hx2⟩
          refine ⟨hx, fun h0 => ?_⟩
          have := congrFun h0 0
          simp at this
          rcases this with h1 | h2
          · exact hK h1
          · exact hx2 h2
        have hmeas0 : volume (unitBoxSet ∩ { x : Fin 3 → ℝ | Pi.single (M := fun _ : Fin 6 => ℝ) 0 (-K * x 2) ≠ 0 }) = 0 := by
          rw [MeasureTheory.ae_restrict_iff' unitBoxDomain.measurableSet] at heps
          have hcompl := MeasureTheory.ae_iff.mp heps
          have heq : unitBoxSet ∩ { x : Fin 3 → ℝ | Pi.single (M := fun _ : Fin 6 => ℝ) 0 (-K * x 2) ≠ 0 } =
              { x : Fin 3 → ℝ | ¬ (x ∈ unitBoxSet → Pi.single (M := fun _ : Fin 6 => ℝ) 0 (-K * x 2) = 0) } := by
            ext x; simp [not_imp]; tauto
          rw [heq]; exact hcompl
        exact measure_mono_null hsub hmeas0
      let halfBox : Set (Fin 3 → ℝ) :=
        Set.univ.pi ![Set.Ioo (0 : ℝ) 1, Set.Ioo (0 : ℝ) 1, Set.Ioo (0 : ℝ) (1 / 2)]
      have hsub_half : halfBox ⊆ { x : Fin 3 → ℝ | x ∈ unitBoxSet ∧ x 2 ≠ 0 } := by
        intro x hx
        refine ⟨fun i _ => ?_, ne_of_gt (hx 2 (Set.mem_univ 2)).1⟩
        have hi := hx i (Set.mem_univ i)
        fin_cases i <;> dsimp at hi ⊢
        · exact hi
        · exact hi
        · exact ⟨by linarith [hi.1], hi.2⟩
      have hvol_half : volume halfBox = 1 / 2 := by
        rw [MeasureTheory.volume_pi_pi]
        simp [Fin.prod_univ_three, Real.volume_Ioo]
      have hnull := measure_mono_null hsub_half hzero
      rw [hvol_half] at hnull; norm_num at hnull
  D_SC := { D | ∃ c : Fin 3 → ℝ, D = fun _ => c }
  D_OC := { fun _ => 0 }
  D_OC_sub_SC := by rintro D rfl; exact ⟨0, rfl⟩
  zero_mem_D_OC := rfl
  integrable_el := by
    intro K
    have hcont : Continuous (fun x : Fin 3 → ℝ => (1 / 2 : ℝ) * quadForm witnessMat.C (Pi.single (0 : Fin 6) (-K * x 2))) := by
      have hsimp : (fun x : Fin 3 → ℝ => (1 / 2 : ℝ) * quadForm witnessMat.C (Pi.single (0 : Fin 6) (-K * x 2))) =
          fun x => (1 / 2 : ℝ) * (K * x 2) ^ 2 := by
        ext x; simp [witnessMat, quadForm_one_single]
      rw [hsimp]; fun_prop
    let closedBox : Set (Fin 3 → ℝ) :=
      Set.univ.pi ![Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1, Set.Icc (-1 / 2 : ℝ) (1 / 2)]
    have hcomp : IsCompact closedBox :=
      isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
    have hsub : unitBoxSet ⊆ closedBox := by
      intro x hx i hi; have hxi := hx i hi
      fin_cases i <;> dsimp at hxi ⊢ <;> exact Set.Ioo_subset_Icc_self hxi
    exact (hcont.continuousOn.integrableOn_compact hcomp).mono_set hsub
  integrable_sgD := fun _ => integrableOn_const (by rw [unitBoxDomain, unitBoxSet_volume]; exact ENNReal.one_ne_top)
  integrable_sgE := fun _ => integrableOn_const (by rw [unitBoxDomain, unitBoxSet_volume]; exact ENNReal.one_ne_top)
  integrable_Skappa := fun _ => integrableOn_const (by rw [unitBoxDomain, unitBoxSet_volume]; exact ENNReal.one_ne_top)
  integrable_elec := by rintro _ D ⟨c, rfl⟩; exact integrableOn_const (by rw [unitBoxDomain, unitBoxSet_volume]; exact ENNReal.one_ne_top)

lemma witnessFlexoLoadBody_E_el (K : ℝ) :
    witnessFlexoLoadBody.E_el K = K ^ 2 / 24 := by
  have h := (theorem5c_plate_variational witnessMat
    ((theorem5a_pointwise_equiv witnessMat).2.1.mpr ⟨witnessMat_H_D_posDef, by rw [witnessMat_kappaDSq]; norm_num⟩)
    (L1 := 1) (L2 := 1) (h := 1) (K := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Pi.single 0 1) (by intro h0; have := congrFun h0 0; simp at this)
    (Pi.single 0 1) (by intro h0; have := congrFun h0 0; simp at this)).2.2.1
  -- Direct integral evaluation via `K²` scaling of `(x 2)²`:
  have h1 : (∫ x in unitBoxSet, (x 2) ^ 2) = 1 / 12 := by
    -- Compute directly via `volume_preserving_piFinSuccAbove`:
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
    let A : Set ℝ := Set.Ioo (-1 / 2) (1 / 2)
    let B2 : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Ioo (0 : ℝ) 1, Set.Ioo (0 : ℝ) 1]
    have hpre : unitBoxSet = e ⁻¹' (A ×ˢ B2) := by
      ext x
      simp only [unitBoxSet, A, B2, e, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ,
        true_imp_iff, MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · intro hx; refine ⟨hx 2, fun i => ?_⟩
        fin_cases i
        · simpa [Fin.removeNth, Fin.succAbove] using hx 0
        · simpa [Fin.removeNth, Fin.succAbove] using hx 1
      · rintro ⟨h2, h01⟩ i
        fin_cases i
        · simpa [Fin.removeNth, Fin.succAbove] using h01 0
        · simpa [Fin.removeNth, Fin.succAbove] using h01 1
        · exact h2
    have hset : (∫ x in unitBoxSet, (x 2) ^ 2) = ∫ p in (A ×ˢ B2), p.1 ^ 2 ∂(volume.prod volume) := by
      rw [hpre]
      have h := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p : ℝ × (Fin 2 → ℝ) => p.1 ^ 2) (A ×ˢ B2)
      simpa [e, MeasurableEquiv.piFinSuccAbove_apply, MeasureTheory.Measure.volume_eq_prod] using h
    have hprod : (∫ p in (A ×ˢ B2), p.1 ^ 2 ∂(volume.prod volume)) =
        (∫ z in A, z ^ 2) * (∫ _y in B2, (1 : ℝ)) := by
      simpa using MeasureTheory.setIntegral_prod_mul (μ := volume) (ν := volume)
        (f := fun z : ℝ => z ^ 2) (g := fun _ : Fin 2 → ℝ => (1 : ℝ)) (s := A) (t := B2)
    rw [hset, hprod]
    simp only [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    have hB2 : (volume B2).toReal = 1 := by
      dsimp [B2]; rw [MeasureTheory.volume_pi_pi]
      simp [Fin.prod_univ_two, Real.volume_Ioo]
    have hA : (∫ z in A, z ^ 2) = 1 / 12 := by
      dsimp [A]
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), integral_pow]; norm_num
    rw [hA, show volume.real B2 = (volume B2).toReal from rfl, hB2]; ring
  have hfun : (fun x : Fin 3 → ℝ => (1 / 2 : ℝ) * quadForm witnessMat.C (Pi.single (0 : Fin 6) (-K * x 2))) =
      fun x => (K ^ 2 / 2) * (x 2) ^ 2 := by
    ext x; simp [witnessMat, quadForm_one_single]; ring
  change (∫ x in unitBoxSet, (1 / 2 : ℝ) * quadForm witnessMat.C (Pi.single (0 : Fin 6) (-K * x 2))) = K ^ 2 / 24
  rw [hfun, integral_const_mul, h1]; ring

lemma witnessFlexoLoadBody_E_sgD (K : ℝ) :
    witnessFlexoLoadBody.E_SG_D K = 3 / 4 * K ^ 2 := by
  have hfun : (fun _ : Fin 3 → ℝ => (1 / 2 : ℝ) * quadForm witnessMat.H_D (Pi.single (0 : Fin 18) (-K))) =
      fun _ => 3 / 4 * K ^ 2 := by
    ext _; rw [witnessMat_quadForm_H_D]
    have h1 : dotProduct (Pi.single (M := fun _ : Fin 18 => ℝ) 0 (-K)) (Pi.single 0 (-K)) = K ^ 2 := by
      simp [dotProduct, Pi.single_apply, sq]
    simp [h1]; ring
  change (∫ x in unitBoxSet, (1 / 2 : ℝ) * quadForm witnessMat.H_D (Pi.single (0 : Fin 18) (-K))) = 3 / 4 * K ^ 2
  rw [hfun, MeasureTheory.setIntegral_const, smul_eq_mul,
    show volume.real unitBoxSet = (volume unitBoxSet).toReal from rfl, unitBoxSet_volume]
  norm_num

lemma witnessFlexoLoadBody_U_ge (K : ℝ) (c : Fin 3 → ℝ) :
    13 / 24 * K ^ 2 ≤ witnessFlexoLoadBody.U_helm K (fun _ => c) := by
  have hpt : ∀ x, witnessMat.helmholtzDensity (witnessFlexoLoadBody.eps K x)
      (witnessFlexoLoadBody.eta K x) c =
      ((1 / 2 : ℝ) * quadForm witnessMat.C (witnessFlexoLoadBody.eps K x) +
       (1 / 2 : ℝ) * quadForm witnessMat.H_E (witnessFlexoLoadBody.eta K x)) +
      (1 / 2 : ℝ) * quadForm witnessMat.epsTot⁻¹
        (c - witnessMat.mu.mulVec (witnessFlexoLoadBody.eta K x)) :=
    fun x => helmholtzDensity_eq_square witnessMat _ _ _
  have hint_el : Integrable (fun x => (1 / 2 : ℝ) * quadForm witnessMat.C (witnessFlexoLoadBody.eps K x))
      (volume.restrict unitBoxSet) := witnessFlexoLoadBody.integrable_el K
  have hint_sgE : Integrable (fun x => (1 / 2 : ℝ) * quadForm witnessMat.H_E (witnessFlexoLoadBody.eta K x))
      (volume.restrict unitBoxSet) := witnessFlexoLoadBody.integrable_sgE K
  have hint_elec : Integrable (fun x => (1 / 2 : ℝ) * quadForm witnessMat.epsTot⁻¹
      (c - witnessMat.mu.mulVec (witnessFlexoLoadBody.eta K x))) (volume.restrict unitBoxSet) :=
    witnessFlexoLoadBody.integrable_elec K (fun _ => c) ⟨c, rfl⟩
  change 13 / 24 * K ^ 2 ≤ ∫ x in unitBoxSet, witnessMat.helmholtzDensity _ _ c
  simp_rw [hpt]
  have hadd1 := integral_add (hint_el.add hint_sgE) hint_elec
  have hadd2 := integral_add hint_el hint_sgE
  simp only [Pi.add_apply] at hadd1
  rw [hadd1, hadd2]
  have hE : (∫ x in unitBoxSet, (1 / 2 : ℝ) * quadForm witnessMat.C (witnessFlexoLoadBody.eps K x)) =
      K ^ 2 / 24 := witnessFlexoLoadBody_E_el K
  have hHE : (∫ x in unitBoxSet, (1 / 2 : ℝ) * quadForm witnessMat.H_E (witnessFlexoLoadBody.eta K x)) =
      1 / 2 * K ^ 2 := by
    have hfun : (fun _ : Fin 3 → ℝ => (1 / 2 : ℝ) * quadForm witnessMat.H_E (Pi.single (0 : Fin 18) (-K))) =
        fun _ => 1 / 2 * K ^ 2 := by
      ext _; rw [witnessMat_quadForm_H_E]
      have h1 : dotProduct (Pi.single (M := fun _ : Fin 18 => ℝ) 0 (-K)) (Pi.single 0 (-K)) = K ^ 2 := by
        simp [dotProduct, Pi.single_apply, sq]
      simp [h1]; ring
    change (∫ x in unitBoxSet, (1 / 2 : ℝ) * quadForm witnessMat.H_E (Pi.single (0 : Fin 18) (-K))) = 1 / 2 * K ^ 2
    rw [hfun, MeasureTheory.setIntegral_const, smul_eq_mul,
      show volume.real unitBoxSet = (volume unitBoxSet).toReal from rfl, unitBoxSet_volume]
    norm_num
  have hel_nn : 0 ≤ ∫ x in unitBoxSet, (1 / 2 : ℝ) * quadForm witnessMat.epsTot⁻¹
      (c - witnessMat.mu.mulVec (witnessFlexoLoadBody.eta K x)) :=
    integral_nonneg fun _ => mul_nonneg (by norm_num) (quadForm_nonneg_of_posDef (epsTot_posDef witnessMat).inv _)
  rw [hE, hHE]; linarith

lemma witnessFlexoLoadBody_U_at_SC :
    witnessFlexoLoadBody.U_helm (12 / 13 : ℝ) (fun _ => Pi.single 0 (-(12 / 13))) = 6 / 13 := by
  have hpt : ∀ x, witnessMat.helmholtzDensity (witnessFlexoLoadBody.eps (12 / 13 : ℝ) x)
      (witnessFlexoLoadBody.eta (12 / 13 : ℝ) x) (Pi.single 0 (-(12 / 13))) =
      (1 / 2 : ℝ) * quadForm witnessMat.C (witnessFlexoLoadBody.eps (12 / 13 : ℝ) x) +
      (1 / 2 : ℝ) * quadForm witnessMat.H_E (witnessFlexoLoadBody.eta (12 / 13 : ℝ) x) := by
    intro x; rw [helmholtzDensity_eq_square]
    have hmu : witnessMat.mu.mulVec (witnessFlexoLoadBody.eta (12 / 13 : ℝ) x) = Pi.single 0 (-(12 / 13)) := by
      rw [witnessMat_mu, witnessMat_f_mulVec]; simp [witnessFlexoLoadBody]
    rw [hmu, sub_self, quadForm_zero, mul_zero, add_zero]
  have hint_el : Integrable (fun x => (1 / 2 : ℝ) * quadForm witnessMat.C (witnessFlexoLoadBody.eps (12 / 13 : ℝ) x))
      (volume.restrict unitBoxSet) := witnessFlexoLoadBody.integrable_el (12 / 13 : ℝ)
  have hint_sgE : Integrable (fun x => (1 / 2 : ℝ) * quadForm witnessMat.H_E (witnessFlexoLoadBody.eta (12 / 13 : ℝ) x))
      (volume.restrict unitBoxSet) := witnessFlexoLoadBody.integrable_sgE (12 / 13 : ℝ)
  change (∫ x in unitBoxSet, witnessMat.helmholtzDensity _ _ _) = 6 / 13
  simp_rw [hpt]
  have hadd := integral_add hint_el hint_sgE
  rw [hadd]
  have hE : (∫ x in unitBoxSet, (1 / 2 : ℝ) * quadForm witnessMat.C (witnessFlexoLoadBody.eps (12 / 13 : ℝ) x)) =
      (12 / 13 : ℝ) ^ 2 / 24 := witnessFlexoLoadBody_E_el (12 / 13 : ℝ)
  have hHE : (∫ x in unitBoxSet, (1 / 2 : ℝ) * quadForm witnessMat.H_E (witnessFlexoLoadBody.eta (12 / 13 : ℝ) x)) =
      1 / 2 * (12 / 13) ^ 2 := by
    have hfun : (fun _ : Fin 3 → ℝ => (1 / 2 : ℝ) * quadForm witnessMat.H_E (Pi.single (0 : Fin 18) (-(12 / 13)))) =
        fun _ => 1 / 2 * (12 / 13) ^ 2 := by
      ext _; rw [witnessMat_quadForm_H_E]
      have h1 : dotProduct (Pi.single (M := fun _ : Fin 18 => ℝ) 0 (-(12 / 13)))
          (Pi.single 0 (-(12 / 13))) = (12 / 13) ^ 2 := by
        simp [dotProduct, Pi.single_apply, sq]
      simp [h1]; ring
    change (∫ x in unitBoxSet, (1 / 2 : ℝ) * quadForm witnessMat.H_E (Pi.single (0 : Fin 18) (-(12 / 13)))) = _
    rw [hfun, MeasureTheory.setIntegral_const, smul_eq_mul,
      show volume.real unitBoxSet = (volume unitBoxSet).toReal from rfl, unitBoxSet_volume]
    norm_num
  rw [hE, hHE]; norm_num

lemma witnessFlexoLoadBody_U_zero (K : ℝ) :
    witnessFlexoLoadBody.U_helm K (fun _ => 0) = 19 / 24 * K ^ 2 := by
  have h0 := body_U_helm_zero_D witnessFlexoLoadBody K
  have h1 := witnessFlexoLoadBody_E_el K
  have h2 := witnessFlexoLoadBody_E_sgD K
  linarith

/-- Non-vacuous `FlexoLoadAttainment` witness on `witnessFlexoLoadBody` (`load K = K`, `E_ext = 0`),
with exact maximizers `K_SC = 12/13`, `D_SC = Pi.single 0 (-12/13)` (`W_SC = 6/13 > 0`) and
`K_OC = 12/19`, `D_OC = 0` (`W_OC = 6/19 > 0`), giving `k_load² = 6/19 < 1/3 = κ_D²`. -/
noncomputable def witnessFlexoLoad : FlexoLoadAttainment witnessFlexoLoadBody (fun _ => 0) where
  E_ext_nonneg := fun _ _ => le_rfl
  E_ext_zero := rfl
  smulDisp := fun α (K : ℝ) => (α * K : ℝ)
  eps_smul := fun α (K : ℝ) x => by
    ext i; simp only [witnessFlexoLoadBody, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> ring
  eta_smul := fun α (K : ℝ) _ => by
    ext i; simp only [witnessFlexoLoadBody, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> ring
  load := fun (K : ℝ) => K
  load_smul := fun _ _ => rfl
  u_SC := (12 / 13 : ℝ)
  D_SC_max := fun _ => Pi.single 0 (-(12 / 13))
  D_SC_mem := ⟨Pi.single 0 (-(12 / 13)), rfl⟩
  isMax_SC := by
    rintro (K : ℝ) D ⟨c, rfl⟩
    have h1 := witnessFlexoLoadBody_U_ge K c
    have h2 := witnessFlexoLoadBody_U_at_SC
    change K - (witnessFlexoLoadBody.U_helm K (fun _ => c) + 0) ≤
      (12 / 13 : ℝ) - (witnessFlexoLoadBody.U_helm (12 / 13 : ℝ) (fun _ => Pi.single 0 (-(12 / 13))) + 0)
    rw [h2]; nlinarith [sq_nonneg (K - 12 / 13)]
  u_OC := (12 / 19 : ℝ)
  D_OC_max := fun _ => 0
  D_OC_mem := rfl
  isMax_OC := by
    intro (K : ℝ) D hD
    rw [Set.mem_singleton_iff.mp hD]
    have h1 := witnessFlexoLoadBody_U_zero K
    have h2 := witnessFlexoLoadBody_U_zero (12 / 19)
    change K - (witnessFlexoLoadBody.U_helm K (fun _ => 0) + 0) ≤
      (12 / 19 : ℝ) - (witnessFlexoLoadBody.U_helm (12 / 19 : ℝ) (fun _ => 0) + 0)
    rw [h1, h2]
    nlinarith [sq_nonneg (K - 12 / 19)]

end FerroelectricLimits.Witness
