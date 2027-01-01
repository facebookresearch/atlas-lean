/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BSDE
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import MathlibExt.Probability.BrownianQuadraticVariation
import MathlibExt.Probability.ItoIntegralContinuous
import MathlibExt.Probability.SDE.TimeIntegrals
import Mathlib.Topology.MetricSpace.Contracting
import MathlibExt.Probability.ItoFormula
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Existence and uniqueness for Lipschitz backward stochastic differential equations

`MathlibExt.Probability.BSDEWanted.bsde_existsUnique` proves the one-dimensional
Pardoux–Peng theorem for a Brownian motion with continuous paths and its augmented filtration.

To represent a centered terminal value, project it onto the closed range of the Itô integral.
Itô's formula for sines and cosines and uniqueness of characteristic functions show that the
residual integrates to zero on Brownian cylinder sets. This gives the linear BSDE solver.

For the nonlinear equation, iterate the map taking a drift to the generator evaluated at the
linear solution. Estimates on short time intervals give a contracting iterate on progressive
L² processes. The same local energy estimates give uniqueness by backward induction.

## References

* E. Pardoux and S. Peng, *Adapted solution of a backward stochastic differential equation*,
  Systems Control Lett. 14 (1990), 55–61.
* S. Peng, *Backward stochastic differential equation, nonlinear expectation and their
  applications*, Proceedings of the International Congress of Mathematicians 2010, Vol. I,
  pp. 393–432, Hindustan Book Agency, 2010, Theorem 1.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.BSDE
open scoped NNReal ENNReal

namespace MathlibExt.Probability.BSDEWanted

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {B Y Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

private theorem adapted_augmented (hF : IsAugmentedBrownianFiltration P F B) :
    Adapted F B := by
  intro t
  apply Measurable.of_comap_le
  rw [hF t]
  exact le_sup_of_le_left (le_iSup₂_of_le t le_rfl le_rfl)

private theorem independent_augmented (hB : IsBrownianReal B P)
    (hF : IsAugmentedBrownianFiltration P F B) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P := by
  have hm (u) := (adapted_augmented hF u).mono (F.le u) le_rfl
  let N := Filtration.natural B (fun u ↦ (hm u).stronglyMeasurable) s
  let G : MeasurableSpace Ω := {
    MeasurableSet' := fun A ↦ ∃ C, MeasurableSet[N] C ∧ A =ᵐ[P] C
    measurableSet_empty := ⟨∅, MeasurableSet.empty, .refl _ _⟩
    measurableSet_compl := by
      rintro A ⟨C, hC, e⟩
      exact ⟨Cᶜ, hC.compl, ae_eq_set_compl.mpr (by simpa using e)⟩
    measurableSet_iUnion := by
      intro A hA
      choose C hC e using hA
      refine ⟨⋃ n, C n, MeasurableSet.iUnion hC, ?_⟩
      filter_upwards [ae_all_iff.mpr e] with ω h
      simp only [Set.mem_iUnion, h] }
  have hle : F s ≤ G := by
    rw [hF s]
    refine sup_le (fun A hA ↦ ⟨A, hA, .refl _ _⟩) ?_
    exact MeasurableSpace.generateFrom_le fun A hA ↦ ⟨∅, @MeasurableSet.empty Ω N,
      ae_eq_empty.mpr hA.2⟩
  rw [Indep_iff]
  intro A C hA hC
  obtain ⟨D, hD, e⟩ := hle C hC
  have e' : A ∩ C =ᵐ[P] A ∩ D := by
    filter_upwards [e] with ω h
    exact and_congr_right fun _ ↦ h
  rw [measure_congr e', measure_congr e]
  exact (Indep_iff _ _ _).mp (hB.indep_natural hm s t hst) A D hA hD

/-- The second moment, allowing infinite values. -/
private noncomputable def energy (P : Measure Ω) (X : Ω → ℝ) :=
  ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂P

private lemma energy_eq {X : Ω → ℝ} (hX : MemLp X 2 P) :
    energy P X = ENNReal.ofReal (∫ ω, X ω ^ 2 ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hX.integrable_sq
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  simp only [energy, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

variable [IsProbabilityMeasure P]

private lemma energy_add_increment {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    {a b : ℝ≥0} (hab : a ≤ b) (ha : MemLp (M a) 2 P) (hb : MemLp (M b) 2 P)
    {X : Ω → ℝ} (hm : Measurable[F a] X) (hX : MemLp X 2 P) :
    energy P (X + (M b - M a)) = energy P X + energy P (M b - M a) := by
  let D := M b - M a
  have hD : MemLp D 2 P := hb.sub ha
  have hmul : Integrable (X * D) P := hX.integrable_mul hD
  have hz : ∫ ω, (X * D) ω ∂P = 0 := by
    rw [← integral_condExp (F.le a), ← integral_zero Ω ℝ (μ := P)]
    apply integral_congr_ae
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable hmul
      (hD.integrable one_le_two), condExp_sub (hM.integrable b) (hM.integrable a) (F a),
      hM.2 a b hab] with ω e f h
    rw [condExp_of_stronglyMeasurable (F.le a) (hM.1 a) (hM.integrable a)] at f
    change P[D | F a] ω = _ at f
    rw [e, Pi.mul_apply, f, Pi.sub_apply, h, sub_self, mul_zero]
  rw [energy_eq (hX.add hD), energy_eq hX, energy_eq hD,
    ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)]
  congr 1
  have e : (fun ω ↦ (X + D) ω ^ 2) = fun ω ↦
      (X ω ^ 2 + D ω ^ 2) + 2 * (X * D) ω := by ext; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [e, integral_add (f := fun ω ↦ X ω ^ 2 + D ω ^ 2)
      (hX.integrable_sq.add hD.integrable_sq) (hmul.const_mul 2),
    integral_add hX.integrable_sq hD.integrable_sq, integral_const_mul, hz, mul_zero, add_zero]

/-- The expected squared time norm on the interval `(a, b]`. -/
private noncomputable def cost (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0) :=
  ∫⁻ ω, (∫⁻ u in Set.Ioc (a : ℝ) b, ‖X u.toNNReal ω‖ₑ ^ 2) ∂P

private lemma cost_time (hY : IsProgressive F Y) (a b : ℝ≥0) :
    cost P Y a b = ∫⁻ u in Set.Ioc (a : ℝ) b, energy P (Y u.toNNReal) := by
  symm
  exact lintegral_lintegral_swap
    ((IsProgressive.measurable_toNNReal hY).eNorm.pow_const 2).aemeasurable

private lemma cost_add (hY : IsProgressive F Y) {a b c : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) :
    cost P Y a b + cost P Y b c = cost P Y a c := by
  rw [cost_time hY, cost_time hY, cost_time hY, ← Set.Ioc_union_Ioc_eq_Ioc
    (show (a : ℝ) ≤ b from hab) (show (b : ℝ) ≤ c from hbc),
    lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc.mpr
      ((min_le_left _ _).trans (le_max_right _ _)))]

omit [IsProbabilityMeasure P] in
private lemma cost_mono {a b c d : ℝ≥0} (hca : c ≤ a) (hbd : b ≤ d) :
    cost P Y a b ≤ cost P Y c d :=
  lintegral_mono fun _ ↦ lintegral_mono_set (Set.Ioc_subset_Ioc hca hbd)

omit [IsProbabilityMeasure P] in
private lemma stopped_martingale (hB : IsBrownianReal B P)
    (hF : IsAugmentedBrownianFiltration P F B) (hZ : IsProgressive F Z)
    (hZ2 : cost P Z 0 T ≠ ∞) :
    ∃ M, Martingale M F P ∧ (∀ t ≤ T, M t =ᵐ[P] itoIntegral P F B Z t) ∧
      ∃ J : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t ↦ J t ω) ∧ ∀ t, J t =ᵐ[P] M t := by
  have ha := adapted_augmented hF
  have hi := independent_augmented hB hF
  have hp : IsProgressive F (restrictIoc Z T) := by
    intro t
    let instLocalAuto1 := F t
    exact (hZ t).indicator ((measurable_subtype_coe.comp measurable_fst) measurableSet_Ioc)
  have hq : ∀ t, cost P (restrictIoc Z T) 0 t ≠ ∞ := by
    intro t
    apply ne_of_lt
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hZ2.lt_top
    simp only [NNReal.coe_zero]
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_mono
    intro u
    by_cases hut : u ∈ Set.Ioc (0 : ℝ) t
    case neg => simp only [Set.indicator_of_notMem hut, zero_le]
    rw [Set.indicator_of_mem hut]
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) T
    · have hv : u.toNNReal ∈ Set.Ioc 0 T :=
        ⟨Real.toNNReal_pos.mpr hu.1, Real.toNNReal_le_iff_le_coe.mpr hu.2⟩
      rw [Set.indicator_of_mem hu, restrictIoc, Set.indicator_of_mem hv]
    · have hv : u.toNNReal ∉ Set.Ioc 0 T := fun h ↦
        hu ⟨Real.toNNReal_pos.mp h.1, Real.toNNReal_le_iff_le_coe.mp h.2⟩
      rw [restrictIoc, Set.indicator_of_notMem hv]
      simp
  refine ⟨itoIntegral P F B (restrictIoc Z T),
    martingale_itoIntegral_of_isProgressive hB.toIsPreBrownianReal ha hi hp hq, ?_,
    itoIntegral_continuous_modification hB ha hi hp hq⟩
  · intro t ht
    refine (itoIntegral_ae_eq ..).trans ?_
    rw [itoIntegralL2_congr hB.toIsPreBrownianReal ha hi (K := Z) (fun u hu ω ↦
      Set.indicator_of_mem (Set.Ioc_subset_Ioc_right ht hu) _)]
    exact (itoIntegral_ae_eq ..).symm

omit [IsProbabilityMeasure P] in
private lemma cost_sub (hB : IsBrownianReal B P) (hF : IsAugmentedBrownianFiltration P F B)
    {X X' : ℝ≥0 → Ω → ℝ} (h : IsProgressive F X) (h' : IsProgressive F X')
    (h2 : cost P X 0 T ≠ ∞) (h2' : cost P X' 0 T ≠ ∞) {t : ℝ≥0} (ht : t ≤ T) :
    energy P (itoIntegral P F B X t - itoIntegral P F B X' t) = cost P (X - X') 0 t :=
  (itoIntegral_isometry_sub hB (adapted_augmented hF) (independent_augmented hB hF)
    h h' t ((cost_mono le_rfl ht).trans_lt h2.lt_top).ne
    ((cost_mono le_rfl ht).trans_lt h2'.lt_top).ne).2

omit [IsProbabilityMeasure P] in
private lemma finite_cost_sub (hB : IsBrownianReal B P)
    (hF : IsAugmentedBrownianFiltration P F B)
    {X X' : ℝ≥0 → Ω → ℝ} (h : IsProgressive F X) (h' : IsProgressive F X')
    (h2 : cost P X 0 T ≠ ∞) (h2' : cost P X' 0 T ≠ ∞) : cost P (X - X') 0 T ≠ ∞ := by
  rw [← cost_sub hB hF h h' h2 h2' le_rfl,
    energy_eq ((memLp_itoIntegral ..).sub (memLp_itoIntegral ..))]
  exact ENNReal.ofReal_ne_top

omit [IsProbabilityMeasure P] in
private lemma drift_bound {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    ‖∫ u in a..b, f u‖ₑ ^ 2 ≤
      ENNReal.ofReal (b - a) * ∫⁻ u in Set.Ioc a b, ‖f u‖ₑ ^ 2 := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Ioc a b)) hpq
    (g := fun _ ↦ 1) hf.1.aestronglyMeasurable.eNorm aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Ioc, one_mul] at h
  rw [intervalIntegral.integral_of_le hab]
  refine (pow_le_pow_left₀ zero_le ((eNorm_integral_le_lintegral_eNorm _).trans h) 2).trans ?_
  rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast]
  norm_num [mul_comm]

omit [IsProbabilityMeasure P] in
private lemma cost_pair (hY : IsProgressive F Y) (a b : ℝ≥0) :
    (∫⁻ ω, (∫⁻ u in Set.Ioc (a : ℝ) b, ‖Y u.toNNReal ω‖ₑ ^ 2 +
      ‖Z u.toNNReal ω‖ₑ ^ 2) ∂P) = cost P Y a b + cost P Z a b := by
  have hm := (ProbabilityTheory.IsProgressive.measurable_toNNReal hY).eNorm.pow_const 2
  unfold cost
  rw [← lintegral_add_left (hm.lintegral_prod_left' (μ := volume.restrict (Set.Ioc (a : ℝ) b)))]
  exact lintegral_congr fun ω ↦ lintegral_add_left (hm.comp measurable_prodMk_right) _

private lemma lipschitz_sq {x y z μ : ℝ} (h : |x| ≤ μ * (|y| + |z|)) :
    ‖x‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * μ ^ 2) * (‖y‖ₑ ^ 2 + ‖z‖ₑ ^ 2) := by
  simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * μ ^ 2)]
  apply ENNReal.ofReal_le_ofReal
  refine (pow_le_pow_left₀ (abs_nonneg x) h 2).trans ?_
  rw [mul_pow]
  nlinarith [mul_nonneg (sq_nonneg μ) (sq_nonneg (|y| - |z|))]

-- Orthogonality separates the value at the left endpoint from the martingale increment.
private lemma energy_transfer {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (hY : IsProgressive F Y) (hZ : IsProgressive F Z)
    {a b : ℝ≥0} (hab : a ≤ b) (ha : MemLp (M a) 2 P) (hb : MemLp (M b) 2 P)
    (ea : energy P (M a) = cost P Z 0 a) (eb : energy P (M b) = cost P Z 0 b)
    {C : ℝ≥0∞} (hf : C ≠ ∞) (bound : energy P (Y a + (M b - M a)) ≤ C) :
    energy P (Y a) + cost P Z a b ≤ C := by
  let D := M b - M a
  have hd : energy P D = cost P Z a b := by
    apply (ENNReal.add_right_inj (a := energy P (M a))
      (by rw [energy_eq ha]; exact ENNReal.ofReal_ne_top)).mp
    rw [← energy_add_increment hM hab ha hb (hM.1 a).measurable ha,
      add_sub_cancel, eb, ea, cost_add hZ zero_le hab]
  have hsm := ((hY.adapted a).mono (F.le a) le_rfl).aestronglyMeasurable.add
    (hb.sub ha).aestronglyMeasurable
  have hmem : MemLp (Y a + D) 2 P := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (by norm_num) (by norm_num) hsm).mpr
    simpa only [energy, ENNReal.toReal_ofNat, ENNReal.rpow_two] using
      bound.trans_lt hf.lt_top
  have hy : MemLp (Y a) 2 P := by simpa [D] using hmem.sub (hb.sub ha)
  change energy P (Y a + D) ≤ C at bound
  rwa [energy_add_increment hM hab ha hb (hY.adapted a) hy, hd] at bound

private lemma window_bound {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (hY : IsProgressive F Y) (hZ : IsProgressive F Z)
    {a b : ℝ≥0} (hab : a ≤ b) (ha : MemLp (M a) 2 P) (hb : MemLp (M b) 2 P)
    (ea : energy P (M a) = cost P Z 0 a) (eb : energy P (M b) = cost P Z 0 b)
    {μ : ℝ} {f : Ω → ℝ → ℝ}
    (hf : ∀ᵐ ω ∂P, IntervalIntegrable (f ω) volume a b ∧
      (Y a + (M b - M a)) ω = ∫ u in (a : ℝ)..b, f ω u)
    (hl : ∀ ω u, |f ω u| ≤ μ * (|Y u.toNNReal ω| + |Z u.toNNReal ω|))
    (hfin : cost P Y a b + cost P Z a b ≠ ∞) :
    energy P (Y a) + cost P Z a b ≤ ENNReal.ofReal (b - (a : ℝ)) *
      (ENNReal.ofReal (2 * μ ^ 2) * (cost P Y a b + cost P Z a b)) := by
  apply energy_transfer hM hY hZ hab ha hb ea eb
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
  · rw [← cost_pair hY, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hf] with ω h
    rw [h.2]
    refine (drift_bound hab h.1).trans (mul_le_mul_right ?_ _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun u ↦ lipschitz_sq (hl ω u)

private lemma backward_induction {Q : ℝ≥0 → Prop} {δ : ℝ} (hd : 0 < δ)
    (ht : Q T) (step : ∀ a b, a ≤ b → b ≤ T → (b : ℝ) - a ≤ δ → Q b → Q a) :
    Q 0 := by
  suffices h : ∀ n : ℕ, ∀ a : ℝ≥0, a ≤ T → (T : ℝ) ≤ a + n * δ → Q a by
    obtain ⟨n, hn⟩ := exists_nat_gt ((T : ℝ) / δ)
    exact h n 0 zero_le (by simpa using ((div_lt_iff₀ hd).mp hn).le)
  intro n
  induction n with
  | zero =>
    intro a ha h
    have e : T ≤ a := by simpa using h
    rwa [ha.antisymm e]
  | succ n ih =>
    intro a ha h
    let b := min T (a + δ.toNNReal)
    have hb : b ≤ T := min_le_left _ _
    have he : (b : ℝ) = min (T : ℝ) (a + δ) := by
      simp [b, Real.coe_toNNReal _ hd.le]
    refine step a b (le_min ha le_self_add) hb (sub_le_iff_le_add'.mpr
      (he.trans_le (min_le_right _ _))) (ih b hb ?_)
    rw [he]
    rw [Nat.cast_succ] at h
    rcases le_total (T : ℝ) (a + δ) with hl | hl
    · rw [min_eq_left hl]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right hl]
      linarith

private lemma backward_zero (hY : IsProgressive F Y) (hZ : IsProgressive F Z)
    (hfin : cost P Y 0 T + cost P Z 0 T ≠ ∞) (hT : Y T =ᵐ[P] 0) (μ : ℝ)
    (hstep : ∀ a b : ℝ≥0, a ≤ b → b ≤ T → Y b =ᵐ[P] 0 →
      energy P (Y a) + cost P Z a b ≤ ENNReal.ofReal (b - (a : ℝ)) *
        (ENNReal.ofReal (2 * μ ^ 2) * (cost P Y a b + cost P Z a b))) :
    cost P Y 0 T + cost P Z 0 T = 0 := by
  let K := ((T : ℝ) + 1) * (2 * μ ^ 2)
  have hk : 0 ≤ K := by unfold K; positivity
  let d := 1 / (K + 1)
  have hd : 0 < d := by unfold d; positivity
  have hsmall : (↑T + 1 : ℝ≥0∞) * (ENNReal.ofReal d * ENNReal.ofReal (2 * μ ^ 2)) < 1 := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add T.coe_nonneg zero_le_one, ← ENNReal.ofReal_mul hd.le,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (T : ℝ) + 1),
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one, mul_left_comm]
    change 1 / (K + 1) * K < 1
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity), one_mul]
    exact lt_add_one _
  let Q := fun a ↦ Y a =ᵐ[P] 0 ∧ cost P Y a T + cost P Z a T = 0
  suffices Q 0 from this.2
  refine backward_induction (Q := Q) (T := T) hd ⟨hT, by simp [cost]⟩ ?_
  rintro a b hab hb hlen ⟨hy, ht⟩
  have hd' : (b : ℝ) ≤ a + d := sub_le_iff_le_add'.mp hlen
  let C := cost P Y a b + cost P Z a b
  let R := ENNReal.ofReal d * (ENNReal.ofReal (2 * μ ^ 2) * C)
  have hw (t : ℝ≥0) (hat : a ≤ t) (htb : t ≤ b) :
      energy P (Y t) + cost P Z t b ≤ R := by
    refine (hstep t b htb hb hy).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
      (mul_le_mul_right (add_le_add (cost_mono hat le_rfl) (cost_mono hat le_rfl)) _))
    exact sub_le_iff_le_add'.mpr (hd'.trans (add_le_add_left (show (a : ℝ) ≤ t from hat) d))
  have hyc : cost P Y a b ≤ T * R := by
    rw [cost_time hY]
    calc
      _ ≤ ∫⁻ _ in Set.Ioc (a : ℝ) b, R := by
        refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_
        have ha' : a ≤ u.toNNReal := by
          change (a : ℝ) ≤ (u.toNNReal : ℝ)
          exact hu.1.le.trans (Real.le_coe_toNNReal u)
        exact le_self_add.trans (hw _ ha' (Real.toNNReal_le_iff_le_coe.mpr hu.2))
      _ ≤ _ := by
        rw [setLIntegral_const, Real.volume_Ioc, mul_comm, ← ENNReal.ofReal_coe_nnreal]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          ((sub_le_self _ a.coe_nonneg).trans hb)) _
  have hC : C = 0 := by
    by_contra hn
    have hf : C ≠ ∞ := ((add_le_add (cost_mono zero_le hb)
      (cost_mono zero_le hb)).trans_lt hfin.lt_top).ne
    have hz : cost P Z a b ≤ R := le_add_self.trans (hw a le_rfl hab)
    have hle := add_le_add hyc hz
    rw [← add_one_mul] at hle
    exact (not_lt_of_ge hle) (by
      simpa only [R, mul_assoc, one_mul] using ENNReal.mul_lt_mul_left hn hf hsmall)
  constructor
  · have hy0 : energy P (Y a) = 0 := by
      apply le_zero_iff.mp
      simpa [R, hC] using le_self_add.trans (hw a le_rfl hab)
    have hm := ((hY.adapted a).mono (F.le a) le_rfl).eNorm.pow_const 2
    filter_upwards [(lintegral_eq_zero_iff hm).mp hy0] with ω hω
    simpa using hω
  · rw [← cost_add hY hab hb, ← cost_add hZ hab hb, add_add_add_comm, ht, add_zero]
    exact hC

variable {g : ℝ≥0 → Ω → ℝ → ℝ → ℝ} {ξ : Ω → ℝ} {μ : ℝ}

/-- The generator evaluated along a pair of paths, with real time for interval integration. -/
private noncomputable def drift (g : ℝ≥0 → Ω → ℝ → ℝ → ℝ) (Y Z : ℝ≥0 → Ω → ℝ)
    (ω : Ω) (u : ℝ) := g u.toNNReal ω (Y u.toNNReal ω) (Z u.toNNReal ω)

private lemma local_equation (h : IsBSDESolution P F B T g ξ Y Z)
    {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ T) :
    ∀ᵐ ω ∂P, IntervalIntegrable (drift g Y Z ω) volume a b ∧
      Y a ω + (itoIntegral P F B Z b ω - itoIntegral P F B Z a ω) =
        Y b ω + ∫ u in (a : ℝ)..b, drift g Y Z ω u := by
  obtain ⟨-, -, -, -, hi, eq⟩ := h
  filter_upwards [hi, eq a (hab.trans hb), eq b hb] with ω hi ea eb
  have hi' : IntervalIntegrable (drift g Y Z ω) volume 0 T := hi
  have hm (t : ℝ≥0) (ht : t ≤ T) : (t : ℝ) ∈ Set.uIcc 0 (T : ℝ) := by
    rw [Set.uIcc_of_le T.coe_nonneg]
    exact ⟨t.coe_nonneg, ht⟩
  have hiab := hi'.mono_set (Set.uIcc_subset_uIcc (hm a (hab.trans hb)) (hm b hb))
  have hib := hi'.mono_set (Set.uIcc_subset_uIcc (hm b hb) (hm T le_rfl))
  refine ⟨hiab, ?_⟩
  rw [ea, eb]
  have e := intervalIntegral.integral_add_adjacent_intervals hiab hib
  unfold drift at *
  linarith

/-- Two solutions of a BSDE with a Lipschitz generator agree in the process L² norm. -/
private theorem bsde_unique (hB : IsBrownianReal B P)
    (hF : IsAugmentedBrownianFiltration P F B)
    (hg_lip : ∀ t ω y y' z z', |g t ω y z - g t ω y' z'| ≤ μ * (|y - y'| + |z - z'|))
    {Y' Z' : ℝ≥0 → Ω → ℝ} (h : IsBSDESolution P F B T g ξ Y Z)
    (h' : IsBSDESolution P F B T g ξ Y' Z') :
    ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) T, ‖Y u.toNNReal ω - Y' u.toNNReal ω‖ₑ ^ 2 +
      ‖Z u.toNNReal ω - Z' u.toNNReal ω‖ₑ ^ 2) ∂P = 0 := by
  have hy : IsProgressive F (Y - Y') := h.1.sub h'.1
  have hz : IsProgressive F (Z - Z') := h.2.1.sub h'.2.1
  have hy2 := finite_cost_sub hB hF h.1 h'.1 (T := T) h.2.2.1 h'.2.2.1
  have hz2 := finite_cost_sub hB hF h.2.1 h'.2.1 (T := T) h.2.2.2.1 h'.2.2.2.1
  have hf := ENNReal.add_ne_top.mpr ⟨hy2, hz2⟩
  refine (cost_pair (P := P) (Z := Z - Z') hy 0 T).trans (backward_zero hy hz hf ?_ μ ?_)
  · filter_upwards [h.2.2.2.2.2 T le_rfl, h'.2.2.2.2.2 T le_rfl] with ω e e'
    simp [e, e']
  intro a b hab hb he
  obtain ⟨M, hm, em, -⟩ := stopped_martingale hB hF h.2.1 (T := T) h.2.2.2.1
  obtain ⟨N, hn, en, -⟩ := stopped_martingale hB hF h'.2.1 (T := T) h'.2.2.2.1
  have hp (t) (ht : t ≤ T) : MemLp ((M - N) t) 2 P :=
    ((memLp_itoIntegral ..).ae_eq (em t ht).symm).sub
      ((memLp_itoIntegral ..).ae_eq (en t ht).symm)
  have eq (t) (ht : t ≤ T) : energy P ((M - N) t) = cost P (Z - Z') 0 t := by
    rw [← cost_sub hB hF h.2.1 h'.2.1 (T := T) h.2.2.2.1 h'.2.2.2.1 ht]
    apply lintegral_congr_ae
    filter_upwards [em t ht, en t ht] with ω e e'
    simp [e, e']
  have ha := hab.trans hb
  refine window_bound (hm.sub hn) hy hz hab (hp a ha) (hp b hb) (eq a ha) (eq b hb)
    (f := fun ω u ↦ drift g Y Z ω u - drift g Y' Z' ω u) ?_
    (fun ω u ↦ hg_lip _ _ _ _ _ _)
    ((add_le_add (cost_mono zero_le hb) (cost_mono zero_le hb)).trans_lt hf.lt_top).ne
  filter_upwards [local_equation h hab hb, local_equation h' hab hb, he,
    em a ha, em b hb, en a ha, en b hb] with ω e e' he ma mb na nb
  refine ⟨e.1.sub e'.1, ?_⟩
  rw [intervalIntegral.integral_sub e.1 e'.1]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, ma, mb, na, nb] at he ⊢
  linarith [e.2, e'.2]

open Filter Topology

-- Recover adaptedness by approaching each time from below on a countable grid.
omit [IsProbabilityMeasure P] in
private lemma progressive_modification (hF : IsAugmentedBrownianFiltration P F B)
    {M J : ℝ≥0 → Ω → ℝ} (hm : Adapted F M)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ J t ω)) (he : ∀ t, J t =ᵐ[P] M t) :
    ∃ X, IsProgressive F X ∧ (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      ∀ t, X t =ᵐ[P] M t := by
  classical
  let G := {ω | Continuous (fun t ↦ J t ω) ∧
    ∀ k n : ℕ, J (k / (n : ℝ≥0)) ω = M (k / (n : ℝ≥0)) ω}
  have hg : ∀ᵐ ω ∂P, ω ∈ G := hc.and
    (ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun n ↦ he _)
  let A := (toMeasurable P Gᶜ)ᶜ
  have ha : A ⊆ G := Set.compl_subset_compl.mp
    (by simpa [A] using subset_toMeasurable P Gᶜ)
  have hp : P Aᶜ = 0 := by
    simp only [A, compl_compl, measure_toMeasurable]
    exact ae_iff.mp hg
  have hA (t) : MeasurableSet[F t] A := by
    rw [hF t]
    refine MeasurableSet.of_compl ?_
    exact (le_sup_right : _ ≤ _ ⊔ MeasurableSpace.generateFrom
      {N | MeasurableSet N ∧ P N = 0}) _ (MeasurableSpace.measurableSet_generateFrom
        ⟨(measurableSet_toMeasurable P Gᶜ).compl.compl, hp⟩)
  let X := fun t ↦ A.indicator (J t)
  have hX (ω) : Continuous fun t ↦ X t ω := by
    by_cases h : ω ∈ A
    · simpa only [X, Set.indicator_of_mem h] using (ha h).1
    · simp [X, Set.indicator_of_notMem h, continuous_const]
  have hxm : Adapted F X := by
    intro t
    let q (n : ℕ) : ℝ≥0 := ⌊(t : ℝ) * n⌋₊ / (n : ℝ≥0)
    have hq : Tendsto q atTop (𝓝 t) := by
      apply NNReal.tendsto_coe.mp
      simpa [q, Function.comp_def] using
        (tendsto_nat_floor_mul_div_atTop t.coe_nonneg).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
    have hl (n) : q n ≤ t := by
      change (q n : ℝ) ≤ (t : ℝ)
      simp only [q, NNReal.coe_div, NNReal.coe_natCast]
      by_cases hn : n = 0
      · simp [hn]
      exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))
    have e (n) : X (q n) = A.indicator (M (q n)) := by
      ext ω
      by_cases h : ω ∈ A
      · simp only [X, Set.indicator_of_mem h]
        exact (ha h).2 _ _
      · simp [X, h]
    let instLocalAuto2 := F t
    refine measurable_of_tendsto_metrizable (f := fun n ↦ X (q n)) (fun n ↦ ?_)
      (tendsto_pi_nhds.mpr fun ω ↦ ((hX ω).tendsto t).comp hq)
    rw [e]
    exact ((hm _).mono (F.mono (hl n)) le_rfl).indicator (hA t)
  refine ⟨X, (hxm.stronglyAdapted.isStronglyProgressive_of_continuous hX).isProgressive,
    hX, fun t ↦ ?_⟩
  have heA : ∀ᵐ ω ∂P, ω ∈ A := ae_iff.mpr hp
  filter_upwards [heA, he t] with ω h e
  rwa [show X t ω = J t ω from Set.indicator_of_mem h _]

omit [IsProbabilityMeasure P] in
private lemma mem_two {X : Ω → ℝ} (hm : Measurable X) (hf : energy P X ≠ ∞) :
    MemLp X 2 P := by
  apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hm.aestronglyMeasurable).mpr
  simpa only [energy, ENNReal.toReal_ofNat, ENNReal.rpow_two] using hf.lt_top

omit [IsProbabilityMeasure P] in
private lemma time_integrable (hy : IsProgressive F Y) (hf : cost P Y 0 T ≠ ∞) :
    ∀ᵐ ω ∂P, IntervalIntegrable (fun u : ℝ ↦ Y u.toNNReal ω) volume 0 T := by
  have hm := ProbabilityTheory.IsProgressive.measurable_toNNReal hy
  have hs := (hm.eNorm.pow_const 2).lintegral_prod_left'
    (μ := volume.restrict (Set.Ioc (0 : ℝ) T))
  filter_upwards [ae_lt_top hs hf] with ω he
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg]
  exact (mem_two (hm.comp (measurable_id.prodMk (measurable_const (a := ω))))
    he.ne).integrable one_le_two

/-- The accumulated drift from time zero. -/
private noncomputable def primitive (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  ∫ u in (0 : ℝ)..t, X u.toNNReal ω

omit [IsProbabilityMeasure P] in
private lemma primitive_bound {t : ℝ≥0} (ht : t ≤ T) (hi : ∀ᵐ ω ∂P,
    IntervalIntegrable (fun u : ℝ ↦ Y u.toNNReal ω) volume 0 T) :
    energy P (primitive Y t) ≤ T * cost P Y 0 T := by
  unfold cost
  rw [← lintegral_const_mul' _ _ (by simp : (T : ℝ≥0∞) ≠ ∞)]
  apply lintegral_mono_ae
  filter_upwards [hi] with ω hw
  have ht' : (t : ℝ) ∈ Set.uIcc (0 : ℝ) T := by
    rw [Set.uIcc_of_le T.coe_nonneg]
    exact ⟨t.coe_nonneg, ht⟩
  refine (drift_bound t.coe_nonneg
    (hw.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc ht'))).trans ?_
  simp only [sub_zero, NNReal.coe_zero, ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul' (by exact_mod_cast ht) (lintegral_mono_set (Set.Ioc_subset_Ioc_right ht))

private lemma bounded_cost (hy : IsProgressive F Y) {C : ℝ≥0∞} (hc : C ≠ ∞)
    (he : ∀ t ≤ T, energy P (Y t) ≤ C) : cost P Y 0 T ≠ ∞ := by
  rw [cost_time hy]
  apply ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ioc (0 : ℝ) T, C)
  · rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    exact ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top
  exact setLIntegral_mono' measurableSet_Ioc fun u hu ↦
    he _ (Real.toNNReal_le_iff_le_coe.mpr hu.2)

private lemma solve_linear (hB : IsBrownianReal B P)
    (hF : IsAugmentedBrownianFiltration P F B)
    {H : ℝ≥0 → Ω → ℝ} (hh : IsProgressive F H) (hh2 : cost P H 0 T ≠ ∞)
    (hz : IsProgressive F Z) (hz2 : cost P Z 0 T ≠ ∞) {c : ℝ}
    (he : ∀ᵐ ω ∂P, ξ ω + primitive H T ω = c + itoIntegral P F B Z T ω) :
    ∃ Y, IsBSDESolution P F B T (fun t ω _ _ ↦ H t ω) ξ Y Z ∧
      ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) (Set.Iic T) := by
  obtain ⟨M, hm, em, J, hj, ej⟩ := stopped_martingale hB hF hz hz2
  obtain ⟨X, hx, cx, ex⟩ := progressive_modification hF hm.1.adapted
    (Eventually.of_forall hj) ej
  have ex' (t) (ht : t ≤ T) := (ex t).trans (em t ht)
  have hx2 : cost P X 0 T ≠ ∞ := by
    apply bounded_cost hx hz2
    intro t ht
    have hzt := ((cost_mono le_rfl ht).trans_lt hz2.lt_top).ne
    refine le_trans ?_ (cost_mono le_rfl ht)
    have hi := lintegral_itoIntegral_sq_of_isProgressive hB.toIsPreBrownianReal
      (adapted_augmented hF) (independent_augmented hB hF) hz t hzt
    refine le_of_eq (Eq.trans ?_ hi)
    apply lintegral_congr_ae
    filter_upwards [ex' t ht] with ω e
    rw [e]
  clear hm em hj ej J ex M
  have hi := time_integrable hh hh2
  let A := fun t ↦ primitive H (min t T)
  have ha : Adapted F A := fun t ↦
    (ProbabilityTheory.IsProgressive.adapted_timeIntegral hh (min t T)).mono
      (F.mono (min_le_left _ _)) le_rfl
  have hc : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω := by
    filter_upwards [hi] with ω h
    have hc := intervalIntegral.continuousOn_primitive_interval' h Set.left_mem_uIcc
    exact hc.comp_continuous (NNReal.continuous_coe.comp
      (continuous_id.min continuous_const)) fun t ↦ by
        rw [Set.uIcc_of_le T.coe_nonneg]
        exact ⟨(min t T).coe_nonneg, min_le_right t T⟩
  obtain ⟨U, hu, cu, eu⟩ := progressive_modification hF ha hc (fun t ↦ ae_eq_refl _)
  have eu' (t) (ht : t ≤ T) : U t =ᵐ[P] primitive H t := by
    simpa only [A, min_eq_left ht] using eu t
  have hu2 : cost P U 0 T ≠ ∞ := by
    apply bounded_cost hu (ENNReal.mul_ne_top (by simp : (T : ℝ≥0∞) ≠ ∞) hh2)
    intro t ht
    refine le_trans (le_of_eq ?_) (primitive_bound ht hi)
    apply lintegral_congr_ae
    filter_upwards [eu' t ht] with ω e
    rw [e]
  have hk : IsProgressive F (fun _ _ ↦ -c) := isProgressive_const F (-c)
  have hk2 := bounded_cost (T := T) (P := P) hk
    (C := ‖(-c)‖ₑ ^ 2) (by simp) (fun t _ ↦ by simp [energy])
  refine ⟨fun t ω ↦ X t ω - (-c) - U t ω,
    ⟨(hx.sub hk).sub hu, hz, finite_cost_sub hB hF (hx.sub hk) hu
      (finite_cost_sub hB hF hx hk hx2 hk2) hu2, hz2, hi, ?_⟩,
    Eventually.of_forall fun ω ↦ ((cx ω).sub continuous_const |>.sub (cu ω)).continuousOn⟩
  intro t ht
  filter_upwards [he, hi, ex' t ht, eu' t ht] with ω e h e₁ e₂
  have ht' : (t : ℝ) ∈ Set.uIcc (0 : ℝ) T := by
    rw [Set.uIcc_of_le T.coe_nonneg]
    exact ⟨t.coe_nonneg, ht⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (h.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc ht'))
    (h.mono_set (Set.uIcc_subset_uIcc ht' Set.right_mem_uIcc))
  rw [e₁, e₂]
  unfold primitive at *
  linarith

/-- The product of the probability measure and time measure on `(0, T]`. -/
private noncomputable abbrev productMeasure (P : Measure Ω) (T : ℝ≥0) :=
  P.prod (volume.restrict (Set.Ioc (0 : ℝ) T))

/-- View a process as a function on the product space with the sample point first. -/
private def asFunction (X : ℝ≥0 → Ω → ℝ) (p : Ω × ℝ) := X p.2.toNNReal p.1

/-- The subset of the product L² space with progressive representatives. -/
private def progressiveSpace (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    Set (Lp ℝ 2 (productMeasure P T)) :=
  {x | ∃ X, IsProgressive F X ∧ asFunction X =ᵐ[productMeasure P T] x}

omit [IsProbabilityMeasure P] in
private lemma progressive_closed : IsClosed (progressiveSpace P F T) := by
  apply IsSeqClosed.isClosed
  intro x y hx hxy
  choose X hp he using hx
  obtain ⟨n, -, hn⟩ := (tendstoInMeasure_of_tendsto_Lp hxy).exists_seq_tendsto_ae
  refine ⟨fun t ω ↦ limsup (fun i ↦ X (n i) t ω) atTop, ?_, ?_⟩
  · intro t
    let instLocalAuto3 := F t
    exact Measurable.limsup fun i ↦ hp (n i) t
  filter_upwards [hn, ae_all_iff.mpr he] with p h h'
  exact (h.congr fun i ↦ (h' (n i)).symm).limsup_eq

omit [IsProbabilityMeasure P] in
private lemma cost_product (hy : IsProgressive F Y) :
    cost P Y 0 T = energy (productMeasure P T) (asFunction Y) := by
  have hm : Measurable (asFunction Y) :=
    (ProbabilityTheory.IsProgressive.measurable_toNNReal hy).comp measurable_swap
  rw [energy, lintegral_prod _ (hm.eNorm.pow_const 2).aemeasurable]
  rfl

omit [IsProbabilityMeasure P] in
private lemma realize (x : progressiveSpace P F T) :
    ∃ X, IsProgressive F X ∧ cost P X 0 T ≠ ∞ ∧ asFunction X =ᵐ[productMeasure P T] x.val := by
  obtain ⟨X, hx, e⟩ := x.property
  refine ⟨X, hx, ?_, e⟩
  rw [cost_product hx, energy_eq ((Lp.memLp x.val).ae_eq e.symm)]
  exact ENNReal.ofReal_ne_top

omit [IsProbabilityMeasure P] in
private lemma embed (hy : IsProgressive F Y) (hy2 : cost P Y 0 T ≠ ∞) :
    ∃ x : progressiveSpace P F T, asFunction Y =ᵐ[productMeasure P T] x.val := by
  rw [cost_product hy] at hy2
  have hm : Measurable (asFunction Y) :=
    (ProbabilityTheory.IsProgressive.measurable_toNNReal hy).comp measurable_swap
  have h := mem_two hm hy2
  exact ⟨⟨h.toLp _, Y, hy, h.coeFn_toLp.symm⟩, h.coeFn_toLp.symm⟩

private lemma cost_dist (hy : IsProgressive F Y) (hz : IsProgressive F Z)
    {x y : progressiveSpace P F T} (ex : asFunction Y =ᵐ[productMeasure P T] x.val)
    (ey : asFunction Z =ᵐ[productMeasure P T] y.val) :
    cost P (Y - Z) 0 T = edist x y ^ 2 := by
  change integrandDist P Y Z T = edist x.val y.val ^ 2
  rw [Lp.edist_def, integrandDist_eq_eLpNorm_sq
    (measurable_restrictIoc (ProbabilityTheory.IsProgressive.measurable_toNNReal hy) T)
    (measurable_restrictIoc (ProbabilityTheory.IsProgressive.measurable_toNNReal hz) T)]
  exact congrArg (· ^ 2) (eLpNorm_congr_ae (ex.sub ey))

private lemma prog_comp (hg : ∀ y z, IsProgressive F fun t ω ↦ g t ω y z)
    (hl : ∀ t ω y y' z z', |g t ω y z - g t ω y' z'| ≤ μ * (|y - y'| + |z - z'|))
    (hy : IsProgressive F Y) (hz : IsProgressive F Z) :
    IsProgressive F fun t ω ↦ g t ω (Y t ω) (Z t ω) := by
  intro t
  let instLocalAuto4 := F t
  let f := fun p : ℝ × ℝ ↦ fun q : Set.Iic t × Ω ↦ g q.1 q.2 p.1 p.2
  have hc (q) : Continuous fun p ↦ f p q := by
    apply LipschitzWith.continuous (K := (2 * |μ|).toNNReal)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [f, Real.dist_eq, Prod.dist_eq, Real.coe_toNNReal (2 * |μ|) (by positivity)]
    refine (hl ..).trans ?_
    have h := add_le_add (le_max_left |x.1 - y.1| |x.2 - y.2|)
      (le_max_right |x.1 - y.1| |x.2 - y.2|)
    nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg μ),
      mul_le_mul_of_nonneg_right (le_abs_self μ) (add_nonneg (abs_nonneg (x.1 - y.1))
        (abs_nonneg (x.2 - y.2)))]
  exact (measurable_uncurry_of_continuous_of_measurable hc
    (fun p ↦ hg p.1 p.2 t)).comp (((hy t).prodMk (hz t)).prodMk measurable_id)

/-- The process obtained by evaluating the generator along the two input processes. -/
private def evaluate (g : ℝ≥0 → Ω → ℝ → ℝ → ℝ) (Y Z : ℝ≥0 → Ω → ℝ) :=
  fun t ω ↦ g t ω (Y t ω) (Z t ω)

omit [IsProbabilityMeasure P] in
private lemma cost_comp
    (hl : ∀ t ω y y' z z', |g t ω y z - g t ω y' z'| ≤ μ * (|y - y'| + |z - z'|))
    {Y' Z' : ℝ≥0 → Ω → ℝ} (hy : IsProgressive F Y) (hy' : IsProgressive F Y')
    (a b : ℝ≥0) :
    cost P (evaluate g Y Z - evaluate g Y' Z') a b ≤
      ENNReal.ofReal (2 * μ ^ 2) * (cost P (Y - Y') a b + cost P (Z - Z') a b) := by
  have h : IsProgressive F (Y - Y') := hy.sub hy'
  rw [← cost_pair h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun u ↦ lipschitz_sq (hl ..)

omit [IsProbabilityMeasure P] in
private lemma comp_finite (hg : ∀ y z, IsProgressive F fun t ω ↦ g t ω y z)
    (hl : ∀ t ω y y' z z', |g t ω y z - g t ω y' z'| ≤ μ * (|y - y'| + |z - z'|))
    (h0 : cost P (fun t ω ↦ g t ω 0 0) 0 T ≠ ∞)
    (hy : IsProgressive F Y) (hz : IsProgressive F Z)
    (hy2 : cost P Y 0 T ≠ ∞) (hz2 : cost P Z 0 T ≠ ∞) :
    cost P (evaluate g Y Z) 0 T ≠ ∞ := by
  have hg' : IsProgressive F (evaluate g Y Z) := prog_comp hg hl hy hz
  have hg0 : IsProgressive F (evaluate g 0 0) := hg 0 0
  have hd := cost_comp (P := P) (Z := Z) (Z' := 0) (Y' := 0) hl hy
    (isProgressive_const F 0) 0 T
  rw [sub_zero, sub_zero] at hd
  have hfin := (hd.trans_lt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨hy2, hz2⟩)).lt_top).ne
  have mem (X : ℝ≥0 → Ω → ℝ) (hx : IsProgressive F X) (he : cost P X 0 T ≠ ∞) :
      MemLp (asFunction X) 2 (productMeasure P T) := by
    rw [cost_product hx] at he
    exact mem_two ((ProbabilityTheory.IsProgressive.measurable_toNNReal hx).comp
      measurable_swap) he
  have hm : MemLp (asFunction (evaluate g Y Z) - asFunction (evaluate g 0 0)) 2
      (productMeasure P T) := mem _ (hg'.sub hg0) hfin
  have hh := hm.add (mem _ hg0 h0)
  rw [sub_add_cancel] at hh
  rw [cost_product hg', energy_eq hh]
  exact ENNReal.ofReal_ne_top

omit [IsProbabilityMeasure P] in
private lemma split_drift {H : ℝ≥0 → Ω → ℝ} {a b t : ℝ≥0} (hat : a ≤ t) (ht : t ≤ T)
    (hab : a ≤ b) (hb : b ≤ T) (hh : IsProgressive F H) {U : Ω → ℝ}
    (he : ∀ᵐ ω ∂P, IntervalIntegrable (fun u : ℝ ↦ H u.toNNReal ω) volume t T ∧
      U ω = ∫ u in (t : ℝ)..T, H u.toNNReal ω) :
    energy P U ≤ 2 * (ENNReal.ofReal (b - (a : ℝ)) * cost P H a T +
      T * cost P H b T) := by
  let m := max t b
  have htm : t ≤ m := le_max_left _ _
  have hbm : b ≤ m := le_max_right _ _
  have hm : m ≤ T := max_le ht hb
  have hlen : (m : ℝ) - t ≤ b - (a : ℝ) := by
    rcases le_total t b with h | h
    · simp only [m, max_eq_right h]
      exact sub_le_sub_left (show (a : ℝ) ≤ t from hat) _
    · simp only [m, max_eq_left h, sub_self]
      exact sub_nonneg.mpr hab
  have hx := (ProbabilityTheory.IsProgressive.measurable_toNNReal hh).eNorm.pow_const 2
  unfold cost
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ (by simp : (T : ℝ≥0∞) ≠ ∞),
    ← lintegral_add_left ((hx.lintegral_prod_left' (μ := volume.restrict
      (Set.Ioc (a : ℝ) T))).const_mul _), ← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_mono_ae
  filter_upwards [he] with ω e
  have hmid : (m : ℝ) ∈ Set.uIcc (t : ℝ) T := by
    rw [Set.uIcc_of_le (show (t : ℝ) ≤ T from ht)]
    exact ⟨htm, hm⟩
  have h₁ := e.1.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmid)
  have h₂ := e.1.mono_set (Set.uIcc_subset_uIcc hmid Set.right_mem_uIcc)
  rw [e.2, ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  have hs (x y : ℝ) : ‖x + y‖ₑ ^ 2 ≤ 2 * (‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2) := by
    simpa using lipschitz_sq (μ := 1) (y := x) (z := y)
      (show |x + y| ≤ 1 * (|x| + |y|) by simpa using abs_add_le x y)
  refine (hs _ _).trans (mul_le_mul_right (add_le_add ?_ ?_) _)
  · exact (drift_bound htm h₁).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hlen)
      (lintegral_mono_set (Set.Ioc_subset_Ioc hat hm)))
  · rw [← ENNReal.ofReal_coe_nnreal]
    exact (drift_bound hm h₂).trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (sub_le_self _ m.coe_nonneg))
      (lintegral_mono_set (Set.Ioc_subset_Ioc_left hbm)))

private lemma picard_step (hB : IsBrownianReal B P)
    (hF : IsAugmentedBrownianFiltration P F B)
    (hl : ∀ t ω y y' z z', |g t ω y z - g t ω y' z'| ≤ μ * (|y - y'| + |z - z'|))
    {Y' Z' H H' : ℝ≥0 → Ω → ℝ} (hh : IsProgressive F H) (hh' : IsProgressive F H')
    (hf : cost P (H - H') 0 T ≠ ∞)
    (h : IsBSDESolution P F B T (fun t ω _ _ ↦ H t ω) ξ Y Z)
    (h' : IsBSDESolution P F B T (fun t ω _ _ ↦ H' t ω) ξ Y' Z')
    {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ T) :
    cost P (evaluate g Y Z - evaluate g Y' Z') a T ≤
      ENNReal.ofReal (2 * μ ^ 2) * (T + 1 : ℝ≥0∞) * 2 *
        (ENNReal.ofReal (b - (a : ℝ)) * cost P (H - H') a T + T * cost P (H - H') b T) := by
  have hy : IsProgressive F (Y - Y') := h.1.sub h'.1
  have hz : IsProgressive F (Z - Z') := h.2.1.sub h'.2.1
  let R := 2 * (ENNReal.ofReal (b - (a : ℝ)) * cost P (H - H') a T +
    T * cost P (H - H') b T)
  have hf' (u : ℝ≥0) : cost P (H - H') u T ≠ ∞ :=
    ((cost_mono zero_le le_rfl).trans_lt hf.lt_top).ne
  have hr : R ≠ ∞ := ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf' _), ENNReal.mul_ne_top (by simp) (hf' _)⟩)
  have bound (t) (hat : a ≤ t) (ht : t ≤ T) :
      energy P ((Y - Y') t) + cost P (Z - Z') t T ≤ R := by
    obtain ⟨M, hm, em, -⟩ := stopped_martingale hB hF h.2.1 (T := T) h.2.2.2.1
    obtain ⟨N, hn, en, -⟩ := stopped_martingale hB hF h'.2.1 (T := T) h'.2.2.2.1
    have hp (u) (hu : u ≤ T) : MemLp ((M - N) u) 2 P :=
      ((memLp_itoIntegral ..).ae_eq (em u hu).symm).sub
        ((memLp_itoIntegral ..).ae_eq (en u hu).symm)
    have eq (u) (hu : u ≤ T) : energy P ((M - N) u) = cost P (Z - Z') 0 u := by
      rw [← cost_sub hB hF h.2.1 h'.2.1 (T := T) h.2.2.2.1 h'.2.2.2.1 hu]
      apply lintegral_congr_ae
      filter_upwards [em u hu, en u hu] with ω e e'
      simp [e, e']
    refine energy_transfer (hm.sub hn) hy hz ht (hp t ht) (hp T le_rfl)
      (eq t ht) (eq T le_rfl) hr (split_drift hat ht hab hb (H := H - H') (hh.sub hh') ?_)
    filter_upwards [local_equation h ht le_rfl, local_equation h' ht le_rfl,
      h.2.2.2.2.2 t ht, h'.2.2.2.2.2 t ht, em t ht, em T le_rfl, en t ht, en T le_rfl]
      with ω e e' et et' mt mT nt nT
    have hi : IntervalIntegrable (fun u : ℝ ↦ H u.toNNReal ω) volume t T := e.1
    have hi' : IntervalIntegrable (fun u : ℝ ↦ H' u.toNNReal ω) volume t T := e'.1
    refine ⟨hi.sub hi', ?_⟩
    simp only [Pi.sub_apply, Pi.add_apply, mt, mT, nt, nT, intervalIntegral.integral_sub hi hi']
    linarith
  have hcy : cost P (Y - Y') a T ≤ T * R := by
    rw [cost_time hy]
    calc
      _ ≤ ∫⁻ _ in Set.Ioc (a : ℝ) T, R := by
        refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_
        have ha' : a ≤ u.toNNReal := hu.1.le.trans (Real.le_coe_toNNReal u)
        exact le_self_add.trans (bound _ ha' (Real.toNNReal_le_iff_le_coe.mpr hu.2))
      _ ≤ _ := by
        rw [setLIntegral_const, Real.volume_Ioc, mul_comm, ← ENNReal.ofReal_coe_nnreal]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (sub_le_self _ a.coe_nonneg)) _
  have hcz : cost P (Z - Z') a T ≤ R :=
    le_add_self.trans (bound a le_rfl (hab.trans hb))
  rw [mul_assoc, mul_assoc]
  refine (cost_comp hl h.1 h'.1 a T).trans (mul_le_mul_right ?_ _)
  rw [add_one_mul]
  exact add_le_add hcy hcz

-- On successive short intervals the squared distances decay as 2⁻ⁿ, with a constant
-- depending on the interval. Thus some iterate contracts on the entire time horizon.
private lemma picard_fixed {E : Type*} [MetricSpace E] [CompleteSpace E] [Nonempty E]
    (f : E → E) (D : ℝ≥0 → E → E → ℝ) (h0 : ∀ x y, D 0 x y = dist x y ^ 2)
    (hT : ∀ x y, D T x y = 0) (hpos : ∀ a x y, 0 ≤ D a x y)
    (hmono : ∀ a x y, D a x y ≤ D 0 x y)
    {K : ℝ} (hk : 0 ≤ K)
    (hs : ∀ a b, a ≤ b → b ≤ T → ∀ x y, D a (f x) (f y) ≤
      K * (((b : ℝ) - a) * D a x y + T * D b x y)) : ∃ x, f x = x := by
  let q := (1 / 2 : ℝ)
  let Q (a : ℝ≥0) := ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) x y,
    D a (f^[n] x) (f^[n] y) ≤ C * (q ^ n * D 0 x y)
  have hd : 0 < 1 / (4 * K + 1) := by positivity
  have hQ : Q 0 := by
    refine backward_induction (T := T) (Q := Q) hd ⟨0, le_rfl, by simp [hT]⟩ ?_
    rintro a b hab hb hlen ⟨C, hc, hi⟩
    let A := 1 + 4 * K * T * C
    have ha : 1 ≤ A := le_add_of_nonneg_right (by positivity)
    have hl : K * ((b : ℝ) - a) ≤ 1 / 4 := by
      have h := (le_div_iff₀ (by positivity : 0 < 4 * K + 1)).mp hlen
      have h' : (a : ℝ) ≤ b := hab
      linarith
    refine ⟨A, zero_le_one.trans ha, ?_⟩
    intro n x y
    induction n with
    | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, one_mul]
      exact (hmono a x y).trans (le_mul_of_one_le_left (hpos 0 x y) ha)
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hp : 0 ≤ q ^ n * D 0 x y := mul_nonneg
        (pow_nonneg (by unfold q; norm_num) _) (hpos _ _ _)
      refine (hs a b hab hb _ _).trans ((mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab)))
          (mul_le_mul_of_nonneg_left (hi n x y) T.coe_nonneg)) hk).trans ?_)
      rw [pow_succ]
      calc
        _ = (K * ((b : ℝ) - a) * A + K * T * C) * (q ^ n * D 0 x y) := by ring
        _ ≤ (q * A) * (q ^ n * D 0 x y) := by
          apply mul_le_mul_of_nonneg_right _ hp
          have h := mul_le_mul_of_nonneg_right hl (zero_le_one.trans ha)
          unfold q A at *
          linarith
        _ = _ := by ring
  obtain ⟨C, hc, hi⟩ := hQ
  have hl : Tendsto (fun n : ℕ ↦ C * q ^ n) atTop (𝓝 0) := by
    simpa [q] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul C
  obtain ⟨n, hn⟩ := (hl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists
  have hcon : ContractingWith (1 / 2 : ℝ≥0) (f^[n]) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    have h := hi n x y
    rw [h0, h0, ← mul_assoc] at h
    have h' := h.trans (mul_le_mul_of_nonneg_right
      (show C * q ^ n ≤ 1 / 4 from hn.le) (sq_nonneg _))
    push_cast
    nlinarith [dist_nonneg (x := x) (y := y)]
  exact ⟨_, hcon.isFixedPt_fixedPoint_iterate⟩

private lemma gain_dist (hB : IsBrownianReal B P)
    (hF : IsAugmentedBrownianFiltration P F B) (hy : IsProgressive F Y)
    (hz : IsProgressive F Z) (hy2 : cost P Y 0 T ≠ ∞) (hz2 : cost P Z 0 T ≠ ∞)
    {x y : progressiveSpace P F T} (ex : asFunction Y =ᵐ[productMeasure P T] x.val)
    (ey : asFunction Z =ᵐ[productMeasure P T] y.val) :
    dist (itoIntegralL2 P F B Y T) (itoIntegralL2 P F B Z T) = dist x y := by
  have h := integrandDist_eq_dist_sq_itoIntegralL2 hB.toIsPreBrownianReal
    (adapted_augmented hF) (independent_augmented hB hF)
    (isItoApproximable_of_isProgressive hy T hy2)
    (isItoApproximable_of_isProgressive hz T hz2)
  change cost P (Y - Z) 0 T = _ at h
  rw [cost_dist hy hz ex ey, edist_dist, ← ENNReal.ofReal_pow dist_nonneg] at h
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    ((ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp h.symm)

private lemma zero_gain (hB : IsBrownianReal B P)
    (hF : IsAugmentedBrownianFiltration P F B) (t : ℝ≥0) :
    itoIntegral P F B 0 t =ᵐ[P] 0 := by
  have h := lintegral_itoIntegral_sq_of_isProgressive hB.toIsPreBrownianReal
    (adapted_augmented hF) (independent_augmented hB hF) (isProgressive_const F 0) t
    (by simp)
  simp only [eNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    lintegral_zero] at h
  have hm := (memLp_itoIntegral P F B 0 t).aestronglyMeasurable
  have he := (lintegral_eq_zero_iff' (hm.eNorm.pow_const 2)).mp h
  filter_upwards [he] with ω e
  simpa using e

-- The Itô isometry transports completeness of progressive L² to the space of gains.
private lemma gain_space (hB : IsBrownianReal B P)
    (hF : IsAugmentedBrownianFiltration P F B) (T : ℝ≥0) :
    ∃ K : Submodule ℝ (Lp ℝ 2 P), IsClosed (K : Set (Lp ℝ 2 P)) ∧
      ∀ x, x ∈ K ↔ ∃ Z, IsProgressive F Z ∧ cost P Z 0 T ≠ ∞ ∧
        itoIntegral P F B Z T =ᵐ[P] x := by
  let S : Set (Lp ℝ 2 P) := {x | ∃ Z, IsProgressive F Z ∧ cost P Z 0 T ≠ ∞ ∧
    itoIntegral P F B Z T =ᵐ[P] x}
  have hadd (x y : Lp ℝ 2 P) (hx : x ∈ S) (hy : y ∈ S) : x + y ∈ S := by
    obtain ⟨U, hu, hu2, eu⟩ := hx
    obtain ⟨V, hv, hv2, ev⟩ := hy
    refine ⟨U + V, hu.add hv, ?_, ?_⟩
    · have h := comp_finite (g := fun _ _ y z ↦ y + z) (μ := 1)
        (fun y z ↦ isProgressive_const F _) (fun t ω y y' z z' ↦ by
          rw [one_mul, add_sub_add_comm]
          exact abs_add_le _ _) (by simp [cost]) hu hv hu2 hv2
      exact h
    · exact (itoIntegral_add hB (adapted_augmented hF) (independent_augmented hB hF)
        hu hv T hu2 hv2).trans ((eu.add ev).trans (Lp.coeFn_add x y).symm)
  have hsmul (c : ℝ) (x : Lp ℝ 2 P) (hx : x ∈ S) : c • x ∈ S := by
    obtain ⟨U, hu, hu2, eu⟩ := hx
    have hv : IsProgressive F (c • U) := by
      intro t
      let instLocalAuto5 := F t
      exact measurable_const.mul (hu t)
    refine ⟨c • U, hv, ?_, ?_⟩
    · rw [cost_product hu] at hu2
      have hm := mem_two ((ProbabilityTheory.IsProgressive.measurable_toNNReal hu).comp
        measurable_swap) hu2
      rw [cost_product hv, energy_eq (show MemLp (asFunction (c • U)) 2
        (productMeasure P T) from hm.const_smul c)]
      exact ENNReal.ofReal_ne_top
    · refine (itoIntegral_smul hB (adapted_augmented hF) (independent_augmented hB hF)
        hu c T hu2).trans ?_
      filter_upwards [eu, Lp.coeFn_smul c x] with ω e e'
      simp [e, e']
  have hzero : (0 : Lp ℝ 2 P) ∈ S := by
    refine ⟨0, isProgressive_const F 0, by simp [cost], ?_⟩
    exact (zero_gain hB hF T).trans (Lp.coeFn_zero ℝ 2 P).symm
  refine ⟨{ carrier := S
            add_mem' := fun {x y} ↦ hadd x y
            zero_mem' := hzero
            smul_mem' := hsmul }, ?_, fun _ ↦ Iff.rfl⟩
  let instLocalAuto6 : CompleteSpace (progressiveSpace P F T) :=
    progressive_closed.completeSpace_coe
  choose H hp hf he using (fun x : progressiveSpace P F T ↦ realize x)
  let I := fun x ↦ itoIntegralL2 P F B (H x) T
  have hi : Isometry I := Isometry.of_dist_eq fun x y ↦
    gain_dist hB hF (hp x) (hp y) (hf x) (hf y) (he x) (he y)
  have e : S = Set.range I := by
    ext x
    constructor
    · rintro ⟨U, hu, hu2, eu⟩
      obtain ⟨y, ey⟩ := embed hu hu2
      refine ⟨y, ?_⟩
      have hg := gain_dist hB hF (hp y) hu (hf y) hu2 (he y) ey
      rw [dist_self, dist_eq_zero] at hg
      exact hg.trans (Lp.ext ((itoIntegral_ae_eq ..).symm.trans eu))
    · rintro ⟨y, rfl⟩
      exact ⟨H y, hp y, hf y, itoIntegral_ae_eq ..⟩
  change IsClosed S
  rw [e]
  exact hi.isClosedEmbedding.isClosed_range

private lemma uniform_cost {C : ℝ} (hy : IsProgressive F Y)
    (h : ∀ t ω, |Y t ω| ≤ C) (T : ℝ≥0) : cost P Y 0 T ≠ ∞ := by
  refine bounded_cost hy (C := (ENNReal.ofReal C) ^ 2) (by finiteness) fun t _ ↦ ?_
  calc
    _ ≤ ∫⁻ _ : Ω, (ENNReal.ofReal C) ^ 2 ∂P := by
      refine lintegral_mono fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (h t ω)) _
    _ = _ := by simp

private lemma simple_prog (K : ElementaryIntegrand F) :
    IsProgressive F K.toProcess := by
  intro t
  let instLocalAuto7 := F t
  unfold ElementaryIntegrand.toProcess
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  by_cases h : K.time i.castSucc ≤ t
  · exact (((K.measurable_coeff i).mono (F.mono h) le_rfl).comp measurable_snd).indicator
      ((measurable_subtype_coe.comp measurable_fst) measurableSet_Ioc)
  · have hn (u : Set.Iic t) : u.val ∉ Set.Ioc (K.time i.castSucc) (K.time i.succ) :=
      fun e ↦ h (e.1.le.trans u.property)
    simp only [Set.indicator_of_notMem (hn _)]
    exact measurable_const

-- Clip the partition to [s, t] so its coefficients may also depend on the event A.
private lemma simple_clip (K : ElementaryIntegrand F) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : t ≤ T) {A : Set Ω} (ha : MeasurableSet[F s] A) :
    ∃ L : ElementaryIntegrand F, ∀ ω, L.itoIntegral B T ω =
      A.indicator (K.itoIntegral B t - K.itoIntegral B s) ω := by
  let r (u : ℝ≥0) := max s (min u t)
  let L : ElementaryIntegrand F := {
    n := K.n
    time := fun i ↦ r (K.time i)
    monotone_time := fun i j h ↦ max_le_max le_rfl (min_le_min (K.monotone_time h) le_rfl)
    coeff := fun i ↦ if K.time i.castSucc ≤ t then A.indicator (K.coeff i) else 0
    measurable_coeff := by
      intro i
      split_ifs with h
      · exact ((K.measurable_coeff i).mono (F.mono (by
          simp [r, min_eq_left h])) le_rfl).indicator (F.mono (le_max_left _ _) _ ha)
      · exact measurable_const
    bound := |K.bound|
    abs_coeff_le := by
      intro i ω
      split_ifs
      · by_cases hw : ω ∈ A
        · rw [Set.indicator_of_mem hw]
          exact (K.abs_coeff_le i ω).trans (le_abs_self _)
        · simp [hw]
      · simp }
  refine ⟨L, fun ω ↦ ?_⟩
  have hr (u) : min (r u) T = r u :=
    min_eq_left (max_le (hst.trans ht) ((min_le_right u t).trans ht))
  have e (u) : B (r u) ω = B (min u t) ω - B (min u s) ω + B s ω := by
    rcases le_total u s with h|h
    · simp [r, min_eq_left (h.trans hst), min_eq_left h, max_eq_left h]
    · rw [show r u = min u t from max_eq_right (le_min h hst), min_eq_right h]
      ring
  by_cases hw : ω ∈ A
  · rw [Set.indicator_of_mem hw, Pi.sub_apply]
    unfold ElementaryIntegrand.itoIntegral
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [L, hr]
    split_ifs with h
    · rw [e, e, Set.indicator_of_mem hw]
      ring
    · have h₁ := le_of_not_ge h
      have h₂ := h₁.trans (K.monotone_time (Fin.castSucc_le_succ i))
      simp [min_eq_right h₁, min_eq_right h₂, min_eq_right (hst.trans h₁),
        min_eq_right (hst.trans h₂)]
  · simp [L, ElementaryIntegrand.itoIntegral, hw, ite_apply]

/-- Orthogonality to terminal Itô integrals of square-integrable progressive processes. -/
private def OrthogonalGains (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (X : Ω → ℝ) :=
  ∀ H, IsProgressive F H → cost P H 0 T ≠ ∞ →
    ∫ ω, X ω * itoIntegral P F B H T ω ∂P = 0

private lemma orthogonal_increment (hB : IsBrownianReal B P)
    (hF : IsAugmentedBrownianFiltration P F B)
    {X : Ω → ℝ} (hx : MemLp X 2 P) (ho : OrthogonalGains P F B T X)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) {A : Set Ω} (ha : MeasurableSet[F s] A)
    (hz : IsProgressive F Z) (hz2 : cost P Z 0 t ≠ ∞) :
    ∫ ω, A.indicator X ω * (itoIntegral P F B Z t ω - itoIntegral P F B Z s ω) ∂P = 0 := by
  have hp := hB.toIsPreBrownianReal
  have had := adapted_augmented hF
  have hind := independent_augmented hB hF
  have hax := hx.indicator (F.le s A ha).nullMeasurableSet
  obtain ⟨-, K, hk⟩ := isItoApproximable_of_isProgressive hz t hz2
  have hl (u) (hu : u ≤ t) : Tendsto (fun n ↦ toL2 P ((K n).itoIntegral B u))
      atTop (𝓝 (itoIntegralL2 P F B Z u)) := by
    refine tendsto_toL2_itoIntegral hp had hind
      (measurable_restrictIoc (ProbabilityTheory.IsProgressive.measurable_toNNReal hz) u)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hk (fun _ ↦ bot_le) ?_)
    exact fun n ↦ cost_mono (P := P) (a := 0) (Y := (K n).toProcess - Z) le_rfl hu
  let x := hax.toLp _
  have hlim := ((hl t le_rfl).sub (hl s hst)).inner (𝕜 := ℝ) (tendsto_const_nhds (x := x))
  have conv (f g : Lp ℝ 2 P) (U V : Ω → ℝ) (ef : f =ᵐ[P] U) (eg : g =ᵐ[P] V) :
      inner ℝ (f - g) x = ∫ ω, A.indicator X ω * (U ω - V ω) ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f g, ef, eg, hax.coeFn_toLp] with ω e e₁ e₂ e₃
    simp only [x, RCLike.inner_apply, conj_trivial, e, Pi.sub_apply, e₁, e₂, e₃]
  rw [← conv _ _ _ _ (itoIntegral_ae_eq P F B Z t).symm (itoIntegral_ae_eq P F B Z s).symm]
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr (fun n ↦ Eq.symm ?_))
  have eq (u) : toL2 P ((K n).itoIntegral B u) =ᵐ[P] (K n).itoIntegral B u := by
    have h := (K n).memLp_itoIntegral hp u
    simpa only [toL2, h, ↓reduceDIte] using h.coeFn_toLp
  obtain ⟨L, he⟩ := simple_clip (B := B) (K n) hst ht ha
  rw [conv _ _ _ _ (eq t) (eq s), ← ho L.toProcess (simple_prog L)
    (uniform_cost (simple_prog L) L.abs_toProcess_le T)]
  apply integral_congr_ae
  filter_upwards [itoIntegral_toProcess_ae_eq hp had hind L T] with ω e
  by_cases h : ω ∈ A <;> simp [e, he, h]

private lemma volterra {s : ℝ≥0} {v : ℝ≥0 → ℝ} {c M : ℝ} (hm : ∀ t, |v t| ≤ M)
    (hs : v s = 0)
    (he : ∀ a b, s ≤ a → a ≤ b → b ≤ T →
      v b = v a + c * ∫ u in (a : ℝ)..b, v u.toNNReal) :
    ∀ t, s ≤ t → t ≤ T → v t = 0 := by
  let δ := 1 / (2 * |c| + 1)
  have hd : 0 < δ := by unfold δ; positivity
  let Q := fun a : ℝ≥0 ↦ ∀ t : ℝ≥0, s ≤ t → (t : ℝ) + a ≤ T → v t = 0
  suffices Q 0 by simpa [Q] using this
  refine backward_induction (Q := Q) (T := T) hd ?_ ?_
  · intro t ht hl
    have h : t = 0 := by exact_mod_cast (show (t : ℝ) = 0 by linarith [t.coe_nonneg])
    rwa [← ht.antisymm (by rw [h]; exact zero_le)]
  intro a b hab hb hl ih
  let r := max s (T - b)
  have hr : v r = 0 := by
    rcases le_total s (T - b) with h|h
    · rw [show r = T - b from max_eq_right h]
      apply ih _ h
      rw [NNReal.coe_sub hb, sub_add_cancel]
    · rwa [show r = s from max_eq_left h]
  have bound (n : ℕ) : ∀ t : ℝ≥0, r ≤ t → (t : ℝ) + a ≤ T →
      |v t| ≤ M * (1 / 2) ^ n := by
    induction n with
    | zero => simpa using fun t _ _ ↦ hm t
    | succ n hn =>
      intro t ht he'
      have ht' : (r : ℝ) ≤ t := ht
      have hu : t ≤ T := show (t : ℝ) ≤ T by linarith [a.coe_nonneg]
      have hd' : |c| * ((t : ℝ) - r) ≤ 1 / 2 := by
        have h : (T : ℝ) - b ≤ r := by
          rw [← NNReal.coe_sub hb]
          exact_mod_cast (le_max_right s (T - b))
        have h' := (le_div_iff₀ (by positivity : 0 < 2 * |c| + 1)).mp
          (show (t : ℝ) - r ≤ δ by linarith)
        linarith
      rw [he r t (le_max_left _ _) ht hu, hr, zero_add, abs_mul,
        ← Real.norm_eq_abs (∫ u in (r : ℝ)..t, v u.toNNReal)]
      refine (mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (r : ℝ)) (b := (t : ℝ)) (f := fun u ↦ v u.toNNReal)
          (C := M * (1 / 2) ^ n)
          fun u hu ↦ ?_) (abs_nonneg c)).trans ?_
      · rw [Set.uIoc_of_le ht'] at hu
        rw [Real.norm_eq_abs]
        refine hn _ (hu.1.le.trans (Real.le_coe_toNNReal u)) ?_
        rw [Real.coe_toNNReal _ (r.coe_nonneg.trans hu.1.le)]
        linarith [hu.2]
      · rw [abs_of_nonneg (sub_nonneg.mpr ht'), pow_succ]
        have hM := (abs_nonneg _).trans (hm s)
        convert mul_le_mul_of_nonneg_left hd'
          (show 0 ≤ M * (1 / 2 : ℝ) ^ n by positivity) using 1 <;> ring
  intro t ht h
  by_cases ht' : r ≤ t
  · have lim : Tendsto (fun n : ℕ ↦ M * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul M
    exact abs_nonpos_iff.mp (ge_of_tendsto lim (.of_forall fun n ↦ bound n t ht' h))
  · have h' := (lt_max_iff.mp (lt_of_not_ge ht')).resolve_left (not_lt.mpr ht)
    apply ih _ ht
    have h'' : (t : ℝ) < ↑(T - b) := h'
    rw [NNReal.coe_sub hb] at h''
    linarith

-- For an eigenfunction of the second derivative, Itô’s formula gives a scalar integral
-- equation after pairing with the residual on a past event.
private lemma eigen_zero (hB : IsBrownianReal B P) (hc : ∀ ω, Continuous fun t ↦ B t ω)
    (hF : IsAugmentedBrownianFiltration P F B)
    {X : Ω → ℝ} (hx : MemLp X 2 P) (ho : OrthogonalGains P F B T X)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) {A : Set Ω} (ha : MeasurableSet[F s] A)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hb : ∀ x, |f x| ≤ 1)
    {C c : ℝ} (h₁ : ∀ x, |deriv f x| ≤ C) (h₂ : ∀ x, deriv (deriv f) x = c * f x)
    (h0 : ∫ ω, A.indicator X ω * f (B s ω) ∂P = 0) :
    ∫ ω, A.indicator X ω * f (B t ω) ∂P = 0 := by
  let W := A.indicator X
  have hw : MemLp W 2 P := hx.indicator (F.le _ _ ha).nullMeasurableSet
  have hi := hw.integrable one_le_two
  have had := adapted_augmented hF
  have hm (u) := (had u).mono (F.le u) le_rfl
  have hm' := measurable_uncurry_of_continuous_of_measurable hc hm
  have hito := ito_formula hB had (independent_augmented hB hF) hm' hf (max C |c|)
    (fun x ↦ (h₁ x).trans (le_max_left _ _)) fun x ↦ by
      rw [h₂, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hb x)).trans (le_max_right _ _)
  let Z := fun u ω ↦ deriv f (B u ω)
  have hz : IsProgressive F Z := by
    have hd : Continuous (deriv f) := (hf.iterate_deriv' 1 1).continuous
    intro u
    exact hd.measurable.comp
      ((had.stronglyAdapted.isStronglyProgressive_of_continuous hc).isProgressive u)
  let V (u : ℝ≥0) (ω : Ω) := W ω * f (B u ω)
  have hv (u ω) : ‖V u ω‖ ≤ ‖W ω‖ := by
    unfold V
    rw [norm_mul, Real.norm_eq_abs (f _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
  have hv' (u) : Integrable (V u) P :=
    hi.norm.mono' (hi.aestronglyMeasurable.mul
      (hf.continuous.measurable.comp (hm u)).aestronglyMeasurable)
      (.of_forall (hv u))
  refine volterra (s := s) (T := T) (c := 1 / 2 * c)
    (v := fun u ↦ ∫ ω, V u ω ∂P) (M := ∫ ω, ‖W ω‖ ∂P) (fun u ↦ ?_) h0 ?_ t hst ht
  · rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (hv' u).norm hi.norm (hv u))
  intro a b hsa hab hb'
  have hab' : (a : ℝ) ≤ b := hab
  let ν := volume.restrict (Set.Ioc (a : ℝ) b)
  have hprod : Integrable (Function.uncurry (fun ω (u : ℝ) ↦ V (Real.toNNReal u) ω))
      (P.prod ν) := by
    refine (hi.comp_fst ν).norm.mono' ?_ (.of_forall fun p ↦ hv _ _)
    exact (hi.comp_fst ν).aestronglyMeasurable.mul
      ((hf.continuous.measurable.comp (hm'.comp
        ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)))
          |>.aestronglyMeasurable)
  let J := fun u ↦ itoIntegral P F B Z u
  have he : ∫ ω, W ω * (J b ω - J a ω) ∂P = 0 :=
    orthogonal_increment hB hF hx ho hab hb' (F.mono hsa _ ha) hz
      (uniform_cost hz (fun _ _ ↦ h₁ _) b)
  have hj : Integrable (fun ω ↦ W ω * (J b ω - J a ω)) P :=
    hw.integrable_mul ((memLp_itoIntegral P F B Z b).sub
      (memLp_itoIntegral P F B Z a))
  simp only [intervalIntegral.integral_of_le hab']
  rw [← integral_integral_swap hprod, ← integral_const_mul, ← add_zero (∫ ω, V a ω ∂P),
    ← he, ← integral_add (hv' a) hj, ← integral_add
      (f := fun ω ↦ V a ω + W ω * (J b ω - J a ω))
      (g := fun ω ↦ 1 / 2 * c * ∫ y, V y.toNNReal ω ∂ν) ((hv' a).add hj)
      (hprod.integral_prod_left.const_mul (1 / 2 * c))]
  refine integral_congr_ae ?_
  filter_upwards [hito a, hito b] with ω ea eb
  have hh : Continuous fun u : ℝ ↦ f (B u.toNNReal ω) :=
    hf.continuous.comp ((hc ω).comp continuous_real_toNNReal)
  simp only [h₂, intervalIntegral.integral_const_mul] at ea eb
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hh.intervalIntegrable (μ := volume) (0 : ℝ) a) (hh.intervalIntegrable (μ := volume) a b)
  rw [intervalIntegral.integral_of_le hab'] at hadd
  simp only [V, integral_const_mul, ν, J, Z]
  rw [eb, ea, ← hadd]
  ring

-- Compare the two finite measures with densities |X| + X and |X| after mapping by U.
omit [IsProbabilityMeasure P] in
private lemma fourier_zero {X U : Ω → ℝ} (hx : Integrable X P) (hu : Measurable U)
    (hcos : ∀ k : ℝ, ∫ ω, X ω * Real.cos (k * U ω) ∂P = 0)
    (hsin : ∀ k : ℝ, ∫ ω, X ω * Real.sin (k * U ω) ∂P = 0)
    {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    ∫ ω, X ω * f (U ω) ∂P = 0 := by
  let V := fun ω ↦ |X ω| + X ω
  let W := fun ω ↦ |X ω|
  let Q (Y : Ω → ℝ) := (P.withDensity (fun ω ↦ ENNReal.ofReal (Y ω))).map U
  have hv : Integrable V P := hx.abs.add hx
  have hw : Integrable W P := hx.abs
  have fin (Y) (hy : Integrable Y P) : IsFiniteMeasure (Q Y) := by
    have := isFiniteMeasure_withDensity_ofReal hy.hasFiniteIntegral
    unfold Q
    infer_instance
  have vfin := fin V hv
  have wfin := fin W hw
  have calcInt (Y : Ω → ℝ) (hy : Integrable Y P) (hp : ∀ ω, 0 ≤ Y ω)
      (g : ℝ → ℝ) (hg : Measurable g) :
      ∫ x, g x ∂Q Y = ∫ ω, Y ω * g (U ω) ∂P := by
    unfold Q
    rw [integral_map hu.aemeasurable hg.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hy.aemeasurable.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]
  have eq (g : ℝ → ℝ) (hg : Measurable g) (hgb : ∀ x, |g x| ≤ 1) :
      (∫ x, g x ∂Q V) = (∫ x, g x ∂Q W) + ∫ ω, X ω * g (U ω) ∂P := by
    rw [calcInt V hv (fun ω ↦ by unfold V; linarith [neg_le_abs (X ω)]) g hg,
      calcInt W hw (fun ω ↦ abs_nonneg _) g hg]
    have hi (Y : Ω → ℝ) (hy : Integrable Y P) : Integrable (fun ω ↦ Y ω * g (U ω)) P :=
      hy.mul_bdd (hg.comp hu).aestronglyMeasurable (c := 1)
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hgb _)
    rw [← integral_add (hi W hw) (hi X hx)]
    simp only [V, W, add_mul]
  have char (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℝ) :
      charFun μ k = ↑(∫ x, Real.cos (k * x) ∂μ) +
        ↑(∫ x, Real.sin (k * x) ∂μ) * Complex.I := by
    have ci : Integrable (fun x ↦ Real.cos (k * x)) μ :=
      Integrable.of_bound (by fun_prop) 1 (.of_forall fun x ↦ Real.abs_cos_le_one _)
    have si : Integrable (fun x ↦ Real.sin (k * x)) μ :=
      Integrable.of_bound (by fun_prop) 1 (.of_forall fun x ↦ Real.abs_sin_le_one _)
    rw [charFun_apply_real, ← integral_complex_ofReal, ← integral_complex_ofReal,
      ← integral_mul_const, ← integral_add ci.ofReal (si.ofReal.mul_const _)]
    simp only [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul]
  have e : Q V = Q W := by
    refine Measure.ext_of_charFun (funext fun k ↦ ?_)
    rw [char, char, eq (fun x ↦ Real.cos (k * x)) (by fun_prop)
      (fun _ ↦ Real.abs_cos_le_one _), eq (fun x ↦ Real.sin (k * x)) (by fun_prop)
      (fun _ ↦ Real.abs_sin_le_one _), hcos, hsin, add_zero, add_zero]
  have h := eq f hf hb
  rw [e] at h
  linarith

/-- Vanishing against bounded measurable functions of a Brownian observation on an event. -/
private def annihilates (P : Measure Ω) (X : Ω → ℝ) (A : Set Ω)
    (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) : Prop :=
  ∀ f : ℝ → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
    ∫ ω, A.indicator X ω * f (B s ω) ∂P = 0

private lemma propagate (hB : IsBrownianReal B P) (hc : ∀ ω, Continuous fun t ↦ B t ω)
    (hF : IsAugmentedBrownianFiltration P F B)
    {X : Ω → ℝ} (hx : MemLp X 2 P) (ho : OrthogonalGains P F B T X)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) {A : Set Ω} (ha : MeasurableSet[F s] A)
    (h : annihilates P X A B s) : annihilates P X A B t := by
  intro f hf hb
  refine fourier_zero ((hx.integrable one_le_two).indicator (F.le s _ ha))
    ((adapted_augmented hF t).mono (F.le t) le_rfl) ?_ ?_ hf hb
  · intro k
    have hd (x : ℝ) := ((hasDerivAt_id' x).const_mul k)
    have he : deriv (fun x ↦ Real.cos (k * x)) = fun x ↦ -Real.sin (k * x) * k :=
      funext fun x ↦ by simpa using (hd x).cos.deriv
    refine eigen_zero hB hc hF hx ho hst ht ha (f := fun x ↦ Real.cos (k * x))
      (by fun_prop) (fun _ ↦ Real.abs_cos_le_one _) (C := |k|) (c := -(k ^ 2)) ?_ ?_
      (h _ (by fun_prop) (fun _ ↦ Real.abs_cos_le_one _))
    · intro x
      rw [he, abs_mul, abs_neg]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
    · intro x
      rw [he]
      refine ((hd x).sin.neg.mul_const k).deriv.trans ?_
      ring
  · intro k
    have hd (x : ℝ) := ((hasDerivAt_id' x).const_mul k)
    have he : deriv (fun x ↦ Real.sin (k * x)) = fun x ↦ Real.cos (k * x) * k :=
      funext fun x ↦ by simpa using (hd x).sin.deriv
    refine eigen_zero hB hc hF hx ho hst ht ha (f := fun x ↦ Real.sin (k * x))
      (by fun_prop) (fun _ ↦ Real.abs_sin_le_one _) (C := |k|) (c := -(k ^ 2)) ?_ ?_
      (h _ (by fun_prop) (fun _ ↦ Real.abs_sin_le_one _))
    · intro x
      rw [he, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    · intro x
      rw [he, ((hd x).cos.mul_const k).deriv]
      ring

/-- A Brownian cylinder event with a constraint at each of finitely many times. -/
private def cylinder (B : ℝ≥0 → Ω → ℝ) (J : Finset ℝ≥0) (D : ℝ≥0 → Set ℝ) :=
  {ω | ∀ u ∈ J, B u ω ∈ D u}

omit [IsProbabilityMeasure P] in
private lemma cylinder_meas (hF : IsAugmentedBrownianFiltration P F B)
    {J : Finset ℝ≥0} {D : ℝ≥0 → Set ℝ} (hd : ∀ i, MeasurableSet (D i))
    (hj : ∀ i ∈ J, i ≤ T) : MeasurableSet[F T] (cylinder B J D) := by
  have e : cylinder B J D = ⋂ i ∈ J, B i ⁻¹' D i := by ext; simp [cylinder]
  rw [e]
  exact MeasurableSet.biInter J.countable_toSet fun i hi ↦
    F.mono (hj i hi) _ (adapted_augmented hF i (hd i))

private lemma cylinder_zero (hB : IsBrownianReal B P) (hc : ∀ ω, Continuous fun t ↦ B t ω)
    (hF : IsAugmentedBrownianFiltration P F B)
    {X : Ω → ℝ} (hx : MemLp X 2 P) (ho : OrthogonalGains P F B T X)
    (h0 : ∫ ω, X ω ∂P = 0)
    {J : Finset ℝ≥0} {D : ℝ≥0 → Set ℝ} (hd : ∀ i, MeasurableSet (D i))
    {t : ℝ≥0} (ht : t ≤ T) (hj : ∀ i ∈ J, i ≤ t) :
    annihilates P X (cylinder B J D) B t := by
  induction J using Finset.induction_on_max generalizing t with
  | empty =>
    rw [show cylinder B ∅ D = Set.univ by ext; simp [cylinder]]
    refine propagate hB hc hF hx ho (show 0 ≤ t from zero_le) ht MeasurableSet.univ ?_
    intro f _ _
    have h : ∫ ω, X ω * f 0 ∂P = 0 := by rw [integral_mul_const, h0, zero_mul]
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω e
    simp [e]
  | insert u J hlt ih =>
    have hu := hj u (Finset.mem_insert_self _ _)
    have hj' := fun i hi ↦ (hlt i hi).le
    have hm := cylinder_meas hF hd (J := insert u J) (T := u) (by simpa using hj')
    refine propagate hB hc hF hx ho hu ht hm ?_
    intro f hf hb
    have h := ih (hu.trans ht) hj' ((D u).indicator f) (hf.indicator (hd u)) (fun x ↦ by
      by_cases h : x ∈ D u <;> simp [h, hb])
    refine Eq.trans (integral_congr_ae ?_) h
    refine .of_forall fun ω ↦ ?_
    have e : ω ∈ cylinder B (insert u J) D ↔ B u ω ∈ D u ∧ ω ∈ cylinder B J D := by
      simp only [cylinder, Set.mem_ofPred_eq, Finset.forall_mem_insert]
    by_cases h : B u ω ∈ D u
    · by_cases hj : ω ∈ cylinder B J D
      · simp [e.mpr ⟨h, hj⟩, hj, h]
      · have hn : ω ∉ cylinder B (insert u J) D := fun h₁ ↦ hj (e.mp h₁).2
        simp [hn, hj]
    · have hn : ω ∉ cylinder B (insert u J) D := fun h₁ ↦ h (e.mp h₁).1
      simp [hn, h]

-- Brownian cylinders together with measurable null sets generate the augmented filtration.
private lemma orthogonal_zero (hB : IsBrownianReal B P) (hc : ∀ ω, Continuous fun t ↦ B t ω)
    (hF : IsAugmentedBrownianFiltration P F B)
    {X : Ω → ℝ} (hx : MemLp X 2 P) (ho : OrthogonalGains P F B T X)
    (h0 : ∫ ω, X ω ∂P = 0) (hm : Measurable[F T] X) : X =ᵐ[P] 0 := by
  let C := {A : Set Ω | MeasurableSet[F T] A ∧
    (P A = 0 ∨ ∃ J : Finset ℝ≥0, ∃ D : ℝ≥0 → Set ℝ, (∀ i, MeasurableSet (D i)) ∧
      (∀ i ∈ J, i ≤ T) ∧ A = cylinder B J D)}
  have hp : IsPiSystem C := by
    rintro A ⟨ha, h⟩ E ⟨he, h'⟩ _
    refine ⟨ha.inter he, ?_⟩
    rcases h with h|⟨J, D, hd, hj, rfl⟩
    · exact Or.inl (measure_mono_null Set.inter_subset_left h)
    rcases h' with h'|⟨K, G, hg, hk, rfl⟩
    · exact Or.inl (measure_mono_null Set.inter_subset_right h')
    refine Or.inr ⟨J ∪ K, fun i ↦ (if i ∈ J then D i else Set.univ) ∩
      (if i ∈ K then G i else Set.univ), fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · dsimp only
      split_ifs <;> exact MeasurableSet.inter (by first | apply hd | exact MeasurableSet.univ)
        (by first | apply hg | exact MeasurableSet.univ)
    · exact (Finset.mem_union.mp hi).elim (hj i) (hk i)
    · ext ω
      simp only [cylinder, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
      constructor
      · rintro ⟨h₁, h₂⟩ i _
        constructor
        · split_ifs with hi
          · exact h₁ i hi
          · trivial
        · split_ifs with hi
          · exact h₂ i hi
          · trivial
      · intro h
        exact ⟨fun i hi ↦ by simpa [hi] using (h i (Or.inl hi)).1,
          fun i hi ↦ by simpa [hi] using (h i (Or.inr hi)).2⟩
  have hgen : F T = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ h ↦ h.1)
    rw [hF T]
    refine sup_le (iSup₂_le fun i hi ↦ ?_) (MeasurableSpace.generateFrom_le fun A h ↦ ?_)
    · rintro A ⟨D, hd, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨F.mono hi _ (adapted_augmented hF i hd), Or.inr ⟨{i}, fun _ ↦ D,
          fun _ ↦ hd, by simpa using hi, ?_⟩⟩
      ext
      simp [cylinder]
    · apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨?_, Or.inl h.2⟩
      rw [hF T]
      exact (le_sup_right : _ ≤ _ ⊔ MeasurableSpace.generateFrom
        {N | MeasurableSet N ∧ P N = 0}) _ (MeasurableSpace.measurableSet_generateFrom h)
  have hi := hx.integrable one_le_two
  have hall (A) (ha : MeasurableSet[F T] A) : ∫ ω in A, X ω ∂P = 0 := by
    refine MeasurableSpace.induction_on_inter (C := fun A _ ↦ ∫ ω in A, X ω ∂P = 0)
      hgen hp (by simp) ?_ ?_ ?_ A ha
    · rintro E ⟨he, h|⟨J, D, hd, hj, rfl⟩⟩
      · simp [Measure.restrict_eq_zero.mpr h]
      have hz := cylinder_zero hB hc hF hx ho h0 hd le_rfl hj (fun _ ↦ 1) measurable_const
        (by simp)
      simpa only [mul_one, integral_indicator (F.le _ _ he)] using hz
    · intro E he hz
      simpa [hz, h0] using integral_add_compl (F.le _ _ he) hi
    · intro E hdis hm' hz
      rw [integral_iUnion (fun i ↦ F.le _ _ (hm' i)) hdis hi.integrableOn]
      simp [hz]
  let A := {ω | 0 ≤ X ω}
  have ha : MeasurableSet[F T] A := measurableSet_le measurable_const hm
  have e : ∫ ω, |X ω| ∂P = 0 := by
    have he : (fun ω ↦ |X ω|) = fun ω ↦ A.indicator X ω - Aᶜ.indicator X ω := by
      ext ω
      by_cases h : 0 ≤ X ω
      · simp [A, h, abs_of_nonneg h]
      · simp [A, h, abs_of_neg (lt_of_not_ge h)]
    rw [he, integral_sub (hi.indicator (F.le T _ ha)) (hi.indicator (F.le T _ ha.compl)),
      integral_indicator (F.le T _ ha), integral_indicator (F.le T _ ha.compl),
      hall _ ha, hall _ ha.compl, sub_zero]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun ω ↦ abs_nonneg (X ω)) hi.abs).mp e] with ω h
  simpa using h

private lemma representation (hB : IsBrownianReal B P)
    (hc : ∀ ω, Continuous fun t ↦ B t ω) (hF : IsAugmentedBrownianFiltration P F B)
    (hm : Measurable[F T] ξ) (hx : MemLp ξ 2 P) :
    ∃ Z c, IsProgressive F Z ∧ cost P Z 0 T ≠ ∞ ∧
      ∀ᵐ ω ∂P, ξ ω = c + itoIntegral P F B Z T ω := by
  obtain ⟨K, hclosed, hK⟩ := gain_space hB hF T
  let instLocalAuto8 : CompleteSpace K := hclosed.completeSpace_coe
  let c := ∫ ω, ξ ω ∂P
  have hv : MemLp (fun ω ↦ ξ ω - c) 2 P := hx.sub (memLp_const c)
  let v := hv.toLp _
  let w := K.starProjection v
  obtain ⟨Z, hz, hz2, ez⟩ := (hK w).mp (K.starProjection_apply_mem v)
  obtain ⟨M, hM, em, -⟩ := stopped_martingale hB hF hz hz2
  have eM : M T =ᵐ[P] w := (em T le_rfl).trans ez
  let X := fun ω ↦ ξ ω - c - M T ω
  have ex : (v - w : Lp ℝ 2 P) =ᵐ[P] X := by
    filter_upwards [Lp.coeFn_sub v w, hv.coeFn_toLp, eM] with ω e e' e''
    rw [e, Pi.sub_apply, ← e'']
    exact congrArg (· - M T ω) e'
  have ho : OrthogonalGains P F B T X := by
    intro H hh hh2
    let u := itoIntegralL2 P F B H T
    have eu := itoIntegral_ae_eq P F B H T
    have hu : u ∈ K := (hK u).mpr ⟨H, hh, hh2, eu⟩
    have he := (K.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal v) u hu
    change inner ℝ u (v - w) = 0 at he
    rw [L2.inner_def] at he
    refine Eq.trans (integral_congr_ae ?_) he
    filter_upwards [ex, eu] with ω e e'
    simp only [RCLike.inner_apply, conj_trivial, e, e', u]
  have h0 : ∫ ω, M T ω ∂P = 0 := by
    have e : M 0 =ᵐ[P] 0 := by
      refine (em 0 zero_le).trans ?_
      refine (itoIntegral_ae_eq ..).trans ?_
      rw [itoIntegralL2_congr hB.toIsPreBrownianReal (adapted_augmented hF)
        (independent_augmented hB hF) (K := 0) (by simp)]
      exact (itoIntegral_ae_eq ..).symm.trans (zero_gain hB hF 0)
    rw [← integral_condExp (F.le 0)]
    exact integral_eq_zero_of_ae ((hM.2 0 T zero_le).trans e)
  have hm0 : ∫ ω, X ω ∂P = 0 := by
    unfold X
    rw [integral_sub (hv.integrable one_le_two) (hM.integrable T),
      integral_sub (hx.integrable one_le_two) (integrable_const c), h0]
    simp [c]
  have he := orthogonal_zero hB hc hF ((Lp.memLp _).ae_eq ex) ho hm0
    ((hm.sub measurable_const).sub (hM.1 T).measurable)
  refine ⟨Z, c, hz, hz2, ?_⟩
  filter_upwards [he, em T le_rfl] with ω e e'
  simp only [X, Pi.zero_apply, e'] at e
  linarith

private lemma linear_solution (hB : IsBrownianReal B P)
    (hc : ∀ ω, Continuous fun t ↦ B t ω) (hF : IsAugmentedBrownianFiltration P F B)
    (hm : Measurable[F T] ξ) (hx : MemLp ξ 2 P)
    {H : ℝ≥0 → Ω → ℝ} (hh : IsProgressive F H) (hh2 : cost P H 0 T ≠ ∞) :
    ∃ Y Z, IsBSDESolution P F B T (fun t ω _ _ ↦ H t ω) ξ Y Z ∧
      ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) (Set.Iic T) := by
  have ha : Measurable[F T] (primitive H T) :=
    ProbabilityTheory.IsProgressive.adapted_timeIntegral hh T
  have hi := mem_two (ha.mono (F.le T) le_rfl) (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by simp : (T : ℝ≥0∞) ≠ ∞) hh2)
    (primitive_bound le_rfl (time_integrable hh hh2)))
  obtain ⟨Z, c, hz, hz2, e⟩ := representation hB hc hF (hm.add ha) (hx.add hi)
  obtain ⟨Y, hy⟩ := solve_linear hB hF hh hh2 hz hz2 (c := c) e
  exact ⟨Y, Z, hy⟩

omit [IsProbabilityMeasure P] in
private lemma tail_congr {U V : ℝ≥0 → Ω → ℝ}
    (hu : asFunction U =ᵐ[productMeasure P T] asFunction Y)
    (hv : asFunction V =ᵐ[productMeasure P T] asFunction Z) (a : ℝ≥0) :
    cost P (U - V) a T = cost P (Y - Z) a T := by
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hu, Measure.ae_ae_of_ae_prod hv] with ω e e'
  have hle : volume.restrict (Set.Ioc (a : ℝ) T) ≤ volume.restrict (Set.Ioc (0 : ℝ) T) :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc_left a.coe_nonneg) le_rfl
  apply lintegral_congr_ae
  filter_upwards [ae_mono hle e, ae_mono hle e'] with u h h'
  simp only [asFunction] at h h'
  simp only [Pi.sub_apply, h, h']

-- Iterate on drifts so each Picard step requires only one linear BSDE.
private lemma fixed_drift (hB : IsBrownianReal B P)
    (hc : ∀ ω, Continuous fun t ↦ B t ω) (hF : IsAugmentedBrownianFiltration P F B)
    (hg : ∀ y z, IsProgressive F fun t ω ↦ g t ω y z)
    (hg0 : cost P (fun t ω ↦ g t ω 0 0) 0 T ≠ ∞)
    (hl : ∀ t ω y y' z z', |g t ω y z - g t ω y' z'| ≤ μ * (|y - y'| + |z - z'|))
    (hm : Measurable[F T] ξ) (hx : MemLp ξ 2 P) :
    ∃ H Y Z, IsBSDESolution P F B T (fun t ω _ _ ↦ H t ω) ξ Y Z ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) (Set.Iic T)) ∧
      asFunction H =ᵐ[productMeasure P T] asFunction (evaluate g Y Z) := by
  let E := progressiveSpace P F T
  let instLocalAuto9 : CompleteSpace E := progressive_closed.completeSpace_coe
  obtain ⟨x₀, -⟩ := embed (T := T) (P := P) (isProgressive_const F 0) (by simp [cost])
  let instLocalAuto10 : Nonempty E := ⟨x₀⟩
  choose H hp hf he using (fun x : E ↦ realize x)
  choose Y Z hs hy using fun x ↦ linear_solution hB hc hF hm hx (hp x) (hf x)
  let G (x : E) := evaluate g (Y x) (Z x)
  have gp (x) : IsProgressive F (G x) := prog_comp hg hl (hs x).1 (hs x).2.1
  have gf (x) : cost P (G x) 0 T ≠ ∞ := comp_finite hg hl hg0 (hs x).1 (hs x).2.1
    (hs x).2.2.1 (hs x).2.2.2.1
  choose f ef using fun x ↦ embed (gp x) (gf x)
  let D (a : ℝ≥0) (x y : E) := (cost P (H x - H y) a T).toReal
  have fin (a : ℝ≥0) (x y : E) : cost P (H x - H y) a T ≠ ∞ :=
    ne_top_of_le_ne_top (finite_cost_sub hB hF (hp x) (hp y) (hf x) (hf y))
      (cost_mono zero_le le_rfl)
  have hzero (x y : E) : D 0 x y = dist x y ^ 2 := by
    unfold D
    rw [cost_dist (hp x) (hp y) (he x) (he y), edist_dist, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal dist_nonneg]
  let K := 2 * μ ^ 2 * ((T : ℝ) + 1) * 2
  have hstep (a b : ℝ≥0) (hab : a ≤ b) (hb : b ≤ T) (x y : E) :
      D a (f x) (f y) ≤ K * (((b : ℝ) - a) * D a x y + T * D b x y) := by
    have h := picard_step hB hF hl (hp x) (hp y) (fin 0 x y) (hs x) (hs y) hab hb
    have ha : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr hab
    have h₁ := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := (b : ℝ) - a)) (fin a x y)
    have h₂ := ENNReal.mul_ne_top (by simp : (T : ℝ≥0∞) ≠ ∞) (fin b x y)
    have h₃ := ENNReal.toReal_mono (by
      have := fin a x y
      have := fin b x y
      finiteness) h
    have e (z) := (he (f z)).trans (ef z).symm
    unfold D K
    rw [tail_congr (e x) (e y)]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_add h₁ h₂, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * μ ^ 2), ENNReal.toReal_ofNat,
      ENNReal.toReal_add (by simp : (T : ℝ≥0∞) ≠ ∞) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.coe_toReal] using h₃
  obtain ⟨x, hfix⟩ := picard_fixed (T := T) f D hzero (by simp [D, cost])
    (fun _ _ _ ↦ ENNReal.toReal_nonneg)
    (fun a x y ↦ ENNReal.toReal_mono (fin 0 x y) (cost_mono zero_le le_rfl))
    (K := K) (by unfold K; positivity) hstep
  refine ⟨H x, Y x, Z x, hs x, hy x, (he x).trans ?_⟩
  simpa only [hfix] using (ef x).symm

end

/-- **Existence and uniqueness for BSDEs with Lipschitz generators** (Pardoux–Peng 1990). Let `B`
be a real Brownian motion with continuous paths and `F` its augmented filtration. Let the
generator `g(t, ω, y, z)` be progressive in `(t, ω)` with `E ∫_0^T g(t, y, z)² dt < ∞` for each
`(y, z)`, and Lipschitz in `(y, z)`: `|g(t, y, z) - g(t, y', z')| ≤ μ (|y - y'| + |z - z'|)`.
Then for every `F_T`-measurable square-integrable `ξ` the BSDE `Y_t = ξ + ∫_t^T g(s, Y_s, Z_s) ds -
∫_t^T Z_s dB_s` has a solution `(Y, Z)` in `M²(0, T)` whose `Y` has almost surely continuous paths
on `[0, T]`, and two solutions agree in `M²(0, T)`. This is the case `d = m = 1` of
S. Peng, Proc. ICM 2010, Vol. I, Theorem 1.1 (E. Pardoux and S. Peng, Systems Control Lett. 14
(1990)). -/
public theorem bsde_existsUnique {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBcont : ∀ ω, Continuous fun t ↦ B t ω)
    (hF : IsAugmentedBrownianFiltration P F B) {T : ℝ≥0} {g : ℝ≥0 → Ω → ℝ → ℝ → ℝ}
    (hg_prog : ∀ y z, IsProgressive F fun t ω ↦ g t ω y z)
    (hg_sq : ∀ y z, ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) T, ‖g u.toNNReal ω y z‖ₑ ^ 2) ∂P ≠ ∞)
    {μ : ℝ} (hg_lip : ∀ t ω y y' z z', |g t ω y z - g t ω y' z'| ≤ μ * (|y - y'| + |z - z'|))
    {ξ : Ω → ℝ} (hξm : Measurable[F T] ξ) (hξ : MemLp ξ 2 P) :
    (∃ Y Z : ℝ≥0 → Ω → ℝ, IsBSDESolution P F B T g ξ Y Z ∧
        ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) (Set.Iic T)) ∧
      ∀ Y Z Y' Z' : ℝ≥0 → Ω → ℝ, IsBSDESolution P F B T g ξ Y Z →
        IsBSDESolution P F B T g ξ Y' Z' →
        ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) T, ‖Y u.toNNReal ω - Y' u.toNNReal ω‖ₑ ^ 2 +
          ‖Z u.toNNReal ω - Z' u.toNNReal ω‖ₑ ^ 2) ∂P = 0
    := by
  refine ⟨?_, fun _ _ _ _ h h' ↦ bsde_unique hB hF hg_lip h h'⟩
  obtain ⟨H, Y, Z, h, hc, he⟩ := fixed_drift hB hBcont hF hg_prog (hg_sq 0 0) hg_lip hξm hξ
  refine ⟨Y, Z, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_⟩, hc⟩
  · filter_upwards [h.2.2.2.2.1, Measure.ae_ae_of_ae_prod he] with ω hi e
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg] at hi ⊢
    exact hi.congr e
  · intro t ht
    filter_upwards [h.2.2.2.2.2 t ht, Measure.ae_ae_of_ae_prod he] with ω eq e
    refine eq.trans ?_
    rw [intervalIntegral.integral_of_le (show (t : ℝ) ≤ T from ht),
      intervalIntegral.integral_of_le (show (t : ℝ) ≤ T from ht)]
    exact congrArg (fun v ↦ ξ ω + v - (itoIntegral P F B Z T ω - itoIntegral P F B Z t ω))
      (integral_congr_ae (ae_mono
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_left t.coe_nonneg) le_rfl) e))

end MathlibExt.Probability.BSDEWanted
