/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Prefixes
public import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.LimitClock
import MathlibExt.Probability.Distributions.Gamma
import MathlibExt.Probability.Process.PoissonProcess

/-!
# First jump from a population and nonexplosion

Under `stepLaw L`, the first step from a fixed population gives a successor, an independent
unit exponential clock, and fresh steps. If the first moment of the rates is bounded by
a common `b ≥ 1` at every positive size, the jump times tend to infinity almost surely
from each fixed initial population.
-/

public section

open Filter Topology MeasureTheory Finset
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped NNReal ENNReal

namespace ProbabilityTheory.SizeDependentBranching

variable {L : ℕ → ℕ → ℝ≥0} {A : Finset (List ℕ)}

/-- If `A` is active under `L`, then for any extended nonnegative test `f` on populations, the
holding rate times its integral against `jumpPMF L A` equals the sum of
`f (replace A u j) * L A.card j` over `u ∈ A` and all offspring counts `j`. -/
lemma holdRate_mul_lintegral (h : IsActive L A) (f : Finset (List ℕ) → ℝ≥0∞) :
    ENNReal.ofReal (holdRate L A) * ∫⁻ B, f B ∂(jumpPMF L A).toMeasure =
      ∑ u ∈ A, ∑' j, f (replace A u j) * L A.card j := by
  rw [lintegral_countable', ← ENNReal.tsum_mul_left]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    mul_left_comm (ENNReal.ofReal (holdRate L A)), holdRate_mul_jumpPMF h, Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine sum_congr rfl fun u _ ↦ ?_
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun j ↦ ?_
  simp [mul_ite]

/-- The joint law of the successor, the unscaled waiting clock and the unused driving steps
from a fixed initial population. -/
theorem map_first_step (L : ℕ → ℕ → ℝ≥0) (A : Finset (List ℕ)) :
    (stepLaw L).map (fun ω ↦ ((ω 0).1 A, (ω 0).2, ctmcShift 1 ω)) =
      (jumpPMF L A).toMeasure.prod ((expMeasure 1).prod (stepLaw L)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have he : (stepLaw L).map (fun ω ↦ (ω 0, ctmcShift 1 ω)) =
      (JumpHold.stepMeasure (jumpPMF L)).prod (stepLaw L) := ctmc_map_first_infinitePi _
  have hm : Measurable (fun ω : Steps ↦ (ω 0, ctmcShift 1 ω)) :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun k ↦ measurable_pi_apply (1 + k))
  have hs : (JumpHold.stepMeasure (jumpPMF L)).map (Prod.map (fun x ↦ x A) id) =
      (jumpPMF L A).toMeasure.prod (expMeasure 1) := by
    rw [JumpHold.stepMeasure, ← Measure.map_prod_map _ _ (measurable_pi_apply A) measurable_id,
      Measure.infinitePi_map_eval, Measure.map_id]
  rw [← (measurePreserving_prodAssoc (jumpPMF L A).toMeasure (expMeasure 1) (stepLaw L)).map_eq,
    ← hs, ← Measure.map_id (μ := stepLaw L), Measure.map_prod_map _ _
      ((measurable_pi_apply A).prodMap measurable_id) measurable_id, ← he,
    Measure.map_map (((measurable_pi_apply A).prodMap measurable_id).prodMap measurable_id) hm,
    Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop), Measure.map_id]
  rfl

/-- Fix rates `L` and a population `A`. Let `f B e ω` be extended nonnegative and measurable in
`(e, ω)` for each `B`. Its integral under `stepLaw L` at the first updated population, first
clock, and remaining steps equals the iterated integral under `jumpPMF L A`, the unit
exponential law, and `stepLaw L`. -/
lemma lintegral_first_step (L : ℕ → ℕ → ℝ≥0) (A : Finset (List ℕ))
    {f : Finset (List ℕ) → ℝ → Steps → ℝ≥0∞}
    (hf : ∀ B, Measurable fun p : ℝ × Steps ↦ f B p.1 p.2) :
    ∫⁻ ω, f ((ω 0).1 A) (ω 0).2 (ctmcShift 1 ω) ∂stepLaw L =
      ∫⁻ B, ∫⁻ e, ∫⁻ ω, f B e ω ∂stepLaw L ∂expMeasure 1 ∂(jumpPMF L A).toMeasure := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hm : Measurable (fun p : Finset (List ℕ) × ℝ × Steps ↦ f p.1 p.2.1 p.2.2) :=
    measurable_from_prod_countable_right hf
  have hω : Measurable (fun ω : Steps ↦ ((ω 0).1 A, (ω 0).2, ctmcShift 1 ω)) :=
    ((measurable_pi_apply A).comp (measurable_pi_apply 0).fst).prodMk
      ((measurable_pi_apply 0).snd.prodMk (Measurable.of_eval fun k ↦ measurable_pi_apply (1 + k)))
  rw [← lintegral_map hm hω, map_first_step, lintegral_prod _ hm.aemeasurable]
  exact lintegral_congr fun B ↦ lintegral_prod _ (hf B).aemeasurable

/-- For `q > 0`, `b > 0`, and a unit exponential clock `e`, the discount factor
`exp (−b e / q)` is integrable and has mean `q / (q + b)` by
`integrable_exp_mul_gammaMeasure` and `mgf_gammaMeasure_of_lt` at shape and rate one. -/
lemma integral_discount_clock {q b : ℝ} (hq : 0 < q) (hb : 0 < b) :
    Integrable (fun e : ℝ ↦ Real.exp (-(b * (e / q)))) (expMeasure 1) ∧
      ∫ e, Real.exp (-(b * (e / q))) ∂expMeasure 1 = q / (q + b) := by
  have ht : -(b / q) < 1 := (neg_neg_of_pos (div_pos hb hq)).trans one_pos
  have he (e : ℝ) : -(b * (e / q)) = -(b / q) * e := by ring
  simp only [he, expMeasure]
  refine ⟨integrable_exp_mul_gammaMeasure one_pos one_pos ht, ?_⟩
  change mgf id (gammaMeasure 1 1) (-(b / q)) = _
  rw [mgf_gammaMeasure_of_lt one_pos one_pos ht, Real.rpow_one, sub_neg_eq_add]
  field_simp

private lemma discounted_drift {b : ℝ} (hb : 1 ≤ b)
    (hL : ∀ n, n ≠ 0 → ∑' j : ℕ, (j : ℝ≥0∞) * L n j ≤ ENNReal.ofReal b)
    (A : Finset (List ℕ)) :
    ENNReal.ofReal (holdRate L A) * (∫⁻ B, B.card + 2 ∂(jumpPMF L A).toMeasure) ≤
      ENNReal.ofReal (holdRate L A + b) * (A.card + 1) := by
  have hb' : 1 ≤ ENNReal.ofReal b := by simpa using ENNReal.ofReal_le_ofReal hb
  rw [ENNReal.ofReal_add (holdRate_pos _ _).le (by linarith)]
  by_cases h : IsActive L A
  · rw [holdRate_mul_lintegral h, holdRate_of_isActive h, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_toReal h.2.2]
    calc
      _ ≤ ∑ _u ∈ A, ((A.card + 1 : ℝ≥0∞) * eventRate (L A.card) + ENNReal.ofReal b) := by
        refine sum_le_sum fun u hu ↦ ?_
        refine le_trans ?_ (add_le_add_right (hL _ h.1.card_pos.ne') _)
        rw [eventRate, ← ENNReal.tsum_mul_left, ← tsum_add]
        refine tsum_le_tsum fun j ↦ ?_
        rw [← add_mul]
        apply mul_le_mul_left
        have hc := card_union_le (A.erase u) (children u j)
        rw [card_erase_of_mem hu, card_children] at hc
        have := h.1.card_pos
        unfold replace
        exact_mod_cast (show (A.erase u ∪ children u j).card + 2 ≤ A.card + 1 + j by omega)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_add, add_mul _ (ENNReal.ofReal b) (_ + 1)]
        refine add_le_add (le_of_eq (by ring)) ?_
        rw [mul_comm]
        exact mul_le_mul_right (show (A.card : ℝ≥0∞) ≤ A.card + 1 by simp) _
  · rw [jumpPMF_of_not_isActive h, PMF.toMeasure_pure, lintegral_dirac,
      holdRate_of_not_isActive h, ENNReal.ofReal_one, one_mul, add_mul, one_mul]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal b * (A.card + 1) :=
      one_le_mul_of_one_le_of_one_le hb' (by simp)
    rw [show (2 : ℝ≥0∞) = 1 + 1 by norm_num, ← add_assoc]
    exact add_le_add_right h1 _

private noncomputable def discount (L : ℕ → ℕ → ℝ≥0) (b : ℝ) (A : Finset (List ℕ))
    (i : ℕ) (ω : Steps) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(b * JumpHold.jumpTime (holdRate L) A ω i)))

private lemma measurable_discount (L : ℕ → ℕ → ℝ≥0) (b : ℝ) (A : Finset (List ℕ)) (i : ℕ) :
    Measurable (discount L b A i) :=
  (Real.measurable_exp.comp (measurable_const.mul
    ((measurable_jumpTime L A i).mono (stepPast.le i) le_rfl)).neg).ennreal_ofReal

private lemma discount_sum {b : ℝ} (hb : 1 ≤ b)
    (hL : ∀ n, n ≠ 0 → ∑' j : ℕ, (j : ℝ≥0∞) * L n j ≤ ENNReal.ofReal b)
    (n : ℕ) (A : Finset (List ℕ)) :
    ∫⁻ ω, ∑ i ∈ range n, discount L b A i ω ∂stepLaw L ≤ A.card + 2 := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    let q := holdRate L A
    have hq := holdRate_pos L A
    have hp : 0 < b := by linarith
    let D (e : ℝ) := ENNReal.ofReal (Real.exp (-(b * (e / q))))
    have hm : Measurable D :=
      (Real.measurable_exp.comp
        (measurable_const.mul (measurable_id.div_const q)).neg).ennreal_ofReal
    let F (B : Finset (List ℕ)) (ω : Steps) := ∑ i ∈ range n, discount L b B i ω
    have hf (B) : Measurable (F B) := measurable_fun_sum _ fun i _ ↦ measurable_discount L b B i
    have he (ω : Steps) : ∑ i ∈ range (n + 1), discount L b A i ω =
        D (ω 0).2 * F ((ω 0).1 A) (ctmcShift 1 ω) + 1 := by
      rw [sum_range_succ']
      have h0 : discount L b A 0 ω = 1 := by simp [discount, JumpHold.jumpTime]
      unfold F
      rw [h0, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      rw [discount, JumpHold.jumpTime_succ_eq, mul_add, neg_add, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      rfl
    simp_rw [he]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_first_step L A (f := fun B e ω ↦ D e * F B ω)
        (fun B ↦ (hm.comp measurable_fst).mul ((hf B).comp measurable_snd))]
    simp_rw [lintegral_const_mul _ (hf _), lintegral_mul_const _ hm]
    obtain ⟨hi, heq⟩ := integral_discount_clock hq hp
    have hw : (∫⁻ e, D e ∂expMeasure 1) = ENNReal.ofReal q / ENNReal.ofReal (q + b) := by
      unfold D q
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        heq, ENNReal.ofReal_div_of_pos (add_pos hq hp)]
    rw [hw, lintegral_const_mul _ (measurable_of_countable _),
      show (2 : ℝ≥0∞) = 1 + 1 by norm_num, ← add_assoc]
    apply add_le_add_left
    refine (mul_le_mul_right (lintegral_mono (fun B ↦ ih B)) _).trans ?_
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.div_le_iff' (ENNReal.ofReal_ne_zero_iff.mpr (add_pos hq hp)) ENNReal.ofReal_ne_top]
    exact discounted_drift hb hL A

/-- If `∑' j, j * L n j ≤ b` for every positive size `n` and a fixed `b ≥ 1`, the jump
times from any fixed population `A` tend to infinity almost surely under `stepLaw L`.
The death rates need no uniform bound. -/
theorem ae_tendsto_jumpTime {b : ℝ} (hb : 1 ≤ b)
    (hL : ∀ n, n ≠ 0 → ∑' j : ℕ, (j : ℝ≥0∞) * L n j ≤ ENNReal.ofReal b)
    (A : Finset (List ℕ)) :
    ∀ᵐ ω ∂stepLaw L, Tendsto (JumpHold.jumpTime (holdRate L) A ω) atTop atTop := by
  have hm := measurable_discount L b A
  have he : ∫⁻ ω, ∑' i, discount L b A i ω ∂stepLaw L ≤ A.card + 2 := by
    rw [lintegral_tsum (fun i ↦ (hm i).aemeasurable)]
    apply ENNReal.tsum_le_of_sum_range_le
    intro n
    rw [← lintegral_finsetSum _ (fun i _ ↦ hm i)]
    exact discount_sum hb hL n A
  filter_upwards [ae_lt_top (Measurable.tsum hm) (ne_top_of_le_ne_top (by finiteness) he)]
    with ω hω
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  refine tendsto_atTop.2 fun t ↦ ?_
  filter_upwards [ht.eventually_lt_const (ENNReal.ofReal_pos.mpr (Real.exp_pos (-(b * t))))]
    with n hn
  by_contra! h
  exact (not_le.mpr hn) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left h.le (by linarith)))))

/-- For any rates `L` and initial population `A`, the jump times increase strictly almost surely
under `stepLaw L`. -/
lemma ae_strictMono_jumpTime (L : ℕ → ℕ → ℝ≥0) (A : Finset (List ℕ)) :
    ∀ᵐ ω ∂stepLaw L, StrictMono (JumpHold.jumpTime (holdRate L) A ω) := by
  filter_upwards [PoissonProcess.ae_interarrival_pos (r := 1) one_pos (clock_law L)] with ω hω
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  rw [JumpHold.jumpTime, JumpHold.jumpTime, sum_range_succ]
  exact lt_add_of_pos_right _ (div_pos (hω _) (holdRate_pos _ _))

/-- For any rates `L`, measurable nonnegative time `S`, and predicate `P` on sizes, the event
that `P` holds at every jump index with jump time at most `S` is measurable for the chain
started at `{[]}`, including index zero. -/
lemma measurableSet_through_jumps (L : ℕ → ℕ → ℝ≥0) {S : Steps → ℝ≥0} (hS : Measurable S)
    (P : ℕ → Prop) : MeasurableSet {ω | ∀ i, JumpHold.jumpTime (holdRate L) {[]} ω i ≤ S ω →
      P (ctmcJumpChain {[]} ω i).card} := by
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ ?_
  simp only [imp_iff_not_or, Set.ofPred_or]
  refine (measurableSet_le ((measurable_jumpTime L {[]} i).mono (stepPast.le i) le_rfl)
    hS.coe_nnreal_real).compl.union ?_
  exact ((measurable_chain {[]} i).mono (stepPast.le i) le_rfl)
    (t := {A | P A.card}) MeasurableSet.of_discrete

/-- Suppose the jump times from `{[]}` tend to infinity almost surely under `stepLaw L`.
Under this law, almost surely a size condition holds throughout `[0, S ω]` if and only if
it holds at every jump up to and including `S ω`, counting the initial state as jump zero. -/
theorem ae_through_jumps {S : Steps → ℝ≥0} (P : ℕ → Prop)
    (ht : ∀ᵐ ω ∂stepLaw L, Tendsto (JumpHold.jumpTime (holdRate L) {[]} ω) atTop atTop) :
    {ω | ∀ t ≤ S ω, P (size L ω t)} =ᵐ[stepLaw L]
      {ω | ∀ i, JumpHold.jumpTime (holdRate L) {[]} ω i ≤ S ω →
        P (ctmcJumpChain {[]} ω i).card} := by
  filter_upwards [ht, PoissonProcess.ae_interarrival_pos (r := 1) one_pos (clock_law L),
    ae_strictMono_jumpTime L {[]}] with ω hω hp hm
  have hn (k) := (hp k).le
  constructor
  · intro h i hi
    let t : ℝ≥0 := ⟨_, JumpHold.jumpTime_nonneg (holdRate_pos L) hn {[]} i⟩
    have he : population L ω t = ctmcJumpChain {[]} ω i :=
      JumpHold.path_eq_ctmcJumpChain (holdRate_pos L) hn le_rfl (hm i.lt_succ_self)
    rw [← he]
    exact h t hi
  · intro h t ht
    obtain ⟨i, _, hi, hj⟩ := hω.exists_le_lt_succ (a := 0) (x := (t : ℝ))
      (by simp [JumpHold.jumpTime])
    have he : population L ω t = ctmcJumpChain {[]} ω i :=
      JumpHold.path_eq_ctmcJumpChain (holdRate_pos L) hn hi hj
    change P (population L ω t).card
    rw [he]
    exact h i (hi.trans ht)

namespace IsGeneralizedLogistic

variable {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}

/-- Under `IsGeneralizedLogistic Λ ρ T`, for every `κ` and initial population `A` the jump times
for rates `Λ κ` tend to infinity almost surely under `stepLaw (Λ κ)`. -/
lemma nonexplosion (h : IsGeneralizedLogistic Λ ρ T) (κ : ℕ) (A : Finset (List ℕ)) :
    ∀ᵐ ω ∂stepLaw (Λ κ), Tendsto (JumpHold.jumpTime (holdRate (Λ κ)) A ω) atTop atTop := by
  obtain ⟨C, hC, hΛ⟩ := h.secondMoment
  apply ae_tendsto_jumpTime (b := max 1 C.toReal) (le_max_left _ _)
  intro n hn
  refine le_trans ?_ ((hΛ κ n hn).trans ?_)
  · refine tsum_le_tsum fun i ↦ mul_le_mul_left ?_ _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    exact_mod_cast (show i ≤ i ^ 2 by nlinarith)
  · exact (ENNReal.ofReal_toReal hC).symm.trans_le (ENNReal.ofReal_le_ofReal (le_max_right _ _))

/-- Under `IsGeneralizedLogistic Λ ρ T`, for every initial population `A` the jump times with
intrinsic rates `ρ` tend to infinity almost surely under the intrinsic step law. -/
lemma intrinsic_nonexplosion (h : IsGeneralizedLogistic Λ ρ T) (A : Finset (List ℕ)) :
    ∀ᵐ ω ∂stepLaw (fun _ ↦ ρ),
      Tendsto (JumpHold.jumpTime (holdRate fun _ ↦ ρ) A ω) atTop atTop := by
  let C := ∑' i : ℕ, (i : ℝ≥0∞) * ρ i
  apply ae_tendsto_jumpTime (b := max 1 C.toReal) (le_max_left _ _)
  exact fun _ _ ↦ (ENNReal.ofReal_toReal h.tsum_mul_ne_top).symm.trans_le
    (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end IsGeneralizedLogistic

/-! ## Convergence at a fixed number of jumps -/

private lemma compare_jump {M : ℕ → ℕ → ℝ≥0} (hL : IsActive L A) (hM : IsActive M A)
    {f : Finset (List ℕ) → ℝ≥0∞} (hf : ∀ B, f B ≤ 1) :
    ENNReal.ofReal (holdRate L A) * (∫⁻ B, f B ∂(jumpPMF L A).toMeasure) ≤
      ENNReal.ofReal (holdRate M A) * (∫⁻ B, f B ∂(jumpPMF M A).toMeasure) +
        A.card * ∑' i, ENNReal.ofReal |(L A.card i : ℝ) - M A.card i| := by
  rw [holdRate_mul_lintegral hL, holdRate_mul_lintegral hM, ← nsmul_eq_mul, ← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun u _ ↦ ?_
  rw [← tsum_add]
  refine tsum_le_tsum fun i ↦ ?_
  refine (mul_le_mul_right (coe_le_add_dist (L A.card i) (M A.card i)) _).trans ?_
  rw [mul_add]
  exact add_le_add_right (mul_le_of_le_one_left' (hf _)) _

namespace IsGeneralizedLogistic

variable {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}
variable (h : IsGeneralizedLogistic Λ ρ T)
include h

/-- Under `IsGeneralizedLogistic Λ ρ T`, every nonempty population is active for the
size-independent rates `ρ`. -/
lemma intrinsic_active (ha : A.Nonempty) : IsActive (fun _ ↦ ρ) A :=
  ⟨ha, eventRate_ne_zero h.growthRate_pos, eventRate_ne_top h.tsum_mul_ne_top⟩

private lemma tendsto_holdRate (ha : A.Nonempty) :
    Tendsto (fun κ ↦ holdRate (Λ κ) A) atTop (𝓝 (holdRate (fun _ ↦ ρ) A)) := by
  rw [holdRate_of_isActive (h.intrinsic_active ha)]
  have hr := (ENNReal.tendsto_toReal (eventRate_ne_top h.tsum_mul_ne_top)).comp
    (h.tendsto_eventRate ha.card_pos)
  refine (hr.const_mul (A.card : ℝ)).congr' ?_
  filter_upwards [h.eventually_isActive ha] with κ hκ
  exact (holdRate_of_isActive hκ).symm

private lemma ae_nonempty_jump (ha : A.Nonempty) :
    ∀ᵐ B ∂(jumpPMF (fun _ ↦ ρ) A).toMeasure, B.Nonempty := by
  rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
  refine Set.disjoint_left.mpr fun B hB hempty ↦ ?_
  apply hempty
  rcases eq_or_replace_of_mem_support hB with rfl | ⟨u, _, j, hj, rfl⟩
  · exact ha
  · have hj' : j ≠ 0 := fun e ↦ hj (e.symm ▸ h.deathRate_eq_zero)
    exact ⟨u ++ [0], mem_union.mpr (Or.inr (mem_image.mpr
      ⟨0, mem_range.mpr (Nat.pos_of_ne_zero hj'), rfl⟩))⟩

private lemma tendsto_jump (ha : A.Nonempty) {f : ℕ → Finset (List ℕ) → ℝ≥0∞}
    {g : Finset (List ℕ) → ℝ≥0∞} (hf : ∀ κ B, f κ B ≤ 1)
    (hg : ∀ B : Finset (List ℕ), B.Nonempty → Tendsto (fun κ ↦ f κ B) atTop (𝓝 (g B))) :
    Tendsto (fun κ ↦ ∫⁻ B, f κ B ∂(jumpPMF (Λ κ) A).toMeasure) atTop
      (𝓝 (∫⁻ B, g B ∂(jumpPMF (fun _ ↦ ρ) A).toMeasure)) := by
  let M := fun _ : ℕ ↦ ρ
  have he := h.intrinsic_active ha
  have hd := ENNReal.Tendsto.const_mul (a := (A.card : ℝ≥0∞))
    (h.tendsto_discrepancy ha.card_pos) (Or.inr (ENNReal.natCast_ne_top _))
  rw [mul_zero] at hd
  have hc := tendsto_lintegral_of_dominated_convergence (μ := (jumpPMF M A).toMeasure)
    (F := f) (f := g) (fun _ ↦ 1) (fun _ ↦ measurable_of_countable _)
    (fun κ ↦ ae_of_all _ (hf κ)) (by simp) ((h.ae_nonempty_jump ha).mono hg)
  have hl := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (holdRate M A)) hc
    (Or.inr ENNReal.ofReal_ne_top)
  have h₁ := ENNReal.Tendsto.sub hl hd (Or.inr ENNReal.zero_ne_top)
  have h₂ := hl.add hd
  rw [tsub_zero] at h₁
  rw [add_zero] at h₂
  have hs : Tendsto (fun κ ↦ ENNReal.ofReal (holdRate (Λ κ) A) *
      (∫⁻ B, f κ B ∂(jumpPMF (Λ κ) A).toMeasure)) atTop
      (𝓝 (ENNReal.ofReal (holdRate M A) * ∫⁻ B, g B ∂(jumpPMF M A).toMeasure)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
    · filter_upwards [h.eventually_isActive ha] with κ hκ
      apply tsub_le_iff_right.mpr
      simpa only [abs_sub_comm] using compare_jump he hκ (hf κ)
    · filter_upwards [h.eventually_isActive ha] with κ hκ
      exact compare_jump hκ he (hf κ)
  have h0 (K : ℕ → ℕ → ℝ≥0) := ENNReal.ofReal_ne_zero_iff.mpr (holdRate_pos K A)
  have hdiv := ENNReal.Tendsto.div hs (Or.inr (h0 M)) (ENNReal.tendsto_ofReal
    (h.tendsto_holdRate ha)) (Or.inl ENNReal.ofReal_ne_top)
  have hcanc (K : ℕ → ℕ → ℝ≥0) (x : ℝ≥0∞) :
      ENNReal.ofReal (holdRate K A) * x / ENNReal.ofReal (holdRate K A) = x := by
    rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel (h0 K) ENNReal.ofReal_ne_top,
      one_mul]
  simpa only [hcanc, M] using hdiv

variable {r : ℕ}

private noncomputable def prefixMean (L : ℕ → ℕ → ℝ≥0) (A : Finset (List ℕ)) (n : ℕ)
    (s : Fin r → ℝ) (d : ℝ) (F : Finset (List ℕ) → (Fin r → Finset (List ℕ)) → ℝ≥0∞) :=
  ∫⁻ ω, if d < JumpHold.jumpTime (holdRate L) A ω n then
    F (ctmcJumpChain A ω n) (fun i ↦ JumpHold.stateAt (holdRate L) n A (s i) ω)
    else 0 ∂stepLaw L

private noncomputable def mask (A : Finset (List ℕ)) (s : Fin r → ℝ) (u : ℝ)
    (F : Finset (List ℕ) → (Fin r → Finset (List ℕ)) → ℝ≥0∞) :=
  fun B (X : Fin r → Finset (List ℕ)) ↦ F B (fun i ↦ if s i < u then A else X i)

private noncomputable def afterFirst (L : ℕ → ℕ → ℝ≥0) (A : Finset (List ℕ)) (n : ℕ)
    (s : Fin r → ℝ) (d : ℝ) (F : Finset (List ℕ) → (Fin r → Finset (List ℕ)) → ℝ≥0∞)
    (B : Finset (List ℕ)) (e : ℝ) :=
  let u := e / holdRate L A
  prefixMean L B n (fun i ↦ s i - u) (d - u) (mask A s u F)

omit h in
private lemma prefixMean_succ (L : ℕ → ℕ → ℝ≥0) (A : Finset (List ℕ)) (n : ℕ)
    (s : Fin r → ℝ) (d : ℝ) (F : Finset (List ℕ) → (Fin r → Finset (List ℕ)) → ℝ≥0∞) :
    (∀ B, Measurable (afterFirst L A n s d F B)) ∧
    prefixMean L A (n + 1) s d F =
      ∫⁻ B, ∫⁻ e, afterFirst L A n s d F B e ∂expMeasure 1 ∂(jumpPMF L A).toMeasure := by
  let w (e : ℝ) := e / holdRate L A
  let G (B : Finset (List ℕ)) (e : ℝ) (ω : Steps) :=
    if d - w e < JumpHold.jumpTime (holdRate L) B ω n then
      F (ctmcJumpChain B ω n) (fun i ↦ if s i < w e then A else
        JumpHold.stateAt (holdRate L) n B (s i - w e) ω) else 0
  have hm (B) : Measurable (fun p : ℝ × Steps ↦ G B p.1 p.2) := by
    have hw : Measurable (fun p : ℝ × Steps ↦ w p.1) := measurable_fst.div_const _
    have ht : Measurable (fun p : ℝ × Steps ↦ JumpHold.jumpTime (holdRate L) B p.2 n) :=
      ((measurable_jumpTime L B n).mono (stepPast.le n) le_rfl).comp measurable_snd
    have hx : Measurable (fun p : ℝ × Steps ↦ fun i ↦ if s i < w p.1 then A else
        JumpHold.stateAt (holdRate L) n B (s i - w p.1) p.2) := by
      refine Measurable.of_eval fun i ↦ Measurable.ite (measurableSet_lt measurable_const hw)
        measurable_const ?_
      exact measurable_stateAt L (measurable_const.sub hw) measurable_const
        (fun k _ ↦ (measurable_pi_apply k).comp measurable_snd)
    have hc : Measurable (fun p : ℝ × Steps ↦ ctmcJumpChain B p.2 n) :=
      ((measurable_chain B n).mono (stepPast.le n) le_rfl).comp measurable_snd
    exact Measurable.ite (measurableSet_lt (measurable_const.sub hw) ht)
      ((measurable_of_countable (Function.uncurry F)).comp (hc.prodMk hx)) measurable_const
  refine ⟨fun B ↦ (hm B).lintegral_prod_right', ?_⟩
  refine Eq.trans ?_ (lintegral_first_step L A (f := G) hm)
  refine lintegral_congr fun ω ↦ ?_
  simp only [G, w, JumpHold.jumpTime_succ_eq, JumpHold.ctmcJumpChain_succ_eq,
    JumpHold.stateAt, sub_lt_iff_lt_add']

private lemma tendsto_prefixMean (n : ℕ) (ha : A.Nonempty)
    {s : Fin r → ℝ} {s' : ℕ → Fin r → ℝ} {d : ℝ} {d' : ℕ → ℝ}
    (hs : ∀ i, Tendsto (fun κ ↦ s' κ i) atTop (𝓝 (s i))) (hd : Tendsto d' atTop (𝓝 d))
    (hne : n = 0 → d ≠ 0) (F : Finset (List ℕ) → (Fin r → Finset (List ℕ)) → ℝ≥0∞)
    (hf : ∀ B X, F B X ≤ 1) :
    Tendsto (fun κ ↦ prefixMean (Λ κ) A n (s' κ) (d' κ) F) atTop
      (𝓝 (prefixMean (fun _ ↦ ρ) A n s d F)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : NullSingletonClass (expMeasure 1) := by unfold expMeasure gammaMeasure; infer_instance
  induction n generalizing A s s' d d' F with
  | zero =>
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne (hne rfl) with hlt | hgt
    · filter_upwards [hd.eventually_lt_const hlt] with κ hκ
      simp [prefixMean, JumpHold.jumpTime, hκ, hlt, ctmcJumpChain, JumpHold.stateAt]
    · filter_upwards [hd.eventually_const_lt hgt] with κ hκ
      simp [prefixMean, JumpHold.jumpTime, not_lt.mpr hκ.le, not_lt.mpr hgt.le]
  | succ n ih =>
    let M := fun _ : ℕ ↦ ρ
    have hq := h.tendsto_holdRate ha
    let w (e : ℝ) := e / holdRate M A
    let w' (κ : ℕ) (e : ℝ) := e / holdRate (Λ κ) A
    have hw (e) : Tendsto (fun κ ↦ w' κ e) atTop (𝓝 (w e)) :=
      tendsto_const_nhds.div hq (holdRate_pos _ _).ne'
    have hne' (x : ℝ) : ∀ᵐ e ∂expMeasure 1, x ≠ w e := by
      filter_upwards [Measure.ae_ne (expMeasure 1) (x * holdRate M A)] with e he
      exact fun heq ↦ he ((div_eq_iff (holdRate_pos M A).ne').mp heq.symm)
    have hb (κ B e) : afterFirst (Λ κ) A n (s' κ) (d' κ) F B e ≤ 1 := by
      refine lintegral_le_const (ae_of_all _ fun ω ↦ ?_)
      split_ifs
      · exact hf _ _
      · exact zero_le
    simp_rw [(prefixMean_succ _ _ _ _ _ _).2]
    refine h.tendsto_jump ha (fun κ B ↦ lintegral_le_const (ae_of_all _ (hb κ B))) ?_
    intro B hB
    refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1)
      (fun κ ↦ (prefixMean_succ _ _ _ _ _ _).1 B) (fun κ ↦ ae_of_all _ (hb κ B)) (by simp) ?_
    filter_upwards [hne' d, ae_all_iff.mpr (fun i ↦ hne' (s i))] with e he hes
    have hc : ∀ᶠ κ in atTop, ∀ i, s' κ i < w' κ e ↔ s i < w e := by
      refine eventually_all.mpr fun i ↦ ?_
      rcases lt_or_gt_of_ne (hes i) with hlt | hgt
      · exact ((hs i).eventually_lt (hw e) hlt).mono fun _ hk ↦ iff_of_true hk hlt
      · exact ((hw e).eventually_lt (hs i) hgt).mono fun _ hk ↦ iff_of_false hk.not_gt hgt.not_gt
    have hh := ih hB (fun i ↦ (hs i).sub (hw e)) (hd.sub (hw e))
      (fun _ ↦ sub_ne_zero.mpr he) (mask A s (w e) F) (fun _ _ ↦ hf _ _)
    refine hh.congr' ?_
    filter_upwards [hc] with κ hκ
    have heq : mask A (s' κ) (w' κ e) F = mask A s (w e) F := by
      funext C X
      exact congrArg (F C) (funext fun i ↦ if_congr (hκ i) rfl rfl)
    exact congrArg (prefixMean (Λ κ) B n (fun i ↦ s' κ i - w' κ e) (d' κ - w' κ e)) heq.symm

/-- Assume `IsGeneralizedLogistic Λ ρ T`. For fixed `n > 0` and real `d`, test the
population at jump `n` and the states of the path stopped at jump `n` at finitely many real
times with a function `0 ≤ F ≤ 1`. Set the test to zero unless jump `n` occurs after `d`.
Its expectation under `stepLaw (Λ κ)` converges to that under `stepLaw (fun _ ↦ ρ)`
for the corresponding processes started from `{[]}`. -/
theorem tendsto_prefix {n : ℕ} (hn : 0 < n) (s : Fin r → ℝ) (d : ℝ)
    (F : Finset (List ℕ) → (Fin r → Finset (List ℕ)) → ℝ≥0∞) (hf : ∀ B X, F B X ≤ 1) :
    let I := fun L ↦ ∫⁻ ω, if d < JumpHold.jumpTime (holdRate L) {[]} ω n then
      F (ctmcJumpChain {[]} ω n) (fun i ↦ JumpHold.stateAt (holdRate L) n {[]} (s i) ω)
      else 0 ∂stepLaw L
    Tendsto (fun κ ↦ I (Λ κ)) atTop (𝓝 (I (fun _ ↦ ρ))) :=
  h.tendsto_prefixMean n (Finset.singleton_nonempty []) (s := s) (s' := fun _ ↦ s)
    (fun _ ↦ tendsto_const_nhds) tendsto_const_nhds (fun he ↦ (hn.ne' he).elim) F hf

/-- Under `IsGeneralizedLogistic Λ ρ T`, for every fixed `n > 0`, the probability under
`stepLaw (Λ κ)` that `T κ` precedes jump `n` from `{[]}` tends to zero as `κ` tends
to infinity. No independence between the clock and the sampling time is needed. -/
theorem tendsto_before_jump {n : ℕ} (hn : 0 < n) :
    Tendsto (fun κ ↦ stepLaw (Λ κ)
      {ω | (T κ ω : ℝ) < JumpHold.jumpTime (holdRate (Λ κ)) {[]} ω n}) atTop (𝓝 0) := by
  let M := fun _ : ℕ ↦ ρ
  let tail := fun L (d : ℕ) ↦ stepLaw L {ω | (d : ℝ) < JumpHold.jumpTime (holdRate L) {[]} ω n}
  have he (L) (d : ℕ) : (∫⁻ ω, if (d : ℝ) < JumpHold.jumpTime (holdRate L) {[]} ω n
      then (1 : ℝ≥0∞) else 0 ∂stepLaw L) = tail L d := by
    have hm := (measurable_jumpTime L {[]} n).mono (stepPast.le n) le_rfl
    simpa [Set.indicator, tail] using lintegral_indicator_one (μ := stepLaw L)
      (measurableSet_lt (measurable_const (a := (d : ℝ))) hm)
  have ht : Tendsto (tail M) atTop (𝓝 0) := by
    have hm := (measurable_jumpTime M {[]} n).mono (stepPast.le n) le_rfl
    have hw : Tendsto (fun d : ℕ ↦ ∫⁻ ω, if (d : ℝ) < JumpHold.jumpTime (holdRate M) {[]} ω n
        then (1 : ℝ≥0∞) else 0 ∂stepLaw M) atTop (𝓝 (∫⁻ _ω, (0 : ℝ≥0∞) ∂stepLaw M)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1)
        (fun d ↦ Measurable.ite (measurableSet_lt measurable_const hm) measurable_const
          measurable_const) (fun _ ↦ ae_of_all _ fun _ ↦ by dsimp; split <;> simp) (by simp) ?_
      refine ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
        (JumpHold.jumpTime (holdRate M) {[]} ω n)] with d hd
      exact (ite_eq_right hd.not_gt).symm
    simpa only [he, lintegral_zero] using hw
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  obtain ⟨d, hd⟩ := (ht.eventually_lt_const hε).exists
  have hp : Tendsto (fun κ ↦ tail (Λ κ) d) atTop (𝓝 (tail M d)) := by
    simpa only [he] using h.tendsto_prefix hn (r := 0) (fun _ ↦ 0) d (fun _ _ ↦ 1)
      (fun _ _ ↦ le_rfl)
  have hu := (h.tendsto_atTop d).add hp
  rw [zero_add] at hu
  filter_upwards [hu.eventually_lt_const hd] with κ hκ
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans hκ.le)
  intro ω hω
  by_cases hs : T κ ω ≤ d
  · exact Or.inl hs
  · have hs' : (d : ℝ) < T κ ω := by exact_mod_cast lt_of_not_ge hs
    exact Or.inr (hs'.trans hω)

end IsGeneralizedLogistic

end ProbabilityTheory.SizeDependentBranching
