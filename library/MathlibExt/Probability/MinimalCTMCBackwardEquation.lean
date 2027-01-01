/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MinimalCTMC
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First-jump renewal and the minimal backward equation -/

namespace ProbabilityTheory
namespace BackwardEquation

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

private abbrev Ω (I : Type*) := (ℕ → I) × (ℕ → ℝ≥0∞)
private abbrev J {I : Type*} := @minimalCTMCJumpProbability I
private abbrev H := minimalCTMCHoldingMeasure

variable {I : Type*} [DecidableEq I] [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
variable {Q : I → I → ℝ} {q : I → ℝ≥0} {μ : I → Measure (Ω I)}

private def off (Q : I → I → ℝ) (i k : I) : ℝ := if i = k then 0 else Q i k

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma off_sum (hc : ∀ i, HasSum (fun k : {k : I // k ≠ i} ↦ Q i k) (q i : ℝ))
    (i : I) : HasSum (off Q i) (q i : ℝ) := by
  apply (hasSum_subtype_iff_of_support_subset (s := {k | k ≠ i}) ?_).mp
  · exact (hc i).congr_fun (fun k ↦ by simp [off, k.2.symm])
  · intro k hk e; subst k; exact hk (by simp [off])

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma off_pos (hn : ∀ i k, i ≠ k → 0 ≤ Q i k) (i k : I) : 0 ≤ off Q i k := by
  by_cases h : i = k <;> simp [off, h, hn]

omit [DecidableEq I] [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma jump_row (hn : ∀ i k, i ≠ k → 0 ≤ Q i k)
    (hc : ∀ i, HasSum (fun k : {k : I // k ≠ i} ↦ Q i k) (q i : ℝ)) (i : I) :
    ∑' k, J Q q i k = 1 := by
  classical
  by_cases hz : q i = 0
  · rw [tsum_eq_single i]
    · simp [J, minimalCTMCJumpProbability, hz]
    · intro k hk; simp [J, minimalCTMCJumpProbability, hz, Ne.symm hk]
  · have hp : (0 : ℝ) < q i := by exact_mod_cast (pos_iff_ne_zero.mpr hz)
    have h := (off_sum hc i).div_const (q i : ℝ)
    have eq (k : I) : J Q q i k = ENNReal.ofReal (off Q i k / q i) := by
      by_cases he : i = k
      · subst k; simp [J, minimalCTMCJumpProbability, hz, off]
      · simp [J, minimalCTMCJumpProbability, hz, off, he]
    simp_rw [eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ div_nonneg (off_pos hn i k) hp.le)
        h.summable,
      h.tsum_eq, div_self hp.ne', ENNReal.ofReal_one]

private instance hold_probability (r : ℝ≥0) : IsProbabilityMeasure (H r) := by
  unfold H minimalCTMCHoldingMeasure; split_ifs with h
  · infer_instance
  · have hr : 0 < (r : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr h)
    let := isProbabilityMeasure_expMeasure hr
    exact ⟨by rw [Measure.map_apply ENNReal.measurable_ofReal MeasurableSet.univ]; simp⟩

private def seqSet {n : ℕ} (y : Fin n → I) := {x : ℕ → I | ∀ k : Fin n, x k = y k}
private def clk (n : ℕ) (ω : Ω I) (k : Fin n) := ω.2 k
private def box {n : ℕ} (y : Fin n → I) (B : Fin n → Set ℝ≥0∞) : Set (Ω I) :=
  {ω | ω.1 ∈ seqSet y ∧ ∀ k : Fin n, ω.2 k ∈ B k}

omit [DecidableEq I] in
private lemma meas_seq {n : ℕ} (y : Fin n → I) : MeasurableSet (seqSet y) := by
  change MeasurableSet {x : ℕ → I | ∀ k : Fin n, x k = y k}; simp only [ofPred_forall]
  exact MeasurableSet.iInter fun k ↦ measurableSet_eq_fun (measurable_pi_apply _) measurable_const

omit [DecidableEq I] in
private lemma meas_box {n : ℕ} (y : Fin n → I) (B : Fin n → Set ℝ≥0∞)
    (hb : ∀ k, MeasurableSet (B k)) :
    MeasurableSet (box y B) := by
  classical
  change MeasurableSet ((Prod.fst ⁻¹' seqSet y) ∩ {ω : Ω I | ∀ k : Fin n, ω.2 k ∈ B k})
  apply ((meas_seq y).preimage measurable_fst).inter
  change MeasurableSet {ω : Ω I | ∀ k : Fin n, ω.2 k ∈ B k}; simp only [ofPred_forall]
  exact MeasurableSet.iInter fun k ↦ (hb k).preimage ((measurable_pi_apply _).comp measurable_snd)

private abbrev Input (Q : I → I → ℝ) (q : I → ℝ≥0) (μ : I → Measure (Ω I)) :=
  ∀ i, HasMinimalCTMCInputLaw Q q (⟨Measure.dirac i, inferInstance⟩ : ProbabilityMeasure I) (μ i)

private def wt (Q : I → I → ℝ) (q : I → ℝ≥0) (i : I) {n : ℕ} (y : Fin (n + 1) → I) :=
  (if i = y 0 then 1 else 0 : ℝ≥0∞) * ∏ k : Fin n, J Q q (y k.castSucc) (y k.succ)

private lemma box_mass (hμ : Input Q q μ) (i : I) {n : ℕ} (y : Fin (n + 1) → I)
    (B : Fin (n + 1) → Set ℝ≥0∞) (hb : ∀ k, MeasurableSet (B k)) :
    μ i (box y B) = wt Q q i y * ∏ k, H (q (y k)) (B k) := by
  unfold box
  rw [(hμ i).2.2 _ B hb (seqSet y) (meas_seq y)]
  rw [setLIntegral_congr_fun (g := fun _ ↦ ∏ k, H (q (y k)) (B k)) (meas_seq y)
    (fun x hx ↦ Finset.prod_congr rfl fun k _ ↦ by rw [show x k = y k from hx k]),
    setLIntegral_const, Measure.map_apply measurable_fst (meas_seq y)]
  change _ * μ i {ω | ∀ k : Fin (n + 1), ω.1 k = y k} = _
  rw [(hμ i).2.1 n y]; change _ * ((Measure.dirac i : Measure I) {y 0} * _) = _
  simp only [Measure.dirac_apply' _ (measurableSet_singleton _),
    indicator_apply, mem_singleton_iff, Pi.one_apply, wt]; ring

private def cons (i : I) (p : ℝ≥0∞ × Ω I) : Ω I :=
  ((fun | 0 => i | k + 1 => p.2.1 k), (fun | 0 => p.1 | k + 1 => p.2.2 k))

omit [DecidableEq I] [Countable I] [DiscreteMeasurableSpace I] in
private lemma meas_cons (i : I) : Measurable (cons i) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval; intro k; cases k with
    | zero => exact measurable_const
    | succ k => exact (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  · apply Measurable.of_eval; intro k; cases k with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)

-- Prepend a fresh first holding time to a path started in the successor state. Only
-- equality on the relevant finite prefixes is needed, not a global strong Markov theorem.
private def unfoldLaw (Q : I → I → ℝ) (q : I → ℝ≥0) (μ : I → Measure (Ω I)) (i : I) :=
  Measure.sum fun k ↦ J Q q i k • (((H (q i)).prod (μ k)).map (cons i))

omit [DecidableEq I] [Countable I] [DiscreteMeasurableSpace I] in
private lemma unfold_apply (i : I) {s : Set (Ω I)} (hs : MeasurableSet s) :
    unfoldLaw Q q μ i s = ∑' k, J Q q i k * ((H (q i)).prod (μ k)) (cons i ⁻¹' s) := by
  classical
  simp [unfoldLaw, Measure.sum_apply _ hs, Measure.map_apply (meas_cons i) hs]

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma pre_box (i : I) {n : ℕ} (y : Fin (n + 1) → I) (B : Fin (n + 1) → Set ℝ≥0∞) :
    cons i ⁻¹' box y B = if i = y 0
      then (B 0) ×ˢ box (fun k ↦ y k.succ) (fun k ↦ B k.succ) else ∅ := by
  ext p; simp only [box, seqSet, mem_preimage, mem_ofPred_eq, Fin.forall_fin_succ, cons]
  split_ifs with h <;> simp [h, and_left_comm]

omit [DecidableEq I] in
private lemma unfolded_box (hμ : Input Q q μ) (i : I) {n : ℕ} (y : Fin (n + 2) → I)
    (B : Fin (n + 2) → Set ℝ≥0∞) (hb : ∀ k, MeasurableSet (B k)) :
    unfoldLaw Q q μ i (box y B) = μ i (box y B) := by
  classical
  let (k : I) := (hμ k).1
  rw [unfold_apply i (meas_box y B hb), pre_box, box_mass hμ i y B hb]
  split_ifs with e
  · subst i; simp_rw [Measure.prod_prod, box_mass hμ _ _ _ (fun k ↦ hb k.succ)]
    rw [tsum_eq_single (y 1)]; swap
    · intro k hk; simp [wt, hk]
    simp only [wt, ite_true, one_mul]
    rw [Fin.prod_univ_succ (fun k : Fin (n + 1) ↦ J Q q (y k.castSucc) (y k.succ)),
      Fin.prod_univ_succ (fun k : Fin (n + 2) ↦ H (q (y k)) (B k))]
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.succ_castSucc]; ac_rfl
  · simp [wt, e]

/-! ### Finite prefixes and conditioning at the first jump -/

-- Equal masses on exact state prefixes and holding-time rectangles determine the mass of
-- any measurable test of that prefix. Countability is used to sum over state prefixes.
omit [DecidableEq I] in
private lemma prefix_transfer {m : ℕ} (α β : Measure (Ω I)) [IsFiniteMeasure α]
    (h : ∀ (y : Fin m → I) (B : Fin m → Set ℝ≥0∞), (∀ k, MeasurableSet (B k)) →
      α (box y B) = β (box y B)) (s : (Fin m → I) → Set (Fin m → ℝ≥0∞))
    (hs : ∀ y, MeasurableSet (s y)) :
    α {ω | clk m ω ∈ s (fun k ↦ ω.1 k)} = β {ω | clk m ω ∈ s (fun k ↦ ω.1 k)} := by
  classical
  let P (y : Fin m → I) : Set (Ω I) := Prod.fst ⁻¹' seqSet y
  have hP y : MeasurableSet (P y) := (meas_seq y).preimage measurable_fst
  have hC : Measurable (clk m (I := I)) :=
    Measurable.of_eval fun k ↦ (measurable_pi_apply _).comp measurable_snd
  let M (γ : Measure (Ω I)) (y : Fin m → I) := (γ.restrict (P y)).map (clk m)
  have eq (y : Fin m → I) : M α y = M β y := by
    have rect (B : Fin m → Set ℝ≥0∞) (hb : ∀ k, MeasurableSet (B k)) (γ : Measure (Ω I)) :
        M γ y (univ.pi B) = γ (box y B) := by
      dsimp only [M]
      rw [Measure.map_apply hC (MeasurableSet.univ_pi hb),
        Measure.restrict_apply ((MeasurableSet.univ_pi hb).preimage hC)]
      congr 1; ext ω; simp [P, box, clk, Set.mem_pi, and_comm]
    apply ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi
    · rintro _ ⟨B, hb, rfl⟩
      have hb' := fun k ↦ hb k (mem_univ k)
      rw [rect B hb', rect B hb', h y B hb']
    · have h' := h y (fun _ ↦ univ) (fun _ ↦ MeasurableSet.univ)
      simpa only [← rect _ (fun _ ↦ MeasurableSet.univ), pi_univ] using h'
  let part (y : Fin m → I) := P y ∩ clk m ⁻¹' s y
  have union : {ω : Ω I | clk m ω ∈ s (fun k ↦ ω.1 k)} = ⋃ y, part y := by
    ext ω; constructor
    · intro hω; exact mem_iUnion.mpr ⟨_, ⟨fun _ ↦ rfl, hω⟩⟩
    · intro hω; obtain ⟨y, hy, hh⟩ := mem_iUnion.mp hω
      have ey : (fun k : Fin m ↦ ω.1 k) = y := funext hy
      change clk m ω ∈ s (fun k ↦ ω.1 k); rw [ey]; exact hh
  have dis : Pairwise (Function.onFun Disjoint part) := by
    intro x y hxy; apply Set.disjoint_left.mpr; intro ω hx hy
    exact hxy (funext fun k ↦ (hx.1 k).symm.trans (hy.1 k))
  have hm y : MeasurableSet (part y) := (hP y).inter ((hs y).preimage hC)
  rw [union, measure_iUnion dis hm, measure_iUnion dis hm]; apply tsum_congr; intro y
  have ee := congrArg (fun γ : Measure (Fin m → ℝ≥0∞) ↦ γ (s y)) (eq y)
  simpa only [M, Measure.map_apply hC (hs y), Measure.restrict_apply ((hs y).preimage hC),
    part, inter_comm] using ee

-- The holding interval containing the observation time must have finite index, but its length
-- may be infinite.
-- A path that has already exploded never contributes.
private def hit (n : ℕ) (j : I) (t : ℝ) : Set (Ω I) :=
  {ω | ∃ k < n, ω.1 k = j ∧ minimalCTMCJumpTime ω k ≤ ENNReal.ofReal t ∧
    ENNReal.ofReal t < minimalCTMCJumpTime ω (k + 1)}
private def allHit (j : I) (t : ℝ) : Set (Ω I) := ⋃ n, hit n j t

omit [DecidableEq I] in
private lemma hit_meas (n : ℕ) (j : I) : MeasurableSet {p : ℝ × Ω I | p.2 ∈ hit n j p.1} := by
  change MeasurableSet {p : ℝ × Ω I | ∃ k < n, p.2.1 k = j ∧
    minimalCTMCJumpTime p.2 k ≤ ENNReal.ofReal p.1 ∧
      ENNReal.ofReal p.1 < minimalCTMCJumpTime p.2 (k + 1)}
  simp only [ofPred_exists, ofPred_and]; apply MeasurableSet.iUnion; intro k
  apply MeasurableSet.inter (by by_cases h : k < n <;> simp [h])
  refine (measurableSet_eq_fun (by fun_prop : Measurable (fun p : ℝ × Ω I ↦ p.2.1 k))
    measurable_const).inter ?_
  have hm (u : ℕ) : Measurable (fun p : ℝ × Ω I ↦ minimalCTMCJumpTime p.2 u) := by
    unfold minimalCTMCJumpTime; fun_prop
  exact (measurableSet_le (hm k) (by fun_prop)).inter (measurableSet_lt (by fun_prop) (hm _))

omit [DecidableEq I] in
private lemma all_meas (j : I) : MeasurableSet {p : ℝ × Ω I | p.2 ∈ allHit j p.1} := by
  classical
  simpa only [allHit, mem_iUnion, ofPred_exists] using MeasurableSet.iUnion (fun n ↦ hit_meas n j)

omit [DecidableEq I] in
private lemma hit_transfer (hμ : Input Q q μ) (i j : I) (n : ℕ) (t : ℝ) :
    μ i (hit n j t) = unfoldLaw Q q μ i (hit n j t) := by
  classical
  let := (hμ i).1
  let At (k : ℕ) : Fin (n + 2) := ⟨min k (n + 1), by omega⟩
  let clock (x : Fin (n + 2) → ℝ≥0∞) (k : ℕ) := ∑ l ∈ Finset.range k, x (At l)
  let s (y : Fin (n + 2) → I) := {x | ∃ k < n, y (At k) = j ∧
    clock x k ≤ ENNReal.ofReal t ∧ ENNReal.ofReal t < clock x (k + 1)}
  have hm y : MeasurableSet (s y) := by
    simp only [s, ofPred_exists, ofPred_and]; apply MeasurableSet.iUnion; intro k
    by_cases h : k < n <;> by_cases e : y (At k) = j <;>
      simp only [h, e, ofPred_true, ofPred_false, univ_inter, empty_inter, MeasurableSet.empty]
    exact (measurableSet_le (by dsimp [clock]; fun_prop) measurable_const).inter
      (measurableSet_lt measurable_const (by dsimp [clock]; fun_prop))
  have eq : hit n j t = {ω : Ω I | clk (n + 2) ω ∈ s (fun k ↦ ω.1 k)} := by
    ext ω
    have times (k : ℕ) (hk : k ≤ n + 1) : clock (clk (n + 2) ω) k = minimalCTMCJumpTime ω k := by
      apply Finset.sum_congr rfl; intro l hl; have := Finset.mem_range.mp hl
      simp [At, clk, Nat.min_eq_left (by omega : l ≤ n + 1)]
    change (∃ k < n, _) ↔ ∃ k < n, _
    constructor <;> rintro ⟨k, hk, e, he, hf⟩ <;> refine ⟨k, hk, ?_, ?_, ?_⟩
    all_goals first
      | simpa [At, Nat.min_eq_left (by omega : k ≤ n + 1)] using e
      | simpa only [times k (by omega)] using he
      | simpa only [times (k + 1) (by omega)] using hf
  rw [eq]; exact prefix_transfer _ _ (fun y B hb ↦ (unfolded_box hμ i y B hb).symm) s hm

omit [DecidableEq I] [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma hit_mono (j : I) (t : ℝ) : Monotone (fun n ↦ hit n j t) := by
  intro n m h ω ⟨k, hk, e⟩; exact ⟨k, hk.trans_le h, e⟩

omit [DecidableEq I] in
private lemma all_transfer (hμ : Input Q q μ) (i j : I) (t : ℝ) :
    μ i (allHit j t) = unfoldLaw Q q μ i (allHit j t) := by
  classical
  simp only [allHit, (hit_mono j t).measure_iUnion]
  exact iSup_congr fun n ↦ hit_transfer hμ i j n t

omit [DecidableEq I] [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma jump_mono (ω : Ω I) : Monotone (minimalCTMCJumpTime ω) := by
  apply monotone_nat_of_le_succ; intro n; simp [minimalCTMCJumpTime, Finset.sum_range_succ]

omit [DecidableEq I] [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma all_path (j : I) (t : ℝ) :
    {ω : Ω I | minimalCTMCPath ω t.toNNReal = Sum.inl j} = allHit j t := by
  classical
  ext ω; simp only [mem_ofPred_eq, allHit, mem_iUnion, hit, minimalCTMCPath]; split_ifs with e
  · constructor
    · intro h; exact ⟨Nat.find e + 1, Nat.find e, by omega, Sum.inl.inj h, Nat.find_spec e⟩
    · rintro ⟨_, k, _, hk, hlo, hhi⟩
      have uniq : Nat.find e = k := by
        apply le_antisymm (Nat.find_min' e ⟨hlo, hhi⟩); by_contra! h
        exact ((Nat.find_spec e).2.trans_le ((jump_mono ω) h)).not_ge hlo
      simp [uniq, hk]
  · constructor
    · simp
    · rintro ⟨_, k, _, _, hl, hr⟩; exact (e ⟨k, hl, hr⟩).elim

omit [DecidableEq I] [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma pre_time (i : I) (p : ℝ≥0∞ × Ω I) (k : ℕ) :
    minimalCTMCJumpTime (cons i p) (k + 1) = p.1 + minimalCTMCJumpTime p.2 k := by
  simp only [minimalCTMCJumpTime, Finset.sum_range_succ', cons]; ac_rfl

omit [DecidableEq I] [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma pre_hit (n : ℕ) (i j : I) (t : ℝ) (p : ℝ≥0∞ × Ω I) :
    cons i p ∈ hit (n + 1) j t ↔
      (ENNReal.ofReal t < p.1 ∧ i = j) ∨
        (p.1 ≤ ENNReal.ofReal t ∧ p.2 ∈ hit n j (t - p.1.toReal)) := by
  classical
  by_cases h : p.1 ≤ ENNReal.ofReal t
  · have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    have diff : ENNReal.ofReal (t - p.1.toReal) = ENNReal.ofReal t - p.1 := by
      rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf]
    have split (x : ℝ≥0∞) : p.1 + x ≤ ENNReal.ofReal t ↔ x ≤ ENNReal.ofReal t - p.1 := by
      rw [← tsub_add_cancel_of_le h, add_comm p.1 x, ENNReal.add_le_add_iff_right hf]
      simp [tsub_add_cancel_of_le h]
    simp only [h, not_lt.mpr h, false_and, false_or, true_and, hit, mem_ofPred_eq, diff]
    constructor
    · rintro ⟨k, hk, e, hl, hr⟩; cases k with
      | zero => exact (h.not_gt (by simpa [minimalCTMCJumpTime, cons] using hr)).elim
      | succ k =>
        rw [pre_time] at hl hr
        exact ⟨k, by omega, e, (split _).mp hl,
          lt_of_not_ge (fun hh ↦ hr.not_ge ((split _).mpr hh))⟩
    · rintro ⟨k, hk, e, hl, hr⟩; refine ⟨k + 1, by omega, e, ?_, ?_⟩
      · rw [pre_time]; exact (split _).mpr hl
      · rw [pre_time]; exact lt_of_not_ge (fun hh ↦ hr.not_ge ((split _).mp hh))
  · simp only [h, lt_of_not_ge h, true_and, false_and, or_false]
    constructor
    · rintro ⟨k, _, e, hl, _⟩; cases k with
      | zero => exact e
      | succ k => rw [pre_time] at hl; exact (h ((le_add_right le_rfl).trans hl)).elim
    · intro e
      exact ⟨0, by omega, e, by simp [minimalCTMCJumpTime],
        by simpa [minimalCTMCJumpTime, cons] using lt_of_not_ge h⟩

omit [DecidableEq I] [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma pre_all (i j : I) (t : ℝ) (p : ℝ≥0∞ × Ω I) :
    cons i p ∈ allHit j t ↔ (ENNReal.ofReal t < p.1 ∧ i = j) ∨
      (p.1 ≤ ENNReal.ofReal t ∧ p.2 ∈ allHit j (t - p.1.toReal)) := by
  classical
  simp only [allHit, mem_iUnion]; constructor
  · rintro ⟨n, hn⟩; cases n with
    | zero => obtain ⟨k, hk, _⟩ := hn; omega
    | succ n => exact ((pre_hit n i j t p).mp hn).imp_right fun h ↦ ⟨h.1, n, h.2⟩
  · rintro (hd | ⟨hd, n, ht⟩)
    · exact ⟨1, (pre_hit 0 i j t p).mpr (Or.inl hd)⟩
    · exact ⟨n + 1, (pre_hit n i j t p).mpr (Or.inr ⟨hd, ht⟩)⟩

private def mixture (Q : I → I → ℝ) (q : I → ℝ≥0) (i : I) (x : I → ℝ≥0∞) :=
  ∑' k, J Q q i k * x k

omit [DecidableEq I] [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma mix_le {i : I} (hJ : ∑' k, J Q q i k = 1) {x : I → ℝ≥0∞} (hx : ∀ k, x k ≤ 1) :
    mixture Q q i x ≤ 1 := by
  rw [← hJ]; apply tsum_le_tsum; intro k; exact mul_le_of_le_one_right (by positivity) (hx k)

private def measureAt (μ : I → Measure (Ω I)) (A : ℝ → Set (Ω I)) (i : I) (t : ℝ) := μ i (A t)
omit [DecidableEq I] [Countable I] [DiscreteMeasurableSpace I] in
private lemma meas_at [∀ k, IsProbabilityMeasure (μ k)] {A : ℝ → Set (Ω I)}
    (hA : MeasurableSet {p : ℝ × Ω I | p.2 ∈ A p.1}) (k : I) : Measurable (measureAt μ A k) :=
  measurable_measure_prodMk_left hA

omit [DiscreteMeasurableSpace I] in
/-- Split the path law into the no-jump event and the law after the first jump. The same
calculation applies when only a bounded number of completed jumps is allowed. -/
private lemma first_jump [∀ k, IsProbabilityMeasure (μ k)] (i j : I)
    (hJ : ∑' k, J Q q i k = 1) (t : ℝ) {A : Set (Ω I)} {B : ℝ → Set (Ω I)}
    (ha : MeasurableSet A) (hb : MeasurableSet {p : ℝ × Ω I | p.2 ∈ B p.1})
    (hLaw : μ i A = unfoldLaw Q q μ i A)
    (hSplit : ∀ p, cons i p ∈ A ↔ (ENNReal.ofReal t < p.1 ∧ i = j) ∨
      (p.1 ≤ ENNReal.ofReal t ∧ p.2 ∈ B (t - p.1.toReal))) :
    μ i A = (if i = j then H (q i) (Ioi (ENNReal.ofReal t)) else 0) +
      ∫⁻ h in Iic (ENNReal.ofReal t), mixture Q q i (fun k ↦ μ k (B (t - h.toReal))) ∂H (q i) := by
  let u := ENNReal.ofReal t
  let b k (h : ℝ≥0∞) := μ k (B (t - h.toReal))
  have mb (k : I) : Measurable (b k) :=
    (meas_at hb k).comp (measurable_const.sub ENNReal.measurable_toReal)
  let c := if i = j then H (q i) (Ioi u) else 0
  have split (k : I) : ((H (q i)).prod (μ k)) (cons i ⁻¹' A) =
      c + ∫⁻ h in Iic u, b k h ∂H (q i) := by
    rw [Measure.prod_apply ((meas_cons i) ha)]
    let f := (Ioi u).indicator (fun _ : ℝ≥0∞ ↦ if i = j then (1 : ℝ≥0∞) else 0)
    let g := (Iic u).indicator (b k)
    have point (h : ℝ≥0∞) : μ k (Prod.mk h ⁻¹' (cons i ⁻¹' A)) = f h + g h := by
      by_cases hlt : u < h
      · have se : Prod.mk h ⁻¹' (cons i ⁻¹' A) = if i = j then univ else ∅ := by
          ext ω; change cons i (h, ω) ∈ A ↔ _; rw [hSplit]; split_ifs <;> simp_all [u]
        rw [se]; split_ifs <;> simp_all [f, g, mem_Ioi, mem_Iic, not_le.mpr hlt]
      · have se : Prod.mk h ⁻¹' (cons i ⁻¹' A) = B (t - h.toReal) := by
          ext ω
          change cons i (h, ω) ∈ A ↔ _
          rw [hSplit]
          change (u < h ∧ i = j ∨ h ≤ u ∧ _ ) ↔ _
          simp [hlt, le_of_not_gt hlt]
        rw [se]; simp [f, g, b, mem_Ioi, mem_Iic, hlt, le_of_not_gt hlt]
    simp_rw [point]; rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioi),
      lintegral_indicator measurableSet_Ioi, lintegral_indicator measurableSet_Iic,
      setLIntegral_const]
    dsimp only [c]; split_ifs <;> simp
  rw [hLaw, unfold_apply i ha]
  simp_rw [split, mul_add]
  rw [tsum_add, ENNReal.tsum_mul_right, hJ, one_mul]
  congr 1
  simp only [mixture, ← lintegral_const_mul'' _ (mb _).aemeasurable]
  exact (lintegral_tsum (f := fun k h ↦ J Q q i k * b k h)
    (fun k ↦ (measurable_const.mul (mb k)).aemeasurable)).symm

/-! ### The exponential holding-time integral -/

private lemma hold_survival (r : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    (H r).real (Ioi (ENNReal.ofReal t)) = Real.exp (-(r * t)) := by
  by_cases hz : r = 0
  · subst r; simp [H, minimalCTMCHoldingMeasure, Measure.real, ENNReal.ofReal_lt_top]
  · have hr : 0 < (r : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hz
    let := isProbabilityMeasure_expMeasure hr
    have eq : ENNReal.ofReal ⁻¹' Ioi (ENNReal.ofReal t) = Ioi t := by
      ext x; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht
    rw [Measure.real, H, minimalCTMCHoldingMeasure, ite_eq_right hz,
      Measure.map_apply ENNReal.measurable_ofReal measurableSet_Ioi, eq]
    change (expMeasure r).real (Ioi t) = _
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
      cdf_expMeasure_eq hr, ite_eq_left ht]
    ring

private lemma hold_integral (r : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (b : ℝ → ℝ≥0∞) (mb : Measurable b)
    (bounded : ∀ u, b u ≤ 1) :
    (∫⁻ h in Iic (ENNReal.ofReal t), b (t - h.toReal) ∂H r).toReal =
      Real.exp (-(r * t)) * ∫ u in 0..t, Real.exp (r * u) * (r : ℝ) * (b u).toReal := by
  by_cases hz : r = 0
  · subst r
    have z : (Measure.dirac (∞ : ℝ≥0∞)).restrict (Iic (ENNReal.ofReal t)) = 0 := by
      apply Measure.restrict_eq_zero.mpr; simp [Measure.dirac_apply' _ measurableSet_Iic]
    simp [H, minimalCTMCHoldingMeasure, z]
  have hr : 0 < (r : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hz
  have measG : Measurable ((Iic (ENNReal.ofReal t)).indicator (fun h : ℝ≥0∞ ↦ b (t - h.toReal))) :=
    (mb.comp (measurable_const.sub ENNReal.measurable_toReal)).indicator measurableSet_Iic
  have F (x : ℝ) : exponentialPDF r x *
      (Iic (ENNReal.ofReal t)).indicator (fun h : ℝ≥0∞ ↦ b (t - h.toReal))
        (ENNReal.ofReal x) =
      (Icc 0 t).indicator (fun x ↦ ENNReal.ofReal
        ((r : ℝ) * Real.exp (-(r * x))) * b (t - x)) x := by
    by_cases hx : 0 ≤ x
    · rw [exponentialPDF_of_nonneg hx]
      by_cases hxt : x ≤ t <;> simp [hx, hxt, ENNReal.ofReal_le_ofReal_iff ht]
    · simp [exponentialPDF_of_neg (lt_of_not_ge hx), hx]
  rw [H, minimalCTMCHoldingMeasure, ite_eq_right hz, ← lintegral_indicator measurableSet_Iic,
    lintegral_map measG ENNReal.measurable_ofReal]
  change (∫⁻ x, _ ∂volume.withDensity (exponentialPDF r)).toReal = _
  rw [lintegral_withDensity_eq_lintegral_mul volume (f := exponentialPDF r)
    (ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal _))
    (show Measurable (fun x : ℝ ↦ (Iic (ENNReal.ofReal t)).indicator
      (fun h : ℝ≥0∞ ↦ b (t - h.toReal)) (ENNReal.ofReal x))
      from measG.comp ENNReal.measurable_ofReal)]
  simp only [Pi.mul_apply, F, lintegral_indicator measurableSet_Icc]
  rw [← integral_toReal (by fun_prop)
    (ae_of_all _ (fun x ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((bounded _).trans_lt ENNReal.one_lt_top)))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_nonneg _))]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    ← intervalIntegral.integral_const_mul]
  let F' := fun u : ℝ ↦ Real.exp (-(r * t)) * (Real.exp (r * u) * (r : ℝ) * (b u).toReal)
  have reflect := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) F' t
  simp only [sub_self, sub_zero] at reflect
  change _ = ∫ u in 0..t, F' u; rw [← reflect]; apply intervalIntegral.integral_congr; intro x _
  dsimp [F']; rw [show (-(r * t) : ℝ) = -(r * x) - r * (t - x) by ring, Real.exp_sub]; field_simp

-- `none` allows any finite jump index; `some n` stops before the nth jump.
private def event (n : Option ℕ) (j : I) (t : ℝ) : Set (Ω I) :=
  match n with | none => allHit j t | some m => hit m j t
private def entry (μ : I → Measure (Ω I)) (n : Option ℕ) (i j : I) (t : ℝ) : ℝ :=
  (μ i).real (event n j t)
omit [DecidableEq I] in
private lemma evt_meas (n : Option ℕ) (j : I) :
    MeasurableSet {p : ℝ × Ω I | p.2 ∈ event n j p.1} := by
  classical
  cases n with | none => exact all_meas j | some m => exact hit_meas m j
omit [DecidableEq I] [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma event_clip (n : Option ℕ) (j : I) (t : ℝ) : event n j (max t 0) = event n j t := by
  have h : ENNReal.ofReal (max t 0) = ENNReal.ofReal t := by
    rcases le_total 0 t with ht | ht <;> simp [ht]
  cases n <;> simp [event, allHit, hit, h]

private def delta (i j : I) : ℝ := if i = j then 1 else 0
private def gain (Q : I → I → ℝ) (x : I → ℝ) (i : I) : ℝ := ∑' k, off Q i k * x k
private def flow (a d : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  Real.exp (-(a * t)) * (d + ∫ u in 0..t, Real.exp (a * u) * g u)

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma jump_rate (hn : ∀ i k, i ≠ k → 0 ≤ Q i k)
    (hc : ∀ i, HasSum (fun k : {k : I // k ≠ i} ↦ Q i k) (q i : ℝ)) (i k : I) :
    (q i : ℝ) * (J Q q i k).toReal = off Q i k := by
  by_cases hz : q i = 0
  · have h := (off_sum hc i).summable.le_tsum k (fun l _ ↦ off_pos hn i l)
    rw [(off_sum hc i).tsum_eq, hz, NNReal.coe_zero] at h
    simpa [hz] using le_antisymm (off_pos hn i k) h
  · by_cases e : i = k
    · subst k; simp [J, minimalCTMCJumpProbability, off, hz]
    · have hp : (0 : ℝ) < q i := by exact_mod_cast pos_iff_ne_zero.mpr hz
      simp [J, minimalCTMCJumpProbability, off, hz, e,
        ENNReal.toReal_ofReal (div_nonneg (hn _ _ e) hp.le)]
      field_simp

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma gain_mix (hn : ∀ i k, i ≠ k → 0 ≤ Q i k)
    (hc : ∀ i, HasSum (fun k : {k : I // k ≠ i} ↦ Q i k) (q i : ℝ)) (i : I)
    (b : I → ℝ≥0∞) (hb : ∀ k, b k ≤ 1) :
    (q i : ℝ) * (mixture Q q i b).toReal =
      gain Q (fun k ↦ (b k).toReal) i := by
  have hJ := jump_row hn hc i
  have finite (k : I) : J Q q i k ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hJ ▸ le_tsum (J Q q i) k)
  rw [mixture, ENNReal.tsum_toReal_eq (fun k ↦ ENNReal.mul_ne_top (finite k)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hb k))),
    ← tsum_mul_left]
  apply tsum_congr; intro k; rw [ENNReal.toReal_mul, ← mul_assoc, jump_rate hn hc]

private lemma renewal (hμ : Input Q q μ) (hn : ∀ i k, i ≠ k → 0 ≤ Q i k)
    (hc : ∀ i, HasSum (fun k : {k : I // k ≠ i} ↦ Q i k) (q i : ℝ))
    (n : Option ℕ) (i j : I) (t : ℝ) (ht : 0 ≤ t) :
    entry μ (n.map Nat.succ) i j t =
      flow (q i) (delta i j) (fun u ↦ gain Q (fun k ↦ entry μ n k j u) i) t := by
  let (k : I) := (hμ k).1
  let A := event (n.map Nat.succ) j t
  let B := event n j
  have hA : MeasurableSet A :=
    (evt_meas (n.map Nat.succ) j).preimage (measurable_const.prodMk measurable_id)
  have hB : MeasurableSet {p : ℝ × Ω I | p.2 ∈ B p.1} := evt_meas n j
  have law : μ i A = unfoldLaw Q q μ i A := by
    cases n with
    | none => exact all_transfer hμ i j t
    | some k => exact hit_transfer hμ i j _ t
  have split p : cons i p ∈ A ↔
      (ENNReal.ofReal t < p.1 ∧ i = j) ∨ (p.1 ≤ ENNReal.ofReal t ∧ p.2 ∈ B (t - p.1.toReal)) := by
    cases n <;> first | exact pre_all i j t p | exact pre_hit _ i j t p
  let z u := mixture Q q i (fun k ↦ μ k (B u))
  have mz : Measurable z := Measurable.tsum fun k ↦ measurable_const.mul (meas_at hB k)
  have bz u : z u ≤ 1 := mix_le (jump_row hn hc i) (fun k ↦ prob_le_one)
  have e := first_jump i j (jump_row hn hc i) t hA hB law split
  have ec : (if i = j then H (q i) (Ioi (ENNReal.ofReal t)) else 0).toReal =
      Real.exp (-(q i * t)) * delta i j := by
    by_cases he : i = j
    · rw [ite_eq_left he]
      simpa only [delta, ite_eq_left he, mul_one, Measure.real]
        using hold_survival (q i) ht
    · simp [he, delta]
  have finite : ∫⁻ h in Iic (ENNReal.ofReal t), z (t - h.toReal) ∂H (q i) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := (1 : ℝ≥0∞)) ENNReal.one_ne_top
    calc _ ≤ ∫⁻ _ in Iic (ENNReal.ofReal t), (1 : ℝ≥0∞) ∂H (q i) := lintegral_mono (fun _ ↦ bz _)
         _ ≤ 1 := by simp [prob_le_one]
  have f := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add (by split_ifs <;> simp) finite, ec, hold_integral (q i) ht z mz bz] at f
  change (μ i A).toReal = _
  rw [f, flow, mul_add]; congr 2; apply intervalIntegral.integral_congr; intro u _
  dsimp only [z]; rw [mul_assoc]; congr 1
  exact gain_mix hn hc i _ (fun _ ↦ prob_le_one)

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma gain_summable (hn : ∀ i k, i ≠ k → 0 ≤ Q i k)
    (hc : ∀ i, HasSum (fun k : {k : I // k ≠ i} ↦ Q i k) (q i : ℝ))
    (i : I) {x : I → ℝ} (hx : ∀ k, x k ∈ Icc (0 : ℝ) 1) :
    Summable (fun k ↦ off Q i k * x k) :=
  Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (off_pos hn i k) (hx k).1)
    (fun k ↦ mul_le_of_le_one_right (off_pos hn i k) (hx k).2) (off_sum hc i).summable

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma gain_bounds (hn : ∀ i k, i ≠ k → 0 ≤ Q i k)
    (hc : ∀ i, HasSum (fun k : {k : I // k ≠ i} ↦ Q i k) (q i : ℝ))
    (i : I) {x : I → ℝ} (hx : ∀ k, x k ∈ Icc (0 : ℝ) 1) : gain Q x i ∈ Icc 0 (q i : ℝ) := by
  refine ⟨tsum_nonneg (fun k ↦ mul_nonneg (off_pos hn i k) (hx k).1), ?_⟩
  rw [← (off_sum hc i).tsum_eq]; exact (gain_summable hn hc i hx).tsum_le_tsum
    (fun k ↦ mul_le_of_le_one_right (off_pos hn i k) (hx k).2) (off_sum hc i).summable

omit [DecidableEq I] [Countable I] [DiscreteMeasurableSpace I] in
private lemma entry_bounds [∀ k, IsProbabilityMeasure (μ k)] (n : Option ℕ) (i j : I) (t : ℝ) :
    entry μ n i j t ∈ Icc 0 1 := ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
private lemma flow_cont (a d : ℝ) {g : ℝ → ℝ} (hm : Measurable g) (hg : ∀ t, g t ∈ Icc 0 a) :
    Continuous (flow a d g) := by
  apply Continuous.mul (by fun_prop)
  apply continuous_const.add (intervalIntegral.continuous_primitive _ 0)
  intro s t
  apply (show Continuous (fun u : ℝ ↦ Real.exp (a * u) * a)
    by fun_prop).continuousOn.intervalIntegrable.mono_fun
    ((by fun_prop : Measurable (fun u : ℝ ↦ Real.exp (a * u) * g u)).aestronglyMeasurable)
  filter_upwards with u
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg u).1,
    abs_of_nonneg ((hg u).1.trans (hg u).2)]
  exact mul_le_mul_of_nonneg_left (hg u).2 (abs_nonneg _)

-- First obtain continuity from the integral of a locally bounded measurable function.
-- Only then take the row sum of continuous entries and differentiate the renewal equation.
omit [DecidableEq I] in
private lemma entry_cont (hμ : Input Q q μ) (hn : ∀ i k, i ≠ k → 0 ≤ Q i k)
    (hc : ∀ i, HasSum (fun k : {k : I // k ≠ i} ↦ Q i k) (q i : ℝ))
    (n : Option ℕ) (i j : I) : Continuous (entry μ n i j) := by
  classical
  let (k : I) := (hμ k).1
  have each (m : Option ℕ) : Continuous (entry μ (m.map Nat.succ) i j) := by
    let g u := gain Q (fun k ↦ entry μ m k j u) i
    have me (k : I) : Measurable (entry μ m k j) :=
      ENNReal.measurable_toReal.comp (meas_at (evt_meas m j) k)
    have mg : Measurable g := Measurable.tsum fun k ↦ measurable_const.mul (me k)
    have cf := flow_cont (q i : ℝ) (delta i j) mg
      (fun u ↦ gain_bounds hn hc i fun k ↦ entry_bounds m k j u)
    apply (cf.comp (f := fun t : ℝ ↦ max t 0) (continuous_id.max continuous_const)).congr
    intro t
    have eq := (renewal hμ hn hc m i j (max t 0) (le_max_right ..)).symm
    simpa [Function.comp_def, g, entry, event_clip] using eq
  cases n with
  | none => exact each none
  | some n => cases n with
    | zero =>
      change Continuous (fun t ↦ (μ i).real (hit 0 j t))
      simp [hit, Measure.real, continuous_const]
    | succ n => exact each (some n)

private lemma gain_cont (hμ : Input Q q μ) (hn : ∀ i k, i ≠ k → 0 ≤ Q i k)
    (hc : ∀ i, HasSum (fun k : {k : I // k ≠ i} ↦ Q i k) (q i : ℝ))
    (n : Option ℕ) (i j : I) : Continuous fun t ↦ gain Q (fun k ↦ entry μ n k j t) i := by
  let (k : I) := (hμ k).1
  apply continuous_tsum (fun k ↦ continuous_const.mul (entry_cont hμ hn hc n k j))
    (off_sum hc i).summable
  intro k t; change ‖off Q i k * entry μ n k j t‖ ≤ off Q i k
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (off_pos hn i k) (entry_bounds (μ := μ) n k j t).1)]
  exact mul_le_of_le_one_right (off_pos hn i k) (entry_bounds (μ := μ) n k j t).2

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma row_split (hd : ∀ i, (q i : ℝ) = -Q i i) (i : I) (x : I → ℝ) (k : I) :
    Q i k * x k = off Q i k * x k - (if k = i then (q i : ℝ) * x i else 0) := by
  by_cases hk : i = k
  · subst k; simp [off, hd]
  · simp [off, hk, Ne.symm hk]

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma row_hasSum (hd : ∀ i, (q i : ℝ) = -Q i i) (i : I) (x : I → ℝ)
    (h : Summable (fun k ↦ off Q i k * x k)) :
    HasSum (fun k ↦ Q i k * x k) (gain Q x i - q i * x i) := by
  simpa only [gain, row_split hd i x] using h.hasSum.sub (hasSum_ite_eq i (q i * x i))

omit [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
private lemma off_summable_of_row (hd : ∀ i, (q i : ℝ) = -Q i i) (i : I) (x : I → ℝ)
    (h : Summable (fun k ↦ Q i k * x k)) : Summable (fun k ↦ off Q i k * x k) := by
  apply (h.add (hasSum_ite_eq i ((q i : ℝ) * x i)).summable).congr; intro k
  simp only [row_split hd i x, sub_add_cancel]

private lemma flow_deriv {a d : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (flow a d g) (g t - a * flow a d g t) t := by
  have hm : Continuous fun x ↦ Real.exp (a * x) * g x := by fun_prop
  have hI := intervalIntegral.integral_hasDerivAt_right (hm.intervalIntegrable 0 t)
    (hm.stronglyMeasurableAtFilter volume _) hm.continuousAt
  have hE := (((hasDerivAt_id t).const_mul a).neg).exp
  have hh := hE.mul (hI.const_add d)
  change HasDerivAt (flow a d g) _ t at hh
  convert hh using 1
  dsimp [flow]; rw [Real.exp_neg]; field_simp; ring

private lemma entry_zero (hμ : Input Q q μ) (hn : ∀ i k, i ≠ k → 0 ≤ Q i k)
    (hc : ∀ i, HasSum (fun k : {k : I // k ≠ i} ↦ Q i k) (q i : ℝ))
    (m : Option ℕ) (i j : I) : entry μ (m.map Nat.succ) i j 0 = delta i j := by
  rw [renewal hμ hn hc m i j 0 le_rfl]; simp [flow]

private lemma entry_deriv (hμ : Input Q q μ) (hn : ∀ i k, i ≠ k → 0 ≤ Q i k)
    (hc : ∀ i, HasSum (fun k : {k : I // k ≠ i} ↦ Q i k) (q i : ℝ))
    (m : Option ℕ) (i j : I) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (entry μ (m.map Nat.succ) i j)
      (gain Q (fun k ↦ entry μ m k j t) i - q i * entry μ (m.map Nat.succ) i j t) (Ici 0) t := by
  have e := renewal hμ hn hc m i j
  have H := (flow_deriv (a := (q i : ℝ)) (d := delta i j)
    (gain_cont hμ hn hc m i j) t).hasDerivWithinAt (s := Ici 0)
  rw [← e t ht] at H; exact H.congr (fun _ h ↦ e _ h) (e _ ht)

/-! ### Comparison with an arbitrary nonnegative solution -/

-- After multiplying the difference by the integrating factor, its derivative is a sum
-- of nonnegative off-diagonal rate terms. This comparison only needs pointwise convergence
-- of the competitor’s rate series, not local uniform convergence or boundedness.
private lemma lower_bound (hμ : Input Q q μ) (hn : ∀ i k, i ≠ k → 0 ≤ Q i k)
    (hd : ∀ i, (q i : ℝ) = -Q i i)
    (hc : ∀ i, HasSum (fun k : {k : I // k ≠ i} ↦ Q i k) (q i : ℝ))
    (r : I → I → ℝ → ℝ) (hr : ∀ i j t, 0 ≤ t → 0 ≤ r i j t)
    (h0 : ∀ i j, r i j 0 = delta i j)
    (hs : ∀ i j t, 0 ≤ t → Summable (fun k ↦ Q i k * r k j t))
    (hD : ∀ i j t, 0 ≤ t → HasDerivWithinAt (r i j) (∑' k, Q i k * r k j t) (Ici 0) t) :
    ∀ i j t, 0 ≤ t → entry μ none i j t ≤ r i j t := by
  let (i : I) := (hμ i).1
  have cutoff (n : ℕ) : ∀ i j t, 0 ≤ t → entry μ (some n) i j t ≤ r i j t := by
    induction n with
    | zero => intro i j t ht; simpa [entry, event, hit, Measure.real] using hr i j t ht
    | succ n ih =>
      intro i j t ht
      let v := entry μ (some (n + 1)) i j
      let D u := Real.exp ((q i : ℝ) * u) * (r i j u - v u)
      have cont : ContinuousOn D (Ici 0) := by
        exact (by fun_prop : Continuous (fun u : ℝ ↦ Real.exp ((q i : ℝ) * u))).continuousOn.mul
          ((show ContinuousOn (r i j) (Ici 0) from fun u hu ↦ (hD i j u hu).continuousWithinAt).sub
            (entry_cont hμ hn hc _ i j).continuousOn)
      let rate u := gain Q (fun k ↦ r k j u) i - gain Q (fun k ↦ entry μ (some n) k j u) i
      have mono : MonotoneOn D (Ici 0) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg
          (f' := fun u ↦ Real.exp ((q i : ℝ) * u) * rate u)
          (convex_Ici _) cont
        · intro u hu; have hu' := interior_subset hu
          have hrow := row_hasSum hd i (fun k ↦ r k j u) (off_summable_of_row hd i _ (hs i j u hu'))
          have hr' := hD i j u hu'; rw [hrow.tsum_eq] at hr'
          have hv := entry_deriv hμ hn hc (some n) i j hu'
          have E := ((hasDerivAt_id u).const_mul (q i : ℝ)).exp
          have HH := E.hasDerivWithinAt.mul (hr'.sub hv)
          change HasDerivWithinAt D _ (Ici 0) u at HH
          convert HH.mono interior_subset using 1
          dsimp [rate, v]; ring
        · intro u hu; have hu' := interior_subset hu
          apply mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr _)
          exact (gain_summable hn hc i (fun k ↦ entry_bounds (μ := μ) (some n) k j u)).tsum_le_tsum
            (fun k ↦ mul_le_mul_of_nonneg_left (ih k j u hu') (off_pos hn i k))
            (off_summable_of_row hd i _ (hs i j u hu'))
      have z : v 0 = delta i j := entry_zero hμ hn hc (some n) i j
      have start : D 0 = 0 := by simp [D, h0, z]
      have h := mono (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
      rw [start] at h
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (Real.exp_pos _))
  intro i j t ht
  have lim := (ENNReal.tendsto_toReal (measure_ne_top (μ i) (allHit j t))).comp
    (tendsto_measure_iUnion_atTop (μ := μ i) (hit_mono j t))
  exact le_of_tendsto lim (Eventually.of_forall (fun n ↦ cutoff n i j t ht))

end
end BackwardEquation

open MeasureTheory Set BackwardEquation
open scoped ENNReal NNReal

/-- **Minimal backward equation for a countable CTMC.**

The transition entries of the minimal chain for a stable conservative rate matrix on a
nonempty countable discrete state space solve the backward equation and are the least
nonnegative solution with initial matrix the identity. Stability is per state, encoded by the
finite exit rates `q i`; neither a uniform rate bound nor non-explosion is assumed.

The measures `μ i` have the minimal jump-and-holding-time input law started at `i`, and `p`
records real probabilities of the original states, excluding the cemetery state. Real time is
converted with `Real.toNNReal`; all claims concern nonnegative times. At positive times the
derivative is ordinary, and at zero it is within `Ici 0`. Every rate series in the backward
equation converges. Competing families need only be nonnegative solutions: no stochasticity,
boundedness, or local bound on their infinite rate sums is required. The original nonempty-state
assumption is retained; the proof is entrywise and does not need to choose a default state.

Source: J. R. Norris, *Markov Chains* (1997),
[§2.8, Theorems 2.8.3–2.8.4](https://www.statslab.cam.ac.uk/~jrn10/Markov/s28.pdf),
pp. 85–87. The first-jump identity is equation (2.1), and (2.4) records the finite-jump
approximation. The assertion here is the backward equation and entrywise minimality, not
existence of an input law or the full semigroup characterization. -/
public theorem minimalCTMC_backwardEquation_and_minimal {I : Type*}
    [Nonempty I] [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (Q : I → I → ℝ) (q : I → ℝ≥0)
    (h_nonneg : ∀ i j, i ≠ j → 0 ≤ Q i j)
    (h_diagonal : ∀ i, (q i : ℝ) = -Q i i)
    (h_conservative : ∀ i, HasSum (fun j : {j : I // j ≠ i} => Q i j) (q i : ℝ))
    (μ : I → Measure ((ℕ → I) × (ℕ → ℝ≥0∞)))
    (h_input : ∀ i, HasMinimalCTMCInputLaw Q q
      (⟨Measure.dirac i, inferInstance⟩ : ProbabilityMeasure I) (μ i)) :
    let p : I → I → ℝ → ℝ := fun i j t =>
      (μ i).real {ω | minimalCTMCPath ω t.toNNReal = Sum.inl j}
    (∀ i, p i i 0 = 1) ∧
    (∀ i j, i ≠ j → p i j 0 = 0) ∧
    (∀ i j t, 0 ≤ t → 0 ≤ p i j t) ∧
    (∀ i j t, 0 ≤ t → Summable (fun k => Q i k * p k j t)) ∧
    (∀ i j t, 0 < t → HasDerivAt (p i j) (∑' k, Q i k * p k j t) t) ∧
    (∀ i j, HasDerivWithinAt (p i j) (∑' k, Q i k * p k j 0) (Ici 0) 0) ∧
    ∀ (r : I → I → ℝ → ℝ)
      (h_r_nonneg : ∀ i j t, 0 ≤ t → 0 ≤ r i j t)
      (h_r_initial : (∀ i, r i i 0 = 1) ∧ ∀ i j, i ≠ j → r i j 0 = 0)
      (h_r_summable : ∀ i j t, 0 ≤ t → Summable (fun k => Q i k * r k j t))
      (h_r_deriv : ∀ i j t, 0 < t →
        HasDerivAt (r i j) (∑' k, Q i k * r k j t) t)
      (h_r_deriv_zero : ∀ i j,
        HasDerivWithinAt (r i j) (∑' k, Q i k * r k j 0) (Ici 0) 0),
      ∀ i j t, 0 ≤ t → p i j t ≤ r i j t := by
  classical
  let (i : I) := (h_input i).1
  let P := entry μ none
  have eq (i j : I) (t : ℝ) : (μ i).real {ω | minimalCTMCPath ω t.toNNReal = Sum.inl j} =
      P i j t := by rw [all_path]; rfl
  dsimp only; simp_rw [eq]
  have zero (i j : I) : P i j 0 = delta i j := entry_zero h_input h_nonneg h_conservative none i j
  have row (i j : I) (t : ℝ) : HasSum (fun k ↦ Q i k * P k j t)
      (gain Q (fun k ↦ P k j t) i - q i * P i j t) :=
    row_hasSum h_diagonal i _ (gain_summable h_nonneg h_conservative i
      (fun k ↦ entry_bounds (μ := μ) none k j t))
  have deriv (i j : I) (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (P i j)
      (∑' k, Q i k * P k j t) (Ici 0) t := by
    rw [(row i j t).tsum_eq]; exact entry_deriv h_input h_nonneg h_conservative none i j ht
  refine ⟨fun i ↦ by simp [zero, delta], fun i j h ↦ by simp [zero, delta, h],
    fun _ _ _ _ ↦ ENNReal.toReal_nonneg, fun i j t _ ↦ (row i j t).summable,
    fun i j t h ↦ (deriv i j t h.le).hasDerivAt (Ici_mem_nhds h), fun i j ↦ deriv i j 0 le_rfl, ?_⟩
  intro r hr h0 hs hD hD0
  apply lower_bound h_input h_nonneg h_diagonal h_conservative r hr _ hs
  · intro i j t ht; rcases eq_or_lt_of_le ht with e | h
    · subst t; exact hD0 i j
    · exact (hD i j t h).hasDerivWithinAt
  · intro i j; by_cases e : i = j
    · subst j; simpa [delta] using h0.1 i
    · simpa [delta, e] using h0.2 i j e

end ProbabilityTheory
