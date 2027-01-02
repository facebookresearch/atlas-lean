/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess
public import MathlibExt.Probability.Distributions.ExponentialMoments
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw

/-!
# Future rewards at Poisson arrivals

Let `T_j` be arrival times with independent, identically distributed unit exponential gaps.
Fix a deterministic cutoff `A ≥ 0`, a nonnegative measurable reward `g` of arrival time, and a
nonnegative measurable test `W` that depends only on arrivals observed through `A`.
Then `E[W ∑_{T_j > A} g(T_j)] = E[W] E[∑_j g(A + T_j)]`: the second factor is the mean total
reward for a fresh arrival sequence started at `A`.
-/

@[expose] public section

noncomputable section

namespace ProbabilityTheory.PoissonFutureReward

open MeasureTheory ProbabilityTheory Filter Topology Set Real Finset
open scoped NNReal ENNReal

section
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal

section Product
variable {E : Type*} [MeasurableSpace E] (Q : Measure E) [IsProbabilityMeasure Q]

/-- Law of the independent sequence with common marginal `Q`. -/
abbrev seqLaw := Measure.infinitePi fun _ : ℕ => Q

private def tailAt (n : ℕ) (y : ℕ → E) (k : ℕ) := y (n + k)

private def joinAt (n : ℕ) (p : Fin n → E) (y : ℕ → E) (j : ℕ) := if h :
    j < n then p ⟨j, h⟩ else y (j - n)

/-- Insert the distinguished coordinate into a sequence indexed by the other coordinates. -/
def plug (k : ℕ) (p : {j : ℕ // j ≠ k} → E) (y : E) (j : ℕ) := if h : j = k then y else p ⟨j, h⟩

private lemma measurable_joinAt (n : ℕ) : Measurable (fun p :
    (Fin n → E) × (ℕ → E) => joinAt n p.1 p.2) := by
  apply Measurable.of_eval; intro j
  by_cases h : j < n
  · simpa only [joinAt, dite_eq_left h, Function.comp_def] using (measurable_pi_apply (⟨j, h⟩ :
    Fin n)).comp (measurable_fst (β := ℕ → E))
  · simpa only [joinAt, dite_eq_right h, Function.comp_def] using (measurable_pi_apply (j - n)).comp
      (measurable_snd (α := Fin n → E))

private lemma measurable_plug (k : ℕ) : Measurable (fun p :
    ({j : ℕ // j ≠ k} → E) × E => plug k p.1 p.2) := by
  apply Measurable.of_eval; intro j
  by_cases h : j = k
  · simpa only [plug, dite_eq_left h] using (measurable_snd (α := {j : ℕ // j ≠ k} → E) (β := E))
  · simpa only [plug, dite_eq_right h, Function.comp_def] using (measurable_pi_apply (⟨j, h⟩ :
    {j : ℕ // j ≠ k})).comp (measurable_fst (β := E))

/-- An independent sequence can be integrated by sampling every coordinate but one, then
inserting a fresh value there. -/
lemma split_plug_law (k : ℕ) : let R := seqLaw Q
    let D := (R.map fun y (j : {j : ℕ // j ≠ k}) => y j.val)
    MeasurePreserving (fun p => plug k p.1 p.2) (D.prod Q) R := by
  intro R D
  let left (u : ℕ → E) (j : {j : ℕ // j ≠ k}) := u j.val
  have hleft : Measurable left := Measurable.of_eval fun j => measurable_pi_apply j.val
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ => Q) (X := fun _ (y : E) => y) fun _ =>
    measurable_id
  have hi := hind.indepFun_set {j : ℕ | j ≠ k} ({k} : Set ℕ) (by simp [Set.disjoint_left])
    (fun i => measurable_pi_apply i)
  have hi' : IndepFun left (Function.eval k) R := hi.comp measurable_id
    (measurable_pi_apply (⟨k, by simp⟩ : ({k} : Set ℕ)))
  have mp : MeasurePreserving (fun y => (left y, y k)) R (D.prod Q) :=
    ⟨hleft.prodMk (measurable_pi_apply _), by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hleft.aemeasurable
      (measurable_pi_apply k).aemeasurable).mp hi',
      (measurePreserving_eval_infinitePi (fun _ : ℕ => Q) k).map_eq]⟩
  refine ⟨measurable_plug k, ?_⟩
  rw [←mp.map_eq, Measure.map_map (measurable_plug k) mp.measurable]
  have hinv : (fun p => plug k p.1 p.2) ∘ (fun y => (left y, y k)) = id := by
    funext y j; by_cases h : j = k <;> simp [plug, left, h]
  rw [hinv, Measure.map_id]

private lemma split_join_law (n : ℕ) : let R := seqLaw Q
    let D := R.map (fun y (j : Fin n) => y j.val)
    MeasurePreserving (fun p => joinAt n p.1 p.2) (D.prod R) R := by
  intro R D
  let L (y : ℕ → E) (j : Fin n) := y j.val
  have hL : Measurable L := Measurable.of_eval fun j => measurable_pi_apply j.val
  have hT : Measurable (tailAt (E := E) n) := Measurable.of_eval fun j => measurable_pi_apply
    (n + j)
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ => Q) (X := fun _ (y : E) => y) fun _ =>
    measurable_id
  have hi := hind.indepFun_set (Iio n) (Ici n) (disjoint_left.mpr fun i h₁ h₂ =>
    (show i < n from h₁).not_ge h₂) (fun i => measurable_pi_apply i)
  let g (p : Set.Iio n → E) (j : Fin n) := p ⟨j.val, j.isLt⟩
  let h (p : Set.Ici n → E) (j : ℕ) := p ⟨n + j, by simp⟩
  have hg : Measurable g := Measurable.of_eval fun j => measurable_pi_apply _
  have hh : Measurable h := Measurable.of_eval fun j => measurable_pi_apply _
  have hi' : IndepFun L (tailAt n) R := hi.comp hg hh
  have htail := iIndepFun.hasLaw_infinitePi (fun j =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => Q) (n + j)).hasLaw)
    (hind.precomp (g := fun j => n + j) (fun _ _ h => Nat.add_left_cancel h)) hT.aemeasurable
  have mp : MeasurePreserving (fun y => (L y, tailAt n y)) R (D.prod R) := ⟨hL.prodMk hT, by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hL.aemeasurable hT.aemeasurable).mp hi',
      show R.map (tailAt n) = R from htail.map_eq]⟩
  refine ⟨measurable_joinAt n, ?_⟩
  rw [←mp.map_eq, Measure.map_map (measurable_joinAt n) mp.measurable]
  have hinv : (fun p => joinAt n p.1 p.2) ∘ (fun y => (L y, tailAt n y)) = id := by
    funext y j; by_cases hj : j < n
    · simp [joinAt, L, hj]
    · simp [joinAt, tailAt, hj, Nat.add_sub_of_le (le_of_not_gt hj)]
  rw [hinv, Measure.map_id]

end Product
end

/-- Time of arrival number `k`, numbering the first arrival zero. -/
abbrev epoch (k : ℕ) (e : ℕ → ℝ) := PoissonProcess.arrivalTime (fun j u => u j) (k + 1) e

/-- Beyond a nonnegative threshold the residual unit exponential clock has its original law,
weighted by the survival probability. -/
lemma residual_clock {c : ℝ} (hc : 0 ≤ c) (H : ℝ → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ e, if c < e then H (e - c) else 0 ∂expMeasure 1) =
      ENNReal.ofReal (exp (-c)) * ∫⁻ e, H e ∂expMeasure 1 := by
  have he : Measurable (fun e => if c < e then H (e - c) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (hH.comp (measurable_id.sub_const _)) measurable_const
  change (∫⁻ e, _ ∂volume.withDensity (gammaPDF 1 1)) = _ * ∫⁻ e, H e ∂volume.withDensity
    (gammaPDF 1 1)
  rw [lintegral_withDensity_eq_lintegral_mul volume (measurable_gammaPDF ..) he,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_gammaPDF ..) hH,
    ← lintegral_const_mul _ ((measurable_gammaPDF ..).mul hH)]
  rw [← lintegral_add_left_eq_self (μ := volume) (fun e => (gammaPDF 1 1 *
    (fun u => if c < u then H (u - c) else 0)) e) c]
  apply lintegral_congr_ae
  have hn : ∀ᵐ e : ℝ, e ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn] with e hn
  simp only [Pi.mul_apply, add_sub_cancel_left, lt_add_iff_pos_right]
  by_cases h : 0 < e
  · simp only [ite_eq_left h]
    change exponentialPDF 1 (c + e) * H e = ENNReal.ofReal (exp (-c)) * (exponentialPDF 1 e * H e)
    rw [exponentialPDF_of_nonneg (add_nonneg hc h.le), exponentialPDF_of_nonneg h.le]
    simp [Real.exp_add, ENNReal.ofReal_mul (exp_pos _).le, mul_assoc, mul_left_comm]
  · rw [ite_eq_right h, gammaPDF_of_neg (lt_of_le_of_ne (le_of_not_gt h) hn)]
    simp

section
open MeasureTheory ProbabilityTheory Set Filter Topology Real Finset
open scoped NNReal ENNReal

/-- The exponential gap law at rate one is a probability measure. -/
local instance gapProb : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure one_pos
/-- Law of an independent sequence of exponential gaps of rate one. -/
abbrev gaps := seqLaw (expMeasure 1)

private def decHead (c : ℝ) (e : ℕ → ℝ) := Function.update e 0 (e 0 - c)
private lemma meas_decHead (c : ℝ) : Measurable (decHead c) := by
  apply Measurable.of_eval; intro j
  by_cases hj : j=0
  · subst j; simp only [decHead, Function.update_self]; exact
    (show Measurable (fun e : ℕ → ℝ => e 0) from measurable_pi_apply 0).sub_const c
  · simp only [decHead, Function.update_of_ne hj]; exact measurable_pi_apply _

private lemma residual_gaps {c : ℝ} (hc : 0 ≤ c) {H : (ℕ → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ e, if c < e 0 then H (decHead c e) else 0 ∂gaps) = ENNReal.ofReal (exp (-c)) * ∫⁻ e,
      H e ∂gaps := by
  let V (e : ℕ → ℝ) := if c < e 0 then H (decHead c e) else 0
  have hV : Measurable V := Measurable.ite (measurableSet_lt measurable_const
    (measurable_pi_apply 0))
    (hH.comp (meas_decHead c)) measurable_const
  let D := gaps.map (fun e (j : {i : ℕ // i ≠ 0}) => e j.val)
  let F (p : ({i : ℕ // i ≠ 0} → ℝ) × ℝ) := plug 0 p.1 p.2
  have mp : MeasurePreserving F (D.prod (expMeasure 1)) gaps := split_plug_law (expMeasure 1) 0
  change (∫⁻ e, V e ∂gaps) = _
  rw [←mp.lintegral_comp hV, ←mp.lintegral_comp hH,
    lintegral_prod (fun p => V (F p)) (hV.comp mp.measurable).aemeasurable,
    lintegral_prod (fun p => H (F p)) (hH.comp mp.measurable).aemeasurable,
    ← lintegral_const_mul (f := fun p => ∫⁻ y, H (F (p, y)) ∂expMeasure 1) _
      ((hH.comp mp.measurable).lintegral_prod_right')]
  apply lintegral_congr
  intro p
  have de (r : ℝ) : decHead c (F (p, r)) = F (p, r - c) := by
    funext j; by_cases hj : j=0 <;> simp [F, decHead, plug, hj, Function.update_of_ne]
  have h0 (r : ℝ) : F (p, r) 0 = r := by simp [F, plug]
  simp only [V, h0, de]
  exact residual_clock hc (fun r => H (F (p, r))) ((hH.comp mp.measurable).comp
    (measurable_const.prodMk measurable_id))

private lemma epoch_decHead (c : ℝ) (e : ℕ → ℝ) (k : ℕ) :
    epoch k (decHead c e) = epoch k e - c := by
  unfold epoch PoissonProcess.arrivalTime
  simp only [Finset.sum_range_succ', decHead, Function.update_self,
    Function.update_of_ne (Nat.succ_ne_zero _)]
  ring

private lemma meas_epoch (n : ℕ) : Measurable (epoch n) :=
    by unfold epoch PoissonProcess.arrivalTime; fun_prop
/-- Sum of rewards at arrival epochs translated by the given offset. -/
abbrev reward (g : ℝ → ℝ≥0∞) (A : ℝ) (e : ℕ → ℝ) := ∑' j, g (A + epoch j e)
private lemma meas_reward {g : ℝ → ℝ≥0∞} (hg : Measurable g) (A : ℝ) : Measurable (reward g A) :=
  Measurable.tsum fun j => hg.comp (measurable_const.add (meas_epoch j))

private lemma reward_no_arrival {g : ℝ → ℝ≥0∞} (hg : Measurable g) {a A : ℝ} (ha : a ≤ A) :
    (∫⁻ e, if A - a < e 0 then reward g a e else 0 ∂gaps) =
      ENNReal.ofReal (exp (-(A - a))) * ∫⁻ e, reward g A e ∂gaps := by
  have he (e : ℕ → ℝ) : reward g A (decHead (A - a) e) = reward g a e := by
    apply tsum_congr; intro j; rw [epoch_decHead, show A +
      (epoch j e - (A - a)) = a + epoch j e by ring]
  simpa only [he] using residual_gaps (sub_nonneg.mpr ha) (meas_reward hg A)

private abbrev before (n : ℕ) (p : Fin n → ℝ) := ∑ j : Fin n, p j
private lemma partial_join (n : ℕ) (p : Fin n → ℝ) (y : ℕ → ℝ) :
    (∑ j ∈ Finset.range n, joinAt n p y j) = before n p := by
  rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl (fun j _ => dite_eq_left j.isLt)
private lemma epoch_join (n j : ℕ) (p : Fin n → ℝ) (y : ℕ → ℝ) :
    epoch (n + j) (joinAt n p y) = before n p + epoch j y := by
  unfold epoch PoissonProcess.arrivalTime
  rw [Nat.add_assoc, sum_range_add, partial_join]; congr 1
  apply sum_congr rfl; intro k _; simp [joinAt]
private lemma epoch_join_early {n j : ℕ} (hj : j < n) (p : Fin n → ℝ) (v y : ℕ → ℝ) :
    epoch j (joinAt n p y) = epoch j (joinAt n p v) := by
  apply sum_congr rfl; intro k hk
  have hkn : k < n := lt_of_lt_of_le (Finset.mem_range.mp hk) hj
  simp [joinAt, hkn]

end

section
open MeasureTheory ProbabilityTheory Set Filter Topology Real Finset
open scoped NNReal ENNReal

/-- The exponential gap law at rate one is a probability measure. -/
local instance gapsProbability : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure one_pos
private abbrev partialEpoch (n : ℕ) (e : ℕ → ℝ) := ∑ j ∈ range n, e j

private def cross (A : ℝ) (n : ℕ) := {e : ℕ → ℝ | partialEpoch n e ≤ A ∧
    (∀ j ∈ range n, epoch j e ≤ A) ∧ A < epoch n e}
private lemma cross_meas (A : ℝ) (n : ℕ) : MeasurableSet (cross A n) := by
  have hm : Measurable (partialEpoch n) := (range n).measurable_sum fun _ _ => measurable_pi_apply _
  simp only [cross, Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_le hm measurable_const).inter (((range n).measurableSet_biInter fun j _ =>
    measurableSet_le (meas_epoch j) measurable_const).inter (measurableSet_lt measurable_const
      (meas_epoch n)))

private lemma cross_disjoint (A : ℝ) : Pairwise (fun i j => Disjoint (cross A i) (cross A j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro e hi hj
  rcases lt_or_gt_of_ne hij with hl | hl
  · exact hi.2.2.not_ge (hj.2.1 i (Finset.mem_range.mpr hl))
  · exact hj.2.2.not_ge (hi.2.1 j (Finset.mem_range.mpr hl))

private lemma cross_cover {A : ℝ} (hA : 0 ≤ A) : ∀ᵐ e ∂gaps, e ∈ ⋃ n, cross A n := by
  classical
  let X (k : ℕ) (e : ℕ → ℝ) := e k
  have hX (k : ℕ) : HasLaw (X k) (expMeasure 1) gaps :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) k).hasLaw
  have hi : iIndepFun X gaps := iIndepFun_infinitePi (X := fun _ (v : ℝ) => v) fun _ =>
    measurable_id
  have hn : (∫ e, X 0 e ∂gaps) = 1 := ((hX 0).integral_comp (f := id) aestronglyMeasurable_id).trans
    (by simpa using integral_id_expMeasure (r := 1) one_pos)
  have hll := strong_law_ae_real X ((hX 0).integrable_comp (integrable_id_expMeasure one_pos))
    (fun _ _ hij => hi.indepFun hij) (fun k => (hX k).identDistrib (hX 0))
  filter_upwards [hll] with e he
  rw [hn] at he
  have hsum := Filter.Tendsto.atTop_mul_pos zero_lt_one (tendsto_natCast_atTop_atTop (R := ℝ)) he
  have hsum' : Tendsto (fun k => ∑ j ∈ range k, X j e) atTop atTop := hsum.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'; field_simp)
  have hdiv' : Tendsto (fun k => epoch k e) atTop atTop := hsum'.comp (tendsto_add_atTop_nat 1)
  have hex : ∃ n, A < epoch n e := (hdiv'.eventually_gt_atTop A).exists
  let n := Nat.find hex
  have hpre : ∀ j < n, epoch j e ≤ A := fun j hj => le_of_not_gt (Nat.find_min hex hj)
  have hp : partialEpoch n e ≤ A := by
    cases hn : n with
    | zero => simpa [partialEpoch] using hA
    | succ j => exact hpre j (by omega)
  exact Set.mem_iUnion.mpr ⟨n, hp, fun j hj => hpre j (Finset.mem_range.mp hj), Nat.find_spec hex⟩

/-- Observe an arrival exactly up to the cutoff; above the cutoff, record only its absence. -/
abbrev cens (A u : ℝ) := if u ≤ A then some u else none
/-- A test that depends only on arrival times at or below the cutoff and their indices. -/
abbrev ReadsPast (A : ℝ) (W : (ℕ → ℝ) → ℝ≥0∞) := ∀ e e',
    (∀ j, cens A (epoch j e) = cens A (epoch j e')) → W e = W e'

/-- Total reward of arrivals strictly after the cutoff. -/
abbrev afterSum (g : ℝ → ℝ≥0∞) (A : ℝ) (e : ℕ → ℝ) := ∑' j, if A < epoch j e then g
    (epoch j e) else 0
private lemma meas_afterSum {g : ℝ → ℝ≥0∞} (hg : Measurable g) (A : ℝ) :
    Measurable (afterSum g A) :=
  Measurable.tsum fun j => Measurable.ite (measurableSet_lt measurable_const (meas_epoch j))
    (hg.comp (meas_epoch j)) measurable_const

private lemma epoch_ge_first {y : ℕ → ℝ} (hp : ∀ k, 0 ≤ y k) (j : ℕ) : y 0 ≤ epoch j y := by
  unfold epoch PoissonProcess.arrivalTime; rw [Finset.sum_range_succ']; exact le_add_of_nonneg_left
    (sum_nonneg fun i _ => hp _)

private lemma cross_join_iff {A : ℝ} {n : ℕ} {p : Fin n → ℝ} {y : ℕ → ℝ} :
    joinAt n p y ∈ cross A n ↔ (before n p ≤ A ∧ ∀ j ∈ range n, epoch j (joinAt n p (fun _ => 0)) ≤
      A) ∧ A - before n p < y 0 := by
  have hn : epoch n (joinAt n p y) = before n p + y 0 :=
    by simpa [epoch, PoissonProcess.arrivalTime] using epoch_join n 0 p y
  have H (j : ℕ) (h : j ∈ range n) := epoch_join_early (y := y) (Finset.mem_range.mp h) p
    (fun _ => 0)
  change (partialEpoch n (joinAt n p y) ≤ A ∧ (∀ j ∈ range n, epoch j (joinAt n p y) ≤ A) ∧
    A < epoch n (joinAt n p y)) ↔ _
  rw [hn, show partialEpoch n (joinAt n p y) = _ from partial_join n p y]
  simp_rw [show (∀ j ∈ range n, epoch j (joinAt n p y) ≤ A) ↔ (∀ j ∈ range n,
    epoch j (joinAt n p (fun _ => 0)) ≤ A) from forall₂_congr fun j hj => by rw [H j hj]]
  constructor <;> rintro ⟨h₁, h₂⟩
  · exact ⟨⟨h₁, h₂.1⟩, by linarith [h₂.2]⟩
  · exact ⟨h₁.1, h₁.2, by linarith⟩

private lemma past_tail_const {A : ℝ} {W : (ℕ → ℝ) → ℝ≥0∞} (hW : ReadsPast A W) (n : ℕ) (p : Fin n →
    ℝ) (y : ℕ → ℝ)
    (ha : before n p ≤ A) (hy : ∀ j, 0 ≤ y j) (hy0 : A - before n p < y 0) :
    W (joinAt n p y) = W (joinAt n p (fun _ => A - before n p + 1)) := by
  apply hW; intro j
  rcases lt_or_ge j n with h | h
  · rw [epoch_join_early h p (fun _ => A - before n p + 1) y]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [epoch_join, epoch_join]
    have hy' := epoch_ge_first hy k
    have hc : 0 ≤ A - before n p + 1 := by linarith
    have hz := epoch_ge_first (y := fun _ => A - before n p + 1) (fun _ => hc) k
    simp only [cens, ite_eq_right (by linarith : ¬before n p + epoch k y ≤ A),
      ite_eq_right (by linarith : ¬before n p + epoch k (fun _ => A - before n p + 1) ≤ A)]

private lemma afterSum_join (g : ℝ → ℝ≥0∞) (A : ℝ) (n : ℕ) (p : Fin n → ℝ) (y : ℕ → ℝ) (hy :
    ∀ j, 0 ≤ y j)
    (hx : joinAt n p y ∈ cross A n) : afterSum g A (joinAt n p y) = reward g (before n p) y := by
  let T (j : ℕ) := if A < epoch j (joinAt n p y) then g (epoch j (joinAt n p y)) else 0
  have hsub : Function.support T ⊆ Set.range (fun k => n + k) := by
    intro j hj
    by_cases h : n ≤ j
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h; exact ⟨k, hk.symm⟩
    · exact (hj (ite_eq_right (not_lt.mpr (hx.2.1 j (Finset.mem_range.mpr (lt_of_not_ge h)))))).elim
  have h0 := ((cross_join_iff (A := A) (n := n) (p := p) (y := y)).mp hx).2
  change ∑' j, T j = _
  rw [← (show Function.Injective (fun k => n + k) from fun _ _ h => Nat.add_left_cancel h).tsum_eq
    hsub]
  apply tsum_congr; intro j
  unfold T; rw [epoch_join, ite_eq_left (by linarith [epoch_ge_first hy j])]

private lemma cut_future (A : ℝ) (n : ℕ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) {W : (ℕ → ℝ) → ℝ≥0∞}
    (hw : Measurable W) (hW : ReadsPast A W) : let L := ∫⁻ y, reward g A y ∂gaps
    (∫⁻ e in cross A n, afterSum g A e * W e ∂gaps) = L * ∫⁻ e in cross A n, W e ∂gaps := by
  intro L
  let D := gaps.map (fun e (j : Fin n) => e j.val)
  let J (p : (Fin n → ℝ) × (ℕ → ℝ)) := joinAt n p.1 p.2
  have mp : MeasurePreserving J (D.prod gaps) gaps := split_join_law (expMeasure 1) n
  let B := cross A n
  have hmB := cross_meas A n
  let F := B.indicator (fun e => afterSum g A e * W e)
  let V := B.indicator W
  have hF : Measurable F := ((meas_afterSum hg A).mul hw).indicator hmB
  have hV : Measurable V := hw.indicator hmB
  rw [← lintegral_indicator hmB, ← lintegral_indicator hmB]
  change (∫⁻ e, F e ∂gaps) = L * ∫⁻ e, V e ∂gaps
  rw [←mp.lintegral_comp hF, ←mp.lintegral_comp hV, lintegral_prod (fun p => F (J p))
    (hF.comp mp.measurable).aemeasurable,
    lintegral_prod (fun p => V (J p)) (hV.comp mp.measurable).aemeasurable,
    ←lintegral_const_mul (f := fun p => ∫⁻ y, V (J (p, y)) ∂gaps) L
      (hV.comp mp.measurable).lintegral_prod_right']
  apply lintegral_congr
  intro p
  let a := before n p
  let c := A - a
  let w₀ := W (joinAt n p (fun _ => c + 1))
  let ok := a ≤ A ∧ ∀ j ∈ range n, epoch j (joinAt n p (fun _ => 0)) ≤ A
  by_cases h : ok
  · have heq (y : ℕ → ℝ) : J (p, y) ∈ B ↔ c < y 0 :=
    (cross_join_iff (A := A) (n := n) (p := p) (y := y)).trans (and_iff_right h)
    have hpos : ∀ᵐ y ∂gaps, ∀ j, 0 ≤ y j := (PoissonProcess.ae_interarrival_pos (P := gaps) (r := 1)
      (T := fun i (e : ℕ → ℝ) => e i) one_pos (fun i =>
        (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) i).hasLaw)).mono
      fun y hy j => (hy j).le
    have hF' : (fun y => F (J (p, y))) =ᵐ[gaps] (fun y => (if c < y 0 then reward g a y else 0) *
      w₀) := by
      filter_upwards [hpos] with y hy
      by_cases hy0 : c < y 0
      · rw [show F (J (p, y)) = _ from indicator_of_mem ((heq y).mpr hy0) _, ite_eq_left hy0,
          afterSum_join g A n p y hy ((heq y).mpr hy0), past_tail_const hW n p y h.1 hy hy0]
      · simp [F, indicator_of_notMem (mt (heq y).mp hy0), hy0]
    have hV' : (fun y => V (J (p, y))) =ᵐ[gaps] (fun y => if c < y 0 then w₀ else 0) := by
      filter_upwards [hpos] with y hy
      by_cases hy0 : c < y 0
      · exact (indicator_of_mem ((heq y).mpr hy0) W).trans
          ((past_tail_const hW n p y h.1 hy hy0).trans (ite_eq_left hy0).symm)
      · exact (indicator_of_notMem (mt (heq y).mp hy0) W).trans (ite_eq_right hy0).symm
    have hy : Measurable (fun y : ℕ → ℝ => if c < y 0 then reward g a y else 0) := Measurable.ite
      (measurableSet_lt measurable_const (measurable_pi_apply 0))
        (meas_reward hg a) measurable_const
    rw [lintegral_congr_ae hF', lintegral_congr_ae hV', lintegral_mul_const w₀ hy,
      reward_no_arrival hg h.1]
    have hh := residual_gaps (H := fun _ => w₀) (sub_nonneg.mpr h.1) measurable_const
    simp only [lintegral_const, measure_univ, mul_one] at hh
    rw [hh]
    change (_ * L) * w₀ = L * (_ * w₀)
    ac_rfl
  · have hnone (y : ℕ → ℝ) : J (p, y) ∉ B := fun hy =>
        h (cross_join_iff.mp hy).1
    simp [F, V, indicator_of_notMem (hnone _)]

/-- The expected reward from future Poisson arrivals factors against any measurable test of the
censored past. -/
lemma poisson_future (A : ℝ) (hA : 0 ≤ A) {g : ℝ → ℝ≥0∞} (hg : Measurable g) {W : (ℕ → ℝ) → ℝ≥0∞}
    (hw : Measurable W) (hW : ReadsPast A W) :
    (∫⁻ e, afterSum g A e * W e ∂gaps) = (∫⁻ y, reward g A y ∂gaps) * ∫⁻ e, W e ∂gaps := by
  have split (V : (ℕ → ℝ) → ℝ≥0∞) : (∫⁻ e, V e ∂gaps) = ∑' n, ∫⁻ e in cross A n, V e ∂gaps := by
    have h := lintegral_iUnion (μ := gaps) (cross_meas A) (cross_disjoint A) V
    rwa [Measure.restrict_eq_self_of_ae_mem (cross_cover hA)] at h
  rw [split (fun e => _ * _), split W, ←ENNReal.tsum_mul_left]
  exact tsum_congr fun n => cut_future A n hg hw hW

end

end ProbabilityTheory.PoissonFutureReward

end
