/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Independent mutation occurrences

Binary root paths describe the edges of a full lineage tree. Independent uniform
mutation and state-choice marks define acquisitions and their expected count.
For mutation probability `p ∈ (0,1)` and state-choice probability `q ∈ [0,1]`,
`expected_independent_occurrences` proves the acquisition probabilities, the
finite sum and geometric formulas for the expectation, its three growth regimes,
and proportionality in `q`.

Counting strict prefixes and integrating acquisition indicators reduce the
expectation to a geometric series. A strictly decreasing normalized derivative
establishes an interior peak for heights `h ≥ 2`. The rise and fall are strict
when `q > 0` and non-strict when `q = 0`; at height one the expectation is `2pq`
and is increasing in `p`, strictly when `q > 0`.

Source: M. G. Jones, A. Khodaverdian, J. J. Quinn, M. M. Chan, J. A. Hussmann,
R. Wang, C. Xu, J. S. Weissman and N. Yosef, "Inference of single-cell phylogenies
from lineage tracing data using Cassiopeia", Genome Biology 21 (2020), 92,
Methods, "Theoretical analysis of parallel evolution", Eqs. (1) and (2).
https://doi.org/10.1186/s13059-020-02000-8 PMCID: PMC7155257.
-/

@[expose] public section

namespace WantedExt.Biology.IndependentMutationOccurrencesWanted

open MeasureTheory
open scoped BigOperators unitInterval

/-- Edges are nonempty binary root paths of lengths `1` through `h`. -/
abbrev Edge (h : ℕ) := (d : Fin h) × (Fin (d.val + 1) → Bool)

def depth {h : ℕ} (e : Edge h) : ℕ := e.1.val + 1

/-- A strict prefix is an earlier edge on the same lineage. -/
def Ancestor {h : ℕ} (a e : Edge h) : Prop :=
  depth a < depth e ∧ (List.ofFn a.2).IsPrefix (List.ofFn e.2)

/-- Each edge has separate mutation and state-choice marks for one target site. -/
abbrev Noise (h : ℕ) := (Edge h × Bool) → unitInterval

/-- Independent uniform marks; further sites can use independent copies of this law. -/
noncomputable def noiseLaw (h : ℕ) : Measure (Noise h) :=
  Measure.pi (fun _ : Edge h × Bool => (volume : Measure unitInterval))

/-- Edge `e` acquires the specified state when its mutation mark is below `p`, its state-choice mark
is below `q`, and no strict ancestor of `e` has a mutation mark below `p`. -/
def Acquires {h : ℕ} (p q : ℝ) (u : Noise h) (e : Edge h) : Prop :=
  (u (e, false) : ℝ) < p ∧ (u (e, true) : ℝ) < q ∧
    ∀ a : Edge h, Ancestor a e → ¬(u (a, false) : ℝ) < p

/-- Number of acquisition edges, excluding descendants that merely inherit the state. -/
noncomputable def occurrenceCount (h : ℕ) (p q : ℝ) (u : Noise h) : ℕ := by
  classical
  exact ∑ e : Edge h, if Acquires p q u e then 1 else 0

noncomputable def expectedOccurrences (h : ℕ) (p q : ℝ) : ℝ :=
  ∫ u, (occurrenceCount h p q u : ℝ) ∂noiseLaw h

private lemma prefix_path {m n : ℕ} (hmn : m ≤ n) (f : Fin m → Bool)
    (g : Fin n → Bool) :
    (List.ofFn f).IsPrefix (List.ofFn g) ↔ ∀ i, f i = g (Fin.castLE hmn i) := by
  rw [List.prefix_iff_eq_take]
  constructor
  · intro he i
    have hi : i.val < (List.ofFn f).length := by simp
    have hh := congrArg (fun l : List Bool => l[i.val]?) he
    simpa [List.getElem?_eq_getElem, hi, Nat.lt_of_lt_of_le i.isLt hmn, Fin.castLE] using hh
  · intro he
    apply List.ext_getElem
    · simp [Nat.min_eq_left hmn]
    · intro i hi hj
      simpa [Fin.castLE] using he ⟨i, by simpa using hi⟩

private def earlierEdge {h : ℕ} (e : Edge h) (d : Fin e.1.val) : Edge h :=
  ⟨⟨d.val, Nat.lt_trans d.isLt e.1.isLt⟩,
    fun i => e.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ d.isLt.le)⟩⟩

private lemma earlierEdge_ancestor {h : ℕ} (e : Edge h) (d : Fin e.1.val) :
    Ancestor (earlierEdge e d) e := by
  refine ⟨Nat.succ_lt_succ d.isLt, ?_⟩
  exact (prefix_path (Nat.succ_le_succ d.isLt.le) _ _).2 fun _ => rfl

private lemma ancestor_eq_earlier {h : ℕ} (e a : Edge h) (ha : Ancestor a e) :
    a = earlierEdge e ⟨a.1.val, Nat.lt_of_succ_lt_succ ha.1⟩ := by
  obtain ⟨⟨d, hd⟩, f⟩ := a
  refine Sigma.ext (by rfl) ?_
  apply heq_of_eq
  funext i
  exact (prefix_path (by exact ha.1.le) f e.2).1 ha.2 i

open scoped Classical in
private lemma ancestor_card {h : ℕ} (e : Edge h) :
    (Finset.univ.filter (fun a : Edge h => Ancestor a e)).card = depth e - 1 := by
  classical
  let equiv : {a : Edge h // Ancestor a e} ≃ Fin e.1.val :=
    { toFun := fun a => ⟨a.1.1.val, Nat.lt_of_succ_lt_succ a.2.1⟩
      invFun := fun d => ⟨earlierEdge e d, earlierEdge_ancestor e d⟩
      left_inv := fun a => Subtype.ext (ancestor_eq_earlier e a.1 a.2).symm
      right_inv := fun _ => rfl }
  have hc := Fintype.card_congr equiv
  rw [Fintype.card_of_subtype (Finset.univ.filter (fun a : Edge h => Ancestor a e))
    (by simp), Fintype.card_fin] at hc
  simpa [depth] using hc

open scoped Classical in
private noncomputable def coordinateSet {h : ℕ} (p q : ℝ) (e : Edge h)
    (i : Edge h × Bool) : Set unitInterval :=
  if i.1 = e then
    if i.2 then {x | (x : ℝ) < q} else {x | (x : ℝ) < p}
  else if i.2 then Set.univ
  else if Ancestor i.1 e then {x | p ≤ (x : ℝ)} else Set.univ

private lemma acquisition_rectangle {h : ℕ} (p q : ℝ) (e : Edge h) :
    {u | Acquires p q u e} = Set.pi Set.univ (coordinateSet p q e) := by
  classical
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · intro hu i
    obtain ⟨a, b⟩ := i
    by_cases hae : a = e
    · subst a
      cases b
      · simpa [coordinateSet] using hu.1
      · simpa [coordinateSet] using hu.2.1
    · cases b
      · by_cases ha : Ancestor a e
        · simpa [coordinateSet, hae, ha] using le_of_not_gt (hu.2.2 a ha)
        · simp [coordinateSet, hae, ha]
      · simp [coordinateSet, hae]
  · intro hu
    refine ⟨?_, ?_, ?_⟩
    · simpa [coordinateSet] using hu (e, false)
    · simpa [coordinateSet] using hu (e, true)
    · intro a ha
      have hae : a ≠ e := by rintro rfl; exact (Nat.lt_irrefl _ ha.1)
      have hle : p ≤ (u (a, false) : ℝ) := by
        simpa [coordinateSet, hae, ha] using hu (a, false)
      exact not_lt_of_ge hle

private lemma acquisition_measurable {h : ℕ} (p q : ℝ) (e : Edge h) :
    MeasurableSet {u | Acquires p q u e} := by
  classical
  rw [acquisition_rectangle]
  apply MeasurableSet.univ_pi
  intro i
  unfold coordinateSet
  split_ifs
  · exact measurableSet_lt measurable_subtype_coe measurable_const
  · exact measurableSet_lt measurable_subtype_coe measurable_const
  · exact MeasurableSet.univ
  · exact measurableSet_le measurable_const measurable_subtype_coe
  · exact MeasurableSet.univ

private lemma acquisition_probability {h : ℕ} (p q : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (e : Edge h) :
    (noiseLaw h).real {u | Acquires p q u e} = p * q * (1 - p) ^ (depth e - 1) := by
  classical
  have hlo (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
      (volume {x : unitInterval | (x : ℝ) < r}).toReal = r := by
    change (volume (Set.Iio (⟨r, hr0, hr1⟩ : unitInterval))).toReal = r
    simp [hr0]
  have hhi : (volume {x : unitInterval | p ≤ (x : ℝ)}).toReal = 1 - p := by
    change (volume (Set.Ici (⟨p, hp0.le, hp1.le⟩ : unitInterval))).toReal = 1 - p
    simp [sub_nonneg.mpr hp1.le]
  rw [Measure.real, acquisition_rectangle, noiseLaw, Measure.pi_pi, ENNReal.toReal_prod,
    Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  have hf (a : Edge h) :
      (volume (coordinateSet p q e (a, true))).toReal *
        (volume (coordinateSet p q e (a, false))).toReal =
      (if a = e then p * q else 1) * (if Ancestor a e then 1 - p else 1) := by
    by_cases hae : a = e
    · subst a
      have hn : ¬Ancestor e e := fun he => Nat.lt_irrefl _ he.1
      simp [coordinateSet, hn, hlo p hp0.le hp1.le, hlo q hq0 hq1, mul_comm]
    · by_cases ha : Ancestor a e <;> simp [coordinateSet, hae, ha, hhi]
  simp_rw [hf]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.prod_filter, Finset.prod_const, ancestor_card]

private instance noiseLaw_probability (h : ℕ) : IsProbabilityMeasure (noiseLaw h) := by
  unfold noiseLaw
  infer_instance

private lemma expected_sum_edges (h : ℕ) (p q : ℝ) :
    expectedOccurrences h p q = ∑ e : Edge h, (noiseLaw h).real {u | Acquires p q u e} := by
  classical
  have hi (e : Edge h) : Integrable
      ({u | Acquires p q u e}.indicator (fun _ => (1 : ℝ))) (noiseLaw h) :=
    (integrable_const 1).indicator (acquisition_measurable p q e)
  have hc (u : Noise h) : (occurrenceCount h p q u : ℝ) =
      ∑ e : Edge h, {u | Acquires p q u e}.indicator (fun _ => (1 : ℝ)) u := by
    simp [occurrenceCount, Set.indicator]
  unfold expectedOccurrences
  simp_rw [hc]
  rw [integral_finsetSum _ (fun e _ => hi e)]
  apply Finset.sum_congr rfl
  intro e _
  exact integral_indicator_one (acquisition_measurable p q e)

private lemma depth_sum (h : ℕ) (p q : ℝ) :
    (∑ d ∈ Finset.Icc 1 h, (2 : ℝ) ^ d * p * q * (1 - p) ^ (d - 1)) =
      2 * p * q * ∑ k ∈ Finset.range h, (2 - 2 * p) ^ k := by
  have hs : Finset.Icc 1 h = Finset.Ico 1 (h + 1) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hs, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm 1, pow_succ]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [show 2 - 2 * p = 2 * (1 - p) by ring, mul_pow]
  ring

private lemma expected_series (h : ℕ) (p q : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    expectedOccurrences h p q = 2 * p * q * ∑ k ∈ Finset.range h, (2 - 2 * p) ^ k := by
  rw [expected_sum_edges]
  simp_rw [acquisition_probability p q hp0 hp1 hq0 hq1]
  rw [Fintype.sum_sigma]
  simp only [depth, Nat.add_sub_cancel, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    (2 : ℝ) ^ (k + 1) * (p * q * (1 - p) ^ k))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ, show 2 - 2 * p = 2 * (1 - p) by ring, mul_pow]
  ring

private lemma expected_depth_sum (h : ℕ) (p q : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    expectedOccurrences h p q =
      ∑ d ∈ Finset.Icc 1 h, (2 : ℝ) ^ d * p * q * (1 - p) ^ (d - 1) := by
  rw [depth_sum, expected_series h p q hp0 hp1 hq0 hq1]

private lemma expected_geometric (h : ℕ) (p q : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp : p ≠ 1 / 2) :
    expectedOccurrences h p q = 2 * p * q * ((2 - 2 * p) ^ h - 1) / (1 - 2 * p) := by
  rw [expected_series h p q hp0 hp1 hq0 hq1]
  have hn : 1 - 2 * p ≠ 0 := by intro he; apply hp; linarith
  apply (eq_div_iff hn).2
  have hg := geom_sum_mul (2 - 2 * p) h
  have he : 2 - 2 * p - 1 = 1 - 2 * p := by ring
  rw [he] at hg
  calc
    2 * p * q * (∑ k ∈ Finset.range h, (2 - 2 * p) ^ k) * (1 - 2 * p) =
        2 * p * q * ((∑ k ∈ Finset.range h, (2 - 2 * p) ^ k) * (1 - 2 * p)) := by ring
    _ = _ := by rw [hg]

private lemma expected_half (h : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    expectedOccurrences h (1 / 2) q = q * h := by
  rw [expected_series h (1 / 2) q (by norm_num) (by norm_num) hq0 hq1]
  norm_num

private lemma expected_upper (h : ℕ) (p q : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp : 1 / 2 < p) :
    expectedOccurrences h p q ≤ 2 * p * q / (2 * p - 1) := by
  rw [expected_geometric h p q hp0 hp1 hq0 hq1 (ne_of_gt hp)]
  have hd : 0 < 2 * p - 1 := by linarith
  have hc : 0 ≤ 2 * p * q := by positivity
  have ht : 0 ≤ (2 - 2 * p) ^ h := pow_nonneg (by linarith) _
  have hn : 1 - 2 * p = -(2 * p - 1) := by ring
  rw [hn, div_neg, ← neg_div]
  apply (div_le_div_iff_of_pos_right hd).2
  nlinarith

private lemma expected_proportional (h : ℕ) (p q : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    expectedOccurrences h p q = q * expectedOccurrences h p 1 := by
  rw [expected_series h p q hp0 hp1 hq0 hq1,
    expected_series h p 1 hp0 hp1 (by norm_num) (by norm_num)]
  ring

private lemma expected_one (p q : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    expectedOccurrences 1 p q = 2 * p * q := by
  rw [expected_series 1 p q hp0 hp1 hq0 hq1]
  simp

private lemma expected_one_monotone (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    MonotoneOn (fun r : ℝ => expectedOccurrences 1 r q) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  change expectedOccurrences 1 a q ≤ expectedOccurrences 1 b q
  rw [expected_one a q ha.1 ha.2 hq0 hq1, expected_one b q hb.1 hb.2 hq0 hq1]
  nlinarith

private lemma expected_one_strict (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    StrictMonoOn (fun r : ℝ => expectedOccurrences 1 r q) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  change expectedOccurrences 1 a q < expectedOccurrences 1 b q
  rw [expected_one a q ha.1 ha.2 hq0.le hq1, expected_one b q hb.1 hb.2 hq0.le hq1]
  nlinarith

private lemma expected_half_bigO (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Asymptotics.IsBigO Filter.atTop
      (fun h : ℕ => expectedOccurrences h (1 / 2) q)
      (fun h : ℕ => Real.log ((2 : ℝ) ^ h)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply Asymptotics.IsBigO.of_bound (q / Real.log 2)
  apply Filter.Eventually.of_forall
  intro h
  rw [expected_half h q hq0 hq1, Real.log_pow]
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hq0 (Nat.cast_nonneg h)),
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg h) hl.le)]
  have hn : Real.log 2 ≠ 0 := ne_of_gt hl
  apply le_of_eq
  field_simp

private lemma expected_small_bigO (p q : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp : p < 1 / 2) :
    Asymptotics.IsBigO Filter.atTop
      (fun h : ℕ => expectedOccurrences h p q)
      (fun h : ℕ => Real.rpow ((2 : ℝ) ^ h)
        (Real.log (2 - 2 * p) / Real.log 2)) := by
  have ht : 0 < 2 - 2 * p := by linarith
  have hd : 0 < 1 - 2 * p := by linarith
  have hc : 0 ≤ 2 * p * q := by positivity
  have hl : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hr (h : ℕ) : Real.rpow ((2 : ℝ) ^ h)
      (Real.log (2 - 2 * p) / Real.log 2) = (2 - 2 * p) ^ h := by
    change ((2 : ℝ) ^ h) ^ (Real.log (2 - 2 * p) / Real.log 2) = _
    rw [← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [mul_div_cancel₀ _ hl, Real.exp_log ht]
  apply Asymptotics.IsBigO.of_bound (2 * p * q / (1 - 2 * p))
  apply Filter.Eventually.of_forall
  intro h
  have he : 0 ≤ expectedOccurrences h p q := by
    rw [expected_series h p q hp0 hp1 hq0 hq1]
    exact mul_nonneg hc (Finset.sum_nonneg fun _ _ => pow_nonneg ht.le _)
  rw [hr, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg he,
    abs_of_nonneg (pow_nonneg ht.le h), expected_geometric h p q hp0 hp1 hq0 hq1
      (ne_of_lt hp), div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right hd).2
  nlinarith

private def profile (h : ℕ) (t : ℝ) : ℝ :=
  2 + ∑ k ∈ Finset.range (h - 1), t ^ (k + 1) - t ^ h

private def profileDeriv (h : ℕ) (t : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (h - 1), (k + 1 : ℝ) * t ^ k) - h * t ^ (h - 1)

private noncomputable def normalizedDeriv (h : ℕ) (t : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (h - 1), (k + 1 : ℝ) / t ^ (h - 1 - k)) - h

private lemma profile_eq (h : ℕ) (hh : 1 ≤ h) (t : ℝ) :
    profile h t = (2 - t) * ∑ k ∈ Finset.range h, t ^ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  have hg := geom_sum_mul t (n + 1)
  rw [Finset.sum_range_succ'] at hg ⊢
  simp only [pow_zero] at hg
  simp only [profile, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  nlinarith

private lemma hasDerivAt_profile (h : ℕ) (t : ℝ) :
    HasDerivAt (profile h) (profileDeriv h t) t := by
  have hs : HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (h - 1), t ^ (k + 1))
      (∑ k ∈ Finset.range (h - 1), (k + 1 : ℝ) * t ^ k) t := by
    convert HasDerivAt.sum (fun k (_ : k ∈ Finset.range (h - 1)) =>
      hasDerivAt_pow (k + 1) t) using 1
    · funext x
      simp only [Finset.sum_apply]
    · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  convert ((hasDerivAt_const t 2).add hs).sub (hasDerivAt_pow h t) using 1
  · rfl
  · simp only [profileDeriv, zero_add]

private lemma normalized_identity (h : ℕ) (t : ℝ) (ht : 0 < t) :
    profileDeriv h t = t ^ (h - 1) * normalizedDeriv h t := by
  unfold profileDeriv normalizedDeriv
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ h - 1 := (Finset.mem_range.mp hk).le
    have he : t ^ (h - 1) = t ^ k * t ^ (h - 1 - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk']
    rw [he]
    field_simp
  · ring

private lemma normalized_strictAnti (h : ℕ) (hh : 2 ≤ h) :
    StrictAntiOn (normalizedDeriv h) (Set.Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  change (∑ k ∈ Finset.range (h - 1), (k + 1 : ℝ) / b ^ (h - 1 - k)) - h <
    (∑ k ∈ Finset.range (h - 1), (k + 1 : ℝ) / a ^ (h - 1 - k)) - h
  apply sub_lt_sub_right
  apply Finset.sum_lt_sum_of_nonempty
  · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
  · intro k hk
    apply div_lt_div_of_pos_left (by positivity) (pow_pos ha _)
    exact pow_lt_pow_left₀ hab ha.le (by have := Finset.mem_range.mp hk; omega)

private lemma profileDeriv_zero (h : ℕ) (hh : 2 ≤ h) : profileDeriv h 0 = 1 := by
  unfold profileDeriv
  have hn : h - 1 ≠ 0 := by omega
  rw [zero_pow hn, mul_zero, sub_zero]
  rw [Finset.sum_eq_single 0]
  · norm_num
  · intro k hk hk0
    simp [zero_pow hk0]
  · intro hk
    exact False.elim (hk (Finset.mem_range.mpr (by omega)))

private lemma profileDeriv_two (h : ℕ) (hh : 2 ≤ h) : profileDeriv h 2 < 0 := by
  have hs : HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range h, t ^ k)
      (∑ k ∈ Finset.range h, (k : ℝ) * 2 ^ (k - 1)) 2 := by
    convert HasDerivAt.sum (fun k (_ : k ∈ Finset.range h) =>
      hasDerivAt_pow k (2 : ℝ)) using 1
    funext x
    simp only [Finset.sum_apply]
  have he : profile h = fun t : ℝ => (2 - t) * ∑ k ∈ Finset.range h, t ^ k :=
    funext (profile_eq h (by omega))
  have hd := ((hasDerivAt_const (2 : ℝ) 2).sub (hasDerivAt_id 2)).mul hs
  simp only [Pi.sub_def, Pi.mul_def, id_eq] at hd
  rw [← he] at hd
  have hu := (hasDerivAt_profile h 2).unique hd
  simp only [sub_self, zero_mul, add_zero, zero_sub, neg_one_mul] at hu
  rw [hu]
  apply neg_neg_of_pos
  apply Finset.sum_pos
  · intro k _
    positivity
  · exact ⟨0, Finset.mem_range.mpr (by omega)⟩

private lemma profile_peak (h : ℕ) (hh : 2 ≤ h) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 2, profileDeriv h t = 0 ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) t, 0 < profileDeriv h x) ∧
      (∀ x ∈ Set.Ioo t (2 : ℝ), profileDeriv h x < 0) := by
  have hc : Continuous (profileDeriv h) := by unfold profileDeriv; fun_prop
  have h0 := profileDeriv_zero h hh
  have h2 := profileDeriv_two h hh
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2)
    hc.neg.continuousOn (show (0 : ℝ) ∈ Set.Icc (-profileDeriv h 0) (-profileDeriv h 2)
      from ⟨by linarith, by linarith⟩)
  change -profileDeriv h t = 0 at he
  have he' : profileDeriv h t = 0 := by linarith
  have ht0 : 0 < t := by
    rcases lt_or_eq_of_le ht.1 with hlt | rfl
    · exact hlt
    · rw [h0] at he'; norm_num at he'
  have ht2 : t < 2 := by
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact hlt
    · linarith
  have hn : normalizedDeriv h t = 0 := by
    rw [normalized_identity h t ht0] at he'
    exact (mul_eq_zero.mp he').resolve_left (ne_of_gt (pow_pos ht0 _))
  refine ⟨t, ⟨ht0, ht2⟩, he', ?_, ?_⟩
  · intro x hx
    rw [normalized_identity h x hx.1]
    apply mul_pos (pow_pos hx.1 _)
    have hm := normalized_strictAnti h hh hx.1 ht0 hx.2
    simpa [hn] using hm
  · intro x hx
    have hx0 : 0 < x := ht0.trans hx.1
    rw [normalized_identity h x hx0]
    apply mul_neg_of_pos_of_neg (pow_pos hx0 _)
    have hm := normalized_strictAnti h hh ht0 hx0 hx.1
    simpa [hn] using hm

private lemma profile_monotonicity (h : ℕ) (hh : 2 ≤ h) :
    ∃ peak ∈ Set.Ioo (0 : ℝ) 1,
      StrictMonoOn (fun r : ℝ => profile h (2 - 2 * r)) (Set.Ioc 0 peak) ∧
      StrictAntiOn (fun r : ℝ => profile h (2 - 2 * r)) (Set.Ico peak 1) := by
  obtain ⟨t, ht, _, hbefore, hafter⟩ := profile_peak h hh
  let peak := 1 - t / 2
  have hp0 : 0 < peak := by dsimp [peak]; linarith [ht.2]
  have hp1 : peak < 1 := by dsimp [peak]; linarith [ht.1]
  have hc : Continuous (fun r : ℝ => profile h (2 - 2 * r)) := by
    unfold profile
    fun_prop
  have hd (r : ℝ) : HasDerivAt (fun r : ℝ => profile h (2 - 2 * r))
      (profileDeriv h (2 - 2 * r) * (-2)) r := by
    have hl : HasDerivAt (fun r : ℝ => 2 - 2 * r) (-2) r := by
      simpa only [Pi.sub_def, zero_sub, id_eq, mul_one] using
        (hasDerivAt_const r 2).sub ((hasDerivAt_id r).const_mul 2)
    exact (hasDerivAt_profile h (2 - 2 * r)).comp r hl
  refine ⟨peak, ⟨hp0, hp1⟩, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ioc 0 peak) hc.continuousOn
    intro r hr
    rw [interior_Ioc] at hr
    rw [(hd r).deriv]
    have hrt : t < 2 - 2 * r := by dsimp [peak] at hr; linarith [hr.2]
    have hr2 : 2 - 2 * r < 2 := by linarith [hr.1]
    have hn := hafter (2 - 2 * r) ⟨hrt, hr2⟩
    nlinarith
  · apply strictAntiOn_of_deriv_neg (convex_Ico peak 1) hc.continuousOn
    intro r hr
    rw [interior_Ico] at hr
    rw [(hd r).deriv]
    have hr0 : 0 < 2 - 2 * r := by linarith [hr.2]
    have hrt : 2 - 2 * r < t := by dsimp [peak] at hr; linarith [hr.1]
    have hn := hbefore (2 - 2 * r) ⟨hr0, hrt⟩
    nlinarith

private lemma expected_profile (h : ℕ) (hh : 1 ≤ h) (p q : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    expectedOccurrences h p q = q * profile h (2 - 2 * p) := by
  rw [expected_series h p q hp0 hp1 hq0 hq1, profile_eq h hh]
  ring

private lemma expected_peak (h : ℕ) (hh : 2 ≤ h) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ peak ∈ Set.Ioo (0 : ℝ) 1,
      MonotoneOn (fun r : ℝ => expectedOccurrences h r q) (Set.Ioc 0 peak) ∧
      AntitoneOn (fun r : ℝ => expectedOccurrences h r q) (Set.Ico peak 1) ∧
      (0 < q →
        StrictMonoOn (fun r : ℝ => expectedOccurrences h r q) (Set.Ioc 0 peak) ∧
        StrictAntiOn (fun r : ℝ => expectedOccurrences h r q) (Set.Ico peak 1)) := by
  obtain ⟨peak, hp, hmono, hanti⟩ := profile_monotonicity h hh
  have he (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
      expectedOccurrences h r q = q * profile h (2 - 2 * r) :=
    expected_profile h (by omega) r q hr0 hr1 hq0 hq1
  refine ⟨peak, hp, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    change expectedOccurrences h a q ≤ expectedOccurrences h b q
    rw [he a ha.1 (ha.2.trans_lt hp.2), he b hb.1 (hb.2.trans_lt hp.2)]
    exact mul_le_mul_of_nonneg_left (hmono.monotoneOn ha hb hab) hq0
  · intro a ha b hb hab
    change expectedOccurrences h b q ≤ expectedOccurrences h a q
    rw [he a (hp.1.trans_le ha.1) ha.2, he b (hp.1.trans_le hb.1) hb.2]
    exact mul_le_mul_of_nonneg_left (hanti.antitoneOn ha hb hab) hq0
  · intro hq
    constructor
    · intro a ha b hb hab
      change expectedOccurrences h a q < expectedOccurrences h b q
      rw [he a ha.1 (ha.2.trans_lt hp.2), he b hb.1 (hb.2.trans_lt hp.2)]
      exact mul_lt_mul_of_pos_left (hmono ha hb hab) hq
    · intro a ha b hb hab
      change expectedOccurrences h b q < expectedOccurrences h a q
      rw [he a (hp.1.trans_le ha.1) ha.2, he b (hp.1.trans_le hb.1) hb.2]
      exact mul_lt_mul_of_pos_left (hanti ha hb hab) hq

/-- Expected independent acquisitions of a specified mutation state on a full binary
lineage tree, starting from an unedited target site, with irreversible mutations.
Mutation trials have probability `p ∈ (0,1)` and independent state-choice trials have
probability `q ∈ [0,1]`. The count satisfies the depth probability, sum and geometric
formulas, the three growth regimes with leaf count `n = 2^h`, proportionality in `q`,
and an interior rise-then-fall profile in `p` for `h ≥ 2`. Monotonicity is non-strict
at `q = 0`, where the expectation is zero, and strict when `q > 0`.

Source: M. G. Jones et al., "Inference of single-cell phylogenies from lineage tracing
data using Cassiopeia", Genome Biology 21 (2020), 92, Methods, "Theoretical analysis
of parallel evolution", Equations (1)–(2), https://doi.org/10.1186/s13059-020-02000-8. -/
public theorem expected_independent_occurrences (p q : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∀ (h : ℕ) (e : Edge h),
      (noiseLaw h).real {u | Acquires p q u e} = p * q * (1 - p) ^ (depth e - 1)) ∧
    (∀ h : ℕ, expectedOccurrences h p q =
      ∑ d ∈ Finset.Icc 1 h, (2 : ℝ) ^ d * p * q * (1 - p) ^ (d - 1)) ∧
    (p ≠ 1 / 2 → ∀ h : ℕ, expectedOccurrences h p q =
      2 * p * q * ((2 - 2 * p) ^ h - 1) / (1 - 2 * p)) ∧
    (p = 1 / 2 → ∀ h : ℕ,
      expectedOccurrences h p q = 2 * p * q * h ∧
      expectedOccurrences h p q = q * h) ∧
    (1 / 2 < p → ∀ h : ℕ, expectedOccurrences h p q ≤ 2 * p * q / (2 * p - 1)) ∧
    (p = 1 / 2 → Asymptotics.IsBigO Filter.atTop
      (fun h : ℕ => expectedOccurrences h p q)
      (fun h : ℕ => Real.log ((2 : ℝ) ^ h))) ∧
    (p < 1 / 2 → Asymptotics.IsBigO Filter.atTop
      (fun h : ℕ => expectedOccurrences h p q)
      (fun h : ℕ => Real.rpow ((2 : ℝ) ^ h)
        (Real.log (2 - 2 * p) / Real.log 2))) ∧
    (∀ (h : ℕ) (q' : ℝ), 0 ≤ q' → q' ≤ 1 →
      expectedOccurrences h p q' = q' * expectedOccurrences h p 1) ∧
    (∀ h : ℕ, 2 ≤ h → ∃ peak ∈ Set.Ioo (0 : ℝ) 1,
      MonotoneOn (fun r : ℝ => expectedOccurrences h r q) (Set.Ioc 0 peak) ∧
      AntitoneOn (fun r : ℝ => expectedOccurrences h r q) (Set.Ico peak 1) ∧
      (0 < q →
        StrictMonoOn (fun r : ℝ => expectedOccurrences h r q) (Set.Ioc 0 peak) ∧
        StrictAntiOn (fun r : ℝ => expectedOccurrences h r q) (Set.Ico peak 1))) ∧
    (expectedOccurrences 1 p q = 2 * p * q ∧
      MonotoneOn (fun r : ℝ => expectedOccurrences 1 r q) (Set.Ioo 0 1) ∧
      (0 < q → StrictMonoOn (fun r : ℝ => expectedOccurrences 1 r q) (Set.Ioo 0 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h e
    exact acquisition_probability p q hp0 hp1 hq0 hq1 e
  · intro h
    exact expected_depth_sum h p q hp0 hp1 hq0 hq1
  · intro hp h
    exact expected_geometric h p q hp0 hp1 hq0 hq1 hp
  · rintro rfl h
    have he := expected_half h q hq0 hq1
    constructor
    · norm_num
      exact he
    · exact he
  · intro hp h
    exact expected_upper h p q hp0 hp1 hq0 hq1 hp
  · rintro rfl
    exact expected_half_bigO q hq0 hq1
  · intro hp
    exact expected_small_bigO p q hp0 hp1 hq0 hq1 hp
  · intro h q' hq'0 hq'1
    exact expected_proportional h p q' hp0 hp1 hq'0 hq'1
  · intro h hh
    exact expected_peak h hh q hq0 hq1
  · exact ⟨expected_one p q hp0 hp1 hq0 hq1, expected_one_monotone q hq0 hq1,
      fun hq => expected_one_strict q hq hq1⟩

end WantedExt.Biology.IndependentMutationOccurrencesWanted
