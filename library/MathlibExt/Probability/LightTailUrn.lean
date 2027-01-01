/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt

/-!
# Two-point localization in a light-tailed infinite urn scheme

For iid draws on $ℕ$ with every $p_j>0$ and $p_{j+1}/p_j$ tending to zero, with probability
tending to one all labels below the cutoff occur and none above the next label occurs.
The proof places the interface using the geometric mean of neighboring masses. It allows
nonmonotonicity among any fixed finite number of initial labels.

Ben-Hamou, Boucheron and Ohannessian, *Bernoulli* 23 (2017), Proposition 4.8 and its
proof (arXiv:1412.8652v3, pp. 20, 36), deduce the missing-mass statement from the
gap-free sample result of Grübel and Hitczenko and the adjacent-maxima result of Anderson.
-/

namespace ProbabilityTheory.LightTailUrn

open MeasureTheory Finset Filter
open scoped Topology

/-- **Observed labels of a sample.** Record the distinct natural-number labels among the first
$n$ observations. Labels start at zero and repeated draws leave the set unchanged.

Source: A. Ben-Hamou, S. Boucheron and M. I. Ohannessian, *Concentration inequalities in the
infinite urn scheme for occupancy counts and the missing mass, with applications*,
[§4.3, Proposition 4.8 and its proof](https://arxiv.org/pdf/1412.8652v3#page=20). -/
@[expose] public def occupied {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : Finset ℕ :=
  (range n).image (fun i ↦ X i ω)

private lemma tail_series (ν : Measure ℕ) [IsProbabilityMeasure ν] (k : ℕ) :
    ν.real (Set.Ici k) = ∑' j : ℕ, ν.real {k + j} := by
  have e : Set.Ici k = ⋃ j : ℕ, ({k + j} : Set ℕ) := by
    ext i; simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨i - k, by omega⟩, fun ⟨j, h⟩ ↦ by omega⟩
  have dj : Pairwise (Function.onFun Disjoint (fun j : ℕ ↦ ({k + j} : Set ℕ))) := by
    intro a b h; exact Set.disjoint_singleton.mpr (by omega)
  rw [measureReal_def, e, measure_iUnion dj (fun _ ↦ measurableSet_singleton _)]
  exact ENNReal.tsum_toReal_eq (fun j : ℕ ↦ measure_ne_top ν {k + j})

private lemma small_tail {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) {K : ℕ}
    (step : ∀ k ≥ K, p (k + 1) ≤ (1 / 2 : ℝ) * p k) {k : ℕ} (hk : K ≤ k) :
    ∑' j, p (k + j) ≤ 2 * p k := by
  have dom (j : ℕ) : p (k + j) ≤ (1 / 2 : ℝ) ^ j * p k := by
    simpa only [Nat.add_zero] using le_geom (u := fun i => p (k + i))
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) j (fun i _ => step (k + i) (hk.trans (Nat.le_add_right k i)))
  have geo := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
  have hs := geo.mul_right (p k)
  have ha := Summable.of_nonneg_of_le (fun _ ↦ (hp _).le) dom hs.summable
  exact (ha.tsum_le_tsum dom hs.summable).trans_eq (hs.tsum_eq.trans (by norm_num))

private lemma reciprocal_prefix {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) {K : ℕ}
    (step : ∀ k ≥ K, p (k + 1) ≤ (1 / 2 : ℝ) * p k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ K, (∑ j ∈ range (k + 1), (p j)⁻¹) ≤ C / p k := by
  let C := max 2 ((∑ j ∈ range (K + 1), (p j)⁻¹) * p K)
  have hc : 2 ≤ C := le_max_left ..
  refine ⟨C, by linarith, ?_⟩
  intro k hk; induction k, hk using Nat.le_induction with
  | base => exact (le_div_iff₀ (hp K)).2 (le_max_right ..)
  | succ k hk ih =>
    rw [sum_range_succ]; apply (le_div_iff₀ (hp _)).2
    calc _ ≤ (C / p k + (p (k + 1))⁻¹) * p (k + 1) :=
           mul_le_mul_of_nonneg_right (add_le_add_left ih _) (hp _).le
         _ = C * (p (k + 1) / p k) + 1 := by field_simp [(hp k).ne', (hp (k + 1)).ne']
         _ ≤ C := by
           have h := (div_le_iff₀ (hp k)).2 (step k hk)
           nlinarith [mul_nonneg (show 0 ≤ C by linarith) (sub_nonneg.mpr h)]

private lemma absent_bound {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) {n : ℕ} (hn : 0 < n) :
    (1 - x) ^ n ≤ (x⁻¹ / n) := by
  have prod : ((1 - x) * (1 + x)) ^ n ≤ 1 := by
    apply pow_le_one₀ (mul_nonneg (sub_nonneg.mpr h1) (by linarith)); nlinarith [sq_nonneg x]
  have bern := one_add_mul_le_pow (show -2 ≤ x by linarith) n
  have nn : 0 ≤ (1 - x) ^ n := pow_nonneg (sub_nonneg.mpr h1) _
  rw [mul_pow] at prod
  apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).2
  rw [← one_div, le_div_iff₀ hx]; nlinarith [mul_nonneg nn (sub_nonneg.mpr bern)]

private lemma atom_summable (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    Summable (fun j : ℕ ↦ ν.real {j}) := by
  apply ENNReal.summable_toReal
  rw [← measure_iUnion (fun i j h ↦ Set.disjoint_singleton.mpr h)
    (fun j : ℕ ↦ measurableSet_singleton j)]
  exact measure_ne_top _ _

private lemma empty_label {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℕ}
    [IsProbabilityMeasure ν] {X : ℕ → Ω → ℕ} (hi : iIndepFun X μ)
    (hx : ∀ i, MeasurePreserving (X i) μ ν) (n j : ℕ) :
    μ.real {ω | j ∉ occupied X n ω} = (1 - ν.real {j}) ^ n := by
  have ee : {ω | j ∉ occupied X n ω} = ⋂ i ∈ range n, X i ⁻¹' ({j}ᶜ : Set ℕ) := by
    ext ω; simp [occupied]
  rw [ee, measureReal_def, hi.measure_inter_preimage_eq_mul (range n)
    (fun _ _ ↦ (measurableSet_singleton j).compl), ENNReal.toReal_prod]
  simp only [fun i ↦ (hx i).measure_preimage (measurableSet_singleton j).compl.nullMeasurableSet,
    prod_const, card_range]
  rw [← measureReal_def, probReal_compl_eq_one_sub (measurableSet_singleton _)]

private lemma two_ranges {s : Finset ℕ} {k : ℕ} (lo : range k ⊆ s) (up : s ⊆ range (k + 1)) :
    s = range k ∨ s = range (k + 1) := by
  by_cases h : k ∈ s
  · right; apply le_antisymm up; rw [Finset.range_add_one]; exact insert_subset h lo
  · left; apply le_antisymm _ lo; intro i hi
    have H := mem_range.mp (up hi); have ne : i ≠ k := fun e ↦ h (e ▸ hi)
    exact mem_range.mpr (by omega)

/-- **Finite-sample error of a one-label interface.** In $n$ independent draws of law $p$,
the probability that the observed labels are neither $[0,k)$ nor $[0,k+1)$ is at most
$\sum_{j<k}(1-p_j)^n+n\,P(X\ge k+1)$. This holds even for zero masses and $n=0$.

Source: Ben-Hamou, Boucheron and Ohannessian,
[§4.3, Proposition 4.8, p. 20; proof, p. 36](https://arxiv.org/pdf/1412.8652v3#page=20),
for the limiting missing-mass localization. The explicit finite-sample estimate is proved here. -/
public theorem prob_bad_interface_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (X : ℕ → Ω → ℕ) (hi : iIndepFun X μ)
    (hx : ∀ i, MeasurePreserving (X i) μ ν) (n k : ℕ) :
    μ.real {ω | occupied X n ω ≠ range k ∧ occupied X n ω ≠ range (k + 1)} ≤
      (∑ j ∈ range k, (1 - ν.real {j}) ^ n) + n * ν.real (Set.Ici (k + 1)) := by
  have := hi.isProbabilityMeasure
  let holes (j : ℕ) := {ω | j ∉ occupied X n ω}
  let high (i : ℕ) := X i ⁻¹' Set.Ici (k + 1)
  have sub : {ω | occupied X n ω ≠ range k ∧ occupied X n ω ≠ range (k + 1)} ⊆
      (⋃ j ∈ range k, holes j) ∪ (⋃ i ∈ range n, high i) := by
    intro ω h; by_contra hn
    have h₁ : range k ⊆ occupied X n ω := by
      intro j hj; by_contra notin; exact hn (.inl (Set.mem_iUnion₂.mpr ⟨j, hj, notin⟩))
    have h₂ : occupied X n ω ⊆ range (k + 1) := by
      intro j hj; obtain ⟨i, hs, rfl⟩ := mem_image.mp hj
      apply mem_range.mpr; by_contra! large
      exact hn (.inr (Set.mem_iUnion₂.mpr ⟨i, hs, large⟩))
    exact (two_ranges h₁ h₂).elim h.1 h.2
  calc _ ≤ _ := measureReal_mono sub
       _ ≤ _ := measureReal_union_le _ _
       _ ≤ (∑ j ∈ range k, μ.real (holes j)) + ∑ i ∈ range n, μ.real (high i) :=
         add_le_add (measureReal_biUnion_finset_le ..) (measureReal_biUnion_finset_le ..)
       _ = _ := by
         have H i : μ.real (high i) = ν.real (Set.Ici (k + 1)) := by
           rw [measureReal_def, (hx i).measure_preimage measurableSet_Ici.nullMeasurableSet,
             measureReal_def]
         simp [holes, empty_label hi hx, H]

-- Cross the geometric mean of successive masses; do not assume the whole sequence is sorted.
private lemma exists_cut (p : ℕ → ℝ) (hs : Summable p) (n : ℕ) :
    ∃ k : ℕ, (n : ℝ) ^ 2 * p k * p (k + 1) ≤ 1 := by
  have lim := (hs.tendsto_atTop_zero.const_mul ((n : ℝ) ^ 2)).mul
    (hs.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1))
  have H : Tendsto (fun k ↦ (n : ℝ) ^ 2 * p k * p (k + 1)) atTop (𝓝 0) := by simpa using lim
  exact (H.eventually_le_const (by norm_num : (0 : ℝ) < 1)).exists

private lemma window (p : ℕ → ℝ) (hp : ∀ k, 0 < p k) (hs : Summable p)
    (hr : Tendsto (fun k ↦ p (k + 1) / p k) atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) * p (u n))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * p (u n + 2)) atTop (𝓝 0) := by
  classical
  let cut n := Nat.find (exists_cut p hs n)
  have grows : Tendsto cut atTop atTop := by
    apply tendsto_atTop.2; intro m
    have largeAt (i : ℕ) : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) ^ 2 * p i * p (i + 1) := by
      have pos := mul_pos (hp i) (hp (i + 1))
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
        (1 / (p i * p (i + 1))), eventually_ge_atTop 1] with n hn n1
      have h := (div_lt_iff₀ pos).mp hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast n1
      have sq : (n : ℝ) ≤ n ^ 2 := by nlinarith
      nlinarith only [h, mul_le_mul_of_nonneg_right sq pos.le]
    filter_upwards [(eventually_all_finset (range m)).2 (fun j _ ↦ largeAt j)] with n hn
    by_contra! bad
    exact (hn (cut n) (mem_range.mpr bad)).not_ge (Nat.find_spec (exists_cut p hs n))
  let u n := cut n - 1
  have ug : Tendsto u atTop atTop := by
    apply tendsto_atTop.2; intro b; filter_upwards [grows.eventually_ge_atTop (b + 1)] with n hn
    dsimp [u]; omega
  refine ⟨u, ug, ?_, ?_⟩
  · have limit : Tendsto (fun n ↦ Real.sqrt (p (u n + 1) / p (u n))) atTop (𝓝 0) := by
      simpa using (hr.comp ug).sqrt
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg zero_le_one
      (mul_nonneg (Nat.cast_nonneg n) (hp _).le)) ?_ limit
    filter_upwards [grows.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hcut hn
    have hlt : u n < cut n := by dsimp [u]; omega
    have prev := not_le.mp (Nat.find_min (exists_cut p hs n) hlt)
    have np : 0 < (n : ℝ) := by exact_mod_cast hn
    apply Real.le_sqrt_of_sq_le; rw [div_pow, one_pow]
    apply (div_le_div_iff₀ (sq_pos_of_pos (mul_pos np (hp _))) (hp _)).2
    nlinarith only [mul_le_mul_of_nonneg_right prev.le (hp (u n)).le]
  · have ug' : Tendsto (fun n ↦ u n + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp ug
    have limit : Tendsto (fun n ↦ Real.sqrt (p (u n + 2) / p (u n + 1))) atTop (𝓝 0) := by
      simpa using (hr.comp ug').sqrt
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      mul_nonneg (Nat.cast_nonneg n) (hp _).le) ?_ limit
    filter_upwards [grows.eventually_ge_atTop 1] with n hn
    have he : u n + 1 = cut n := by dsimp [u]; omega
    have h := Nat.find_spec (exists_cut p hs n)
    change (n : ℝ) ^ 2 * p (cut n) * p (cut n + 1) ≤ 1 at h
    rw [← he] at h; apply Real.le_sqrt_of_sq_le; apply (le_div_iff₀ (hp _)).2
    nlinarith only [mul_le_mul_of_nonneg_right h (hp (u n + 2)).le]

private lemma measurable_occupied {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℕ}
    (hm : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (occupied X n) := by
  apply measurable_finset_iff.mpr; intro j; apply measurableSet_setOfPred.mp
  have e : {ω | j ∈ occupied X n ω} = ⋃ i ∈ range n, X i ⁻¹' {j} := by ext; simp [occupied]
  rw [e]; exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦
    hm i (measurableSet_singleton _)

/-- **Localization of the entire occupied set.** Suppose every natural-number label has
positive probability and the ratio of consecutive probabilities tends to zero. There are
deterministic cutoffs $u_n\to\infty$ such that, with probability tending to one, the first
$n$ independent observations occupy exactly $\{0,\ldots,u_n\}$ or exactly
$\{0,\ldots,u_n+1\}$. In particular, there are no gaps before the maximum on this event.

Source: Ben-Hamou, Boucheron and Ohannessian,
[§4.3, Proposition 4.8, p. 20, and proof, p. 36](https://arxiv.org/pdf/1412.8652v3#page=36),
combine the gap-free sample theorem of Grübel and Hitczenko with the adjacent-maxima
result of Anderson. Here the conclusion for the entire set follows from a direct bound. -/
public theorem exists_occupied_two_prefixes {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (X : ℕ → Ω → ℕ) (hi : iIndepFun X μ)
    (hx : ∀ i, MeasurePreserving (X i) μ ν) (hp : ∀ k : ℕ, 0 < ν.real {k})
    (hr : Tendsto (fun k : ℕ ↦ ν.real {k + 1} / ν.real {k}) atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ Tendsto (fun n ↦ μ.real {ω |
      occupied X n ω = range (u n + 1) ∨ occupied X n ω = range (u n + 2)}) atTop (𝓝 1) := by
  have := hi.isProbabilityMeasure
  let p (k : ℕ) := ν.real {k}
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hr.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  have step (k) (hk : K ≤ k) : p (k + 1) ≤ (1 / 2 : ℝ) * p k := (div_le_iff₀ (hp _)).mp (hK k hk)
  obtain ⟨C, _, pref⟩ := reciprocal_prefix hp step
  obtain ⟨u, grow, lo, up⟩ := window p hp (atom_summable ν) hr
  refine ⟨u, grow, ?_⟩
  let good n := {ω | occupied X n ω = range (u n + 1) ∨ occupied X n ω = range (u n + 2)}
  have hm n : MeasurableSet (good n) :=
    (measurable_occupied (fun i ↦ (hx i).measurable) n)
      ((measurableSet_singleton (range (u n + 1))).union (measurableSet_singleton _))
  have lim : Tendsto (fun n ↦ μ.real (good n)ᶜ) atTop (𝓝 0) := by
    have bar := (lo.const_mul C).add (up.const_mul 2)
    have H : Tendsto (fun n : ℕ ↦ C * (1 / (n * p (u n))) + 2 * ((n : ℝ) * p (u n + 2)))
        atTop (𝓝 0) := by simpa using bar
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ H
    filter_upwards [grow.eventually_ge_atTop K, eventually_ge_atTop 1] with n hn n1
    have np : 0 < (n : ℝ) := by exact_mod_cast n1
    have e : (good n)ᶜ =
        {ω | occupied X n ω ≠ range (u n + 1) ∧ occupied X n ω ≠ range (u n + 2)} := by
      ext; simp [good]
    rw [e]; apply (prob_bad_interface_le ν X hi hx n (u n + 1)).trans
    have bot : ∑ j ∈ range (u n + 1), (1 - p j) ^ n ≤ C * (1 / (n * p (u n))) := by
      calc _ ≤ ∑ j ∈ range (u n + 1), (p j)⁻¹ / n := sum_le_sum fun j _ ↦
                  absent_bound (hp j) (by exact measureReal_le_one) n1
           _ = (∑ j ∈ range (u n + 1), (p j)⁻¹) / n := by rw [div_eq_mul_inv, sum_mul]; rfl
           _ ≤ (C / p (u n)) / n := div_le_div_of_nonneg_right (pref _ hn) np.le
           _ = _ := by ring
    have top : ν.real (Set.Ici (u n + 2)) ≤ 2 * p (u n + 2) := by
      rw [tail_series]; exact small_tail hp step (by omega)
    exact add_le_add bot (by nlinarith only [mul_le_mul_of_nonneg_left top np.le])
  have A := (tendsto_const_nhds (x := (1 : ℝ))).sub lim
  simpa only [probReal_compl_eq_one_sub (hm _), sub_sub_cancel, sub_zero] using A

/-- **Two-point localization of the missing mass.** In independent sampling from a positive
law on the natural numbers with $p_{k+1}/p_k\to0$, there is a deterministic $u_n\to\infty$
such that the missing mass is exactly $P(X>u_n)$ or $P(X>u_n+1)$ with probability tending
to one. No scaling or approximation of the two values is involved.

Source: Ben-Hamou, Boucheron and Ohannessian,
[§4.3, Proposition 4.8, p. 20; proof, p. 36](https://arxiv.org/pdf/1412.8652v3#page=20). -/
public theorem missingMass_two_tails {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (X : ℕ → Ω → ℕ) (hi : iIndepFun X μ)
    (hx : ∀ i, MeasurePreserving (X i) μ ν) (hp : ∀ k : ℕ, 0 < ν.real {k})
    (hr : Tendsto (fun k : ℕ ↦ ν.real {k + 1} / ν.real {k}) atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ Tendsto (fun n ↦ μ.real {ω |
      ν.real (occupied X n ω : Set ℕ)ᶜ ∈
        ({ν.real (Set.Ioi (u n)), ν.real (Set.Ioi (u n + 1))} : Set ℝ)})
        atTop (𝓝 1) := by
  have := hi.isProbabilityMeasure
  obtain ⟨u, hu, h⟩ := exists_occupied_two_prefixes ν X hi hx hp hr
  refine ⟨u, hu, tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_
    (fun _ ↦ measureReal_le_one)⟩
  intro n; refine measureReal_mono ?_ (measure_ne_top μ _); intro ω hw
  have tail (j : ℕ) : (range (j + 1) : Set ℕ)ᶜ = Set.Ioi j := by ext; simp
  change ν.real (occupied X n ω : Set ℕ)ᶜ = _ ∨ ν.real (occupied X n ω : Set ℕ)ᶜ = _
  rcases hw with E | E
  · left; rw [E, tail]
  · right; rw [E, tail (u n + 1)]

open Classical in
/-- **Mixing weights for the two candidate occupied sets.** For $n$ independent draws from
the same law $p$, at an interface $k$, approximate the law of the observed set by the two
prefixes $[0,k)$ and $[0,k+1)$, with respective masses
$(1-p_k)^n$ and $1-(1-p_k)^n$. For every family of sets, its probability differs from this
mixture by at most the probability that the observed set is neither prefix. The same bound
works for every family, even if the family changes with the sample size.

Sources:
- Ben-Hamou, Boucheron and Ohannessian, [proof of Proposition 4.8, p. 36](https://arxiv.org/pdf/1412.8652v3#page=36), for the limiting two-point localization.
- A. Ottolini, [*Oscillations for order statistics of some discrete processes*, Theorem 1.1](https://arxiv.org/pdf/2010.09071#page=2), gives asymptotic weights for the adjacent maxima. Here the bound is finite-sample and concerns every event of the entire observed set. -/
public theorem event_sub_two_prefix_mixture_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (X : ℕ → Ω → ℕ) (hi : iIndepFun X μ)
    (hx : ∀ i, MeasurePreserving (X i) μ ν) (n k : ℕ) (A : Set (Finset ℕ)) :
    let w := (1 - ν.real {k}) ^ n
    |μ.real {ω | occupied X n ω ∈ A} - ((if range k ∈ A then w else 0) +
      (if range (k + 1) ∈ A then 1 - w else 0))| ≤
        μ.real {ω | occupied X n ω ≠ range k ∧ occupied X n ω ≠ range (k + 1)} := by
  classical
  have := hi.isProbabilityMeasure
  let L := {ω | k ∉ occupied X n ω}
  let bad := {ω | occupied X n ω ≠ range k ∧ occupied X n ω ≠ range (k + 1)}
  let E := {ω | occupied X n ω ∈ A}
  let D := {ω | (if ω ∈ L then range k else range (k + 1)) ∈ A}
  have ho := measurable_occupied (fun i ↦ (hx i).measurable) n
  have mL : MeasurableSet L := ho (measurableSet_notMem_finset k)
  have mD : μ.real D = (if range k ∈ A then (1 - ν.real {k}) ^ n else 0) +
      (if range (k + 1) ∈ A then 1 - (1 - ν.real {k}) ^ n else 0) := by
    have m : μ.real L = (1 - ν.real {k}) ^ n := empty_label hi hx n k
    by_cases h : range k ∈ A <;> by_cases h' : range (k + 1) ∈ A
    · have e : D = Set.univ := by ext ω; by_cases t : ω ∈ L <;> simp [D, t, h, h']
      simp [e, h, h']
    · have e : D = L := by ext ω; by_cases t : ω ∈ L <;> simp [D, t, h, h']
      simp [e, h, h', m]
    · have e : D = Lᶜ := by ext ω; by_cases t : ω ∈ L <;> simp [D, t, h, h']
      simp [e, h, h', probReal_compl_eq_one_sub mL, m]
    · have e : D = ∅ := by ext ω; by_cases t : ω ∈ L <;> simp [D, t, h, h']
      simp [e, h, h']
  have agree (ω) (h : ω ∉ bad) : ω ∈ E ↔ ω ∈ D := by
    have cases' : occupied X n ω = range k ∨ occupied X n ω = range (k + 1) := by
      by_cases e : occupied X n ω = range k
      · exact .inl e
      · exact .inr (of_not_not fun z ↦ h ⟨e, z⟩)
    rcases cases' with H | H <;> simp [L, E, D, H]
  dsimp only; rw [← mD]; change |μ.real E - μ.real D| ≤ μ.real bad
  have hE : MeasurableSet E := ho A.to_countable.measurableSet
  have hD : MeasurableSet D := (Measurable.ite mL measurable_const measurable_const)
    A.to_countable.measurableSet
  refine (abs_measureReal_sub_le_measureReal_symmDiff hE.nullMeasurableSet
    hD.nullMeasurableSet).trans (measureReal_mono ?_)
  intro ω h; by_contra hgood
  exact (Set.mem_symmDiff.mp h).elim (fun z ↦ z.2 ((agree ω hgood).mp z.1))
    (fun z ↦ z.2 ((agree ω hgood).mpr z.1))

end ProbabilityTheory.LightTailUrn
