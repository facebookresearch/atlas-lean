/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Exponential
import MathlibExt.Geometry.Euclidean.SimplexVolumeDeterminant
import Mathlib.Tactic

/-!
# The number of uniform draws until their sum exceeds one has mean e

Draw numbers uniformly in $[0, 1]$, independently, until their sum exceeds $1$. How many draws are
needed on average? The answer is $e = 2.718\ldots$. The first $n$ draws sum to at most $1$ with
probability $1/n!$, the volume of the corner $\{x \ge 0,\ x_1 + \dots + x_n \le 1\}$ of the unit
cube, and the mean number of draws is the sum $\sum_{n \ge 0} 1/n! = e$ of these probabilities.

* `drawsToExceedOne`: the number of draws until the sum exceeds $1$, and $0$ when it never does.
* `volume_sum_le_one`: for every $n$, $n$ independent uniform draws in $[0, 1]$ sum to at most $1$
  with probability $1/n!$.
* `infinitePi_exists_one_lt_sum`: along an infinite sequence of independent uniform draws in
  $[0, 1]$, the sum exceeds $1$ with probability $1$.
* `measureReal_drawsToExceedOne_eq`: for $n \ge 1$, along such a sequence, exactly $n$ draws are
  needed with probability $(n - 1)/n!$.
* `integral_drawsToExceedOne`: along such a sequence, the mean number of draws is $e$.

**Reading.** Exactly $2$ draws are needed with probability $1/2$, exactly $3$ with probability $1/3$
and exactly $4$ with probability $1/8$; the mean number of draws lies between $2.71$ and $2.72$
(tests).

## References

* K. G. Russell, *Estimating the value of e by simulation*, The American Statistician 45 (1991).
-/

@[expose] public section

namespace MathlibExt.Probability.SumOfUniformsExceedsOne

open MeasureTheory Finset
open scoped unitInterval ENNReal

/-- **The number of draws until the sum exceeds $1$.** For a sequence $u_0, u_1, \dots$ of numbers
in $[0, 1]$, the least $n$ with $u_0 + \dots + u_{n-1} > 1$, and $0$ when no such $n$ exists, as for
Lean's infimum of the empty set of natural numbers.

Source: introduced here, as notation, for the number of draws of K. G. Russell, *Estimating the
value of e by simulation*, The American Statistician 45 (1991). -/
noncomputable def drawsToExceedOne (ω : ℕ → I) : ℕ :=
  sInf {n | 1 < ∑ i ∈ range n, (ω i : ℝ)}

-- The corner `{y ≥ 0, ∑ y ≤ 1}` of the unit cube.
private def corner (n : ℕ) : Set (Fin n → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}

-- The vertices `0, e_1, …, e_n` of the corner.
private noncomputable def vertex (n : ℕ) : Fin (n + 1) → (Fin n → ℝ) :=
  Fin.cases 0 fun j => Pi.single j 1

-- The corner is the convex hull of its vertices.
private lemma corner_eq_convexHull (n : ℕ) :
    corner n = convexHull ℝ (Set.range (vertex n)) := by
  apply Set.Subset.antisymm
  · intro y hy
    let w : Fin (n + 1) → ℝ := Fin.cases (1 - ∑ i, y i) y
    have hw0 : ∀ i ∈ (univ : Finset (Fin (n + 1))), 0 ≤ w i := by
      intro i _
      cases i using Fin.cases with
      | zero => simpa [w] using hy.2
      | succ j => simpa [w] using hy.1 j
    have hw1 : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_succ]
    have hc : (univ : Finset (Fin (n + 1))).centerMass w (vertex n) = y := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      ext k
      simp [w, vertex, Fin.sum_univ_succ, Pi.single_apply]
    rw [← hc]
    exact Finset.centerMass_mem_convexHull _ hw0 (by rw [hw1]; norm_num)
      fun i _ => Set.mem_range_self i
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => simp [corner, vertex]
      | succ j =>
        refine ⟨fun k => ?_, ?_⟩
        · simp only [vertex, Fin.cases_succ, Pi.single_apply]
          split_ifs <;> norm_num
        · simp [vertex]
    · intro x hx z hz a b ha hb hab
      refine ⟨fun i => ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [hx.1 i, hz.1 i]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
        nlinarith [hx.2, hz.2]

-- The corner has volume `1/n!`.
private lemma volume_corner (n : ℕ) : volume (corner n) = (n.factorial : ℝ≥0∞)⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : corner 0 = Set.univ := by
      ext y
      simp [corner]
    rw [this, volume_pi, Measure.pi_univ]
    simp
  · rw [corner_eq_convexHull, MeasureTheory.volume_convexHull_fin_succ_eq_det hn]
    have hM : (Matrix.of fun i j : Fin n => vertex n j.succ i - vertex n 0 i) = 1 := by
      ext i j
      simp [vertex, Pi.single_apply, Matrix.one_apply]
    rw [hM, Matrix.det_one, abs_one, ENNReal.ofReal_one, one_div]

-- A sum of draws is measurable.
private lemma measurableSet_sum_le {ι : Type*} [Fintype ι] (c : ℝ) :
    MeasurableSet {x : ι → I | ∑ i, (x i : ℝ) ≤ c} :=
  measurableSet_le (Finset.measurable_sum _ fun i _ =>
    measurable_subtype_coe.comp (measurable_pi_apply i)) measurable_const

/-- **For every $n$, $n$ independent uniform draws in $[0, 1]$ sum to at most $1$ with probability
$1/n!$.** For every natural number $n$, the uniform law on $[0, 1]^n$ gives the set of points $x$
with $x_1 + \dots + x_n \le 1$ the measure $1/n!$; for $n = 0$ this set is the whole one-point
space.

Source: in substance, K. G. Russell, *Estimating the value of e by simulation*, The American
Statistician 45 (1991). Derived here: the statement in this form. -/
theorem volume_sum_le_one (n : ℕ) :
    (volume : Measure (Fin n → I)) {x | ∑ i, (x i : ℝ) ≤ 1} = (n.factorial : ℝ≥0∞)⁻¹ := by
  have hmp : MeasurePreserving (fun (x : Fin n → I) (i : Fin n) => (x i : ℝ))
      (volume : Measure (Fin n → I)) (Measure.pi fun _ => volume.restrict unitInterval) :=
    measurePreserving_pi _ _ fun _ => unitInterval.measurePreserving_coe
  have hT : MeasurableSet {y : Fin n → ℝ | ∑ i, y i ≤ 1} :=
    measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const
  have hpre : (fun (x : Fin n → I) (i : Fin n) => (x i : ℝ)) ⁻¹' {y | ∑ i, y i ≤ 1} =
      {x | ∑ i, (x i : ℝ) ≤ 1} := rfl
  rw [← hpre, hmp.measure_preimage hT.nullMeasurableSet, ← Measure.restrict_pi_pi,
    Measure.restrict_apply hT, ← volume_pi, ← volume_corner]
  congr 1
  ext y
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ_pi, unitInterval, Set.mem_Icc,
    corner]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => (h2 i).1, h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun i => ⟨h1 i, ?_⟩⟩
    calc y i = ∑ j ∈ {i}, y j := by simp
      _ ≤ ∑ j, y j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => h1 j
      _ ≤ 1 := h2

-- The law of `n` independent uniform draws indexed by any finite type.
private lemma volume_sum_le_one_fintype (ι : Type*) [Fintype ι] :
    (volume : Measure (ι → I)) {x | ∑ i, (x i : ℝ) ≤ 1} =
      ((Fintype.card ι).factorial : ℝ≥0∞)⁻¹ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : ι => I) e
  rw [← hmp.measure_preimage (measurableSet_sum_le 1).nullMeasurableSet, ← volume_sum_le_one]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, MeasurableEquiv.coe_piCongrLeft]
  rw [← e.sum_comp]
  simp only [Equiv.piCongrLeft_apply_apply]

-- The sum of the first `n` draws.
private noncomputable def partialSum (ω : ℕ → I) (n : ℕ) : ℝ := ∑ i ∈ range n, (ω i : ℝ)

-- The event that the first `n` draws sum to at most `1`.
private def below (n : ℕ) : Set (ℕ → I) := {ω | partialSum ω n ≤ 1}

-- The partial sums grow.
private lemma partialSum_mono (ω : ℕ → I) {k n : ℕ} (h : k ≤ n) :
    partialSum ω k ≤ partialSum ω n :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => (ω i).2.1

-- The event `below n` is measurable.
private lemma measurableSet_below (n : ℕ) : MeasurableSet (below n) :=
  measurableSet_le (Finset.measurable_sum _ fun i _ =>
    measurable_subtype_coe.comp (measurable_pi_apply i)) measurable_const

-- The event `below n` has probability `1/n!`.
private lemma infinitePi_below (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) (below n) =
      (n.factorial : ℝ≥0∞)⁻¹ := by
  have hS : below n = MeasureTheory.cylinder (range n)
      {x : (range n) → I | ∑ i, (x i : ℝ) ≤ 1} := by
    ext ω
    simp only [below, partialSum, MeasureTheory.cylinder, Set.mem_preimage, Set.mem_ofPred_eq,
      Finset.restrict]
    rw [← Finset.sum_coe_sort (range n)]
  rw [hS, Measure.infinitePi_cylinder _ (measurableSet_sum_le 1), ← volume_pi,
    volume_sum_le_one_fintype, Fintype.card_coe, card_range]

-- The draws never exceed `1` with probability `0`.
private lemma infinitePi_iInter_below :
    (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) (⋂ n, below n) = 0 := by
  have hanti : Antitone below := fun k n h ω hω => (partialSum_mono ω h).trans hω
  rw [hanti.measure_iInter (fun n => (measurableSet_below n).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  simp_rw [infinitePi_below]
  refine le_antisymm (le_of_forall_gt fun ε hε => ?_) zero_le
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  refine (iInf_le _ n).trans_lt (lt_of_le_of_lt ?_ hn)
  gcongr
  exact_mod_cast Nat.self_le_factorial n

-- The event that the draws exceed `1` is the complement of `⋂ n, below n`.
private lemma exceeds_eq :
    {ω : ℕ → I | ∃ n, 1 < ∑ i ∈ range n, (ω i : ℝ)} = (⋂ n, below n)ᶜ := by
  ext ω
  simp [below, partialSum]

/-- **Along an infinite sequence of independent uniform draws in $[0, 1]$, the sum exceeds $1$ with
probability $1$.** Under the infinite product of uniform laws on $[0, 1]$, the set of sequences
$u_0, u_1, \dots$ with $u_0 + \dots + u_{n-1} > 1$ for some $n$ has measure $1$.

Source: in substance, K. G. Russell, *Estimating the value of e by simulation*, The American
Statistician 45 (1991). Derived here: the statement. -/
theorem infinitePi_exists_one_lt_sum :
    (Measure.infinitePi fun _ : ℕ => (volume : Measure I))
      {ω | ∃ n, 1 < ∑ i ∈ range n, (ω i : ℝ)} = 1 := by
  rw [exceeds_eq, prob_compl_eq_one_sub (MeasurableSet.iInter measurableSet_below),
    infinitePi_iInter_below, tsub_zero]

-- More than `k` draws are needed exactly when the first `k` draws sum to at most `1` and the
-- draws exceed `1` at some point.
private lemma lt_drawsToExceedOne_iff (ω : ℕ → I) (k : ℕ) :
    k < drawsToExceedOne ω ↔ ω ∈ below k ∧ ∃ n, 1 < ∑ i ∈ range n, (ω i : ℝ) := by
  constructor
  · intro hk
    have hne : {n | 1 < ∑ i ∈ range n, (ω i : ℝ)}.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      simp [drawsToExceedOne, h] at hk
    refine ⟨?_, hne⟩
    have := Nat.notMem_of_lt_sInf hk
    simpa [below, partialSum] using this
  · rintro ⟨hb, hne⟩
    by_contra hk
    rw [not_lt] at hk
    have hmem := Nat.sInf_mem (show Set.Nonempty {n | 1 < ∑ i ∈ range n, (ω i : ℝ)} from hne)
    have : partialSum ω (drawsToExceedOne ω) ≤ 1 := (partialSum_mono ω hk).trans hb
    exact absurd hmem (not_lt.2 this)

-- Exactly `n ≥ 1` draws are needed on `below (n - 1) \ below n`.
private lemma drawsToExceedOne_eq_iff (ω : ℕ → I) {n : ℕ} (hn : 1 ≤ n) :
    drawsToExceedOne ω = n ↔ ω ∈ below (n - 1) \ below n := by
  have h1 := lt_drawsToExceedOne_iff ω (n - 1)
  have h2 := lt_drawsToExceedOne_iff ω n
  constructor
  · intro h
    have hlt : n - 1 < drawsToExceedOne ω := by omega
    refine ⟨(h1.1 hlt).1, fun hb => ?_⟩
    have := h2.2 ⟨hb, (h1.1 hlt).2⟩
    omega
  · rintro ⟨hb, hnb⟩
    have hex : ∃ m, 1 < ∑ i ∈ range m, (ω i : ℝ) := ⟨n, by simpa [below, partialSum] using hnb⟩
    have hlt := h1.2 ⟨hb, hex⟩
    have hge : ¬ n < drawsToExceedOne ω := fun h => hnb (h2.1 h).1
    omega

/-- **For $n \ge 1$, along an infinite sequence of independent uniform draws in $[0, 1]$, exactly
$n$ draws are needed with probability $(n - 1)/n!$.** Under the infinite product of uniform laws on
$[0, 1]$, for $n \ge 1$, the number of draws until the sum exceeds $1$ equals $n$ with probability
$(n - 1)/n!$.

Source: in substance, K. G. Russell, *Estimating the value of e by simulation*, The American
Statistician 45 (1991). Derived here: the statement. -/
theorem measureReal_drawsToExceedOne_eq {n : ℕ} (hn : 1 ≤ n) :
    (Measure.infinitePi fun _ : ℕ => (volume : Measure I)).real
      {ω | drawsToExceedOne ω = n} = ((n : ℝ) - 1) / n.factorial := by
  have hset : {ω | drawsToExceedOne ω = n} = below (n - 1) \ below n := by
    ext ω
    exact drawsToExceedOne_eq_iff ω hn
  have hsub : below n ⊆ below (n - 1) := fun ω hω =>
    (partialSum_mono ω (Nat.sub_le n 1)).trans hω
  rw [hset, measureReal_sdiff hsub (measurableSet_below n), measureReal_def, measureReal_def,
    infinitePi_below, infinitePi_below]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.factorial_succ]
  push_cast
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Along an infinite sequence of independent uniform draws in $[0, 1]$, the mean number of draws
until the sum exceeds $1$ is $e$.** Under the infinite product of uniform laws on $[0, 1]$, the
number of draws until the sum exceeds $1$ has mean $e$.

Source: in substance, K. G. Russell, *Estimating the value of e by simulation*, The American
Statistician 45 (1991). Derived here: the statement. -/
theorem integral_drawsToExceedOne :
    ∫ ω, (drawsToExceedOne ω : ℝ) ∂(Measure.infinitePi fun _ : ℕ => (volume : Measure I)) =
      Real.exp 1 := by
  set P := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  have hA : MeasurableSet {ω : ℕ → I | ∃ n, 1 < ∑ i ∈ range n, (ω i : ℝ)} := by
    rw [exceeds_eq]
    exact (MeasurableSet.iInter measurableSet_below).compl
  have hgt : ∀ k, {ω | k < drawsToExceedOne ω} =
      below k ∩ {ω : ℕ → I | ∃ n, 1 < ∑ i ∈ range n, (ω i : ℝ)} := by
    intro k
    ext ω
    exact lt_drawsToExceedOne_iff ω k
  have hmeas : ∀ k, MeasurableSet {ω | k < drawsToExceedOne ω} := fun k => by
    rw [hgt k]
    exact (measurableSet_below k).inter hA
  have hPk : ∀ k, P {ω | k < drawsToExceedOne ω} = (k.factorial : ℝ≥0∞)⁻¹ := by
    intro k
    rw [hgt k, measure_inter_conull, infinitePi_below]
    rw [exceeds_eq, compl_compl]
    exact infinitePi_iInter_below
  -- the number of draws is the sum over `k` of the indicators of `k < N`
  have hsum : ∀ ω, (drawsToExceedOne ω : ℝ≥0∞) =
      ∑' k, ({ω | k < drawsToExceedOne ω}).indicator 1 ω := by
    intro ω
    rw [tsum_eq_sum (s := range (drawsToExceedOne ω))]
    · have : ∀ k ∈ range (drawsToExceedOne ω),
          ({ω' | k < drawsToExceedOne ω'}).indicator (1 : (ℕ → I) → ℝ≥0∞) ω = 1 := by
        intro k hk
        rw [Set.indicator_of_mem (show ω ∈ {ω' | k < drawsToExceedOne ω'} from mem_range.1 hk),
          Pi.one_apply]
      rw [Finset.sum_congr rfl this]
      simp
    · intro k hk
      simp only [mem_range, not_lt] at hk
      simp [not_lt.2 hk]
  have hlint : ∫⁻ ω, (drawsToExceedOne ω : ℝ≥0∞) ∂P = ENNReal.ofReal (Real.exp 1) := by
    simp_rw [hsum]
    rw [lintegral_tsum fun k => (measurable_one.indicator (hmeas k)).aemeasurable]
    simp_rw [lintegral_indicator_one (hmeas _), hPk]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div,
      ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (Real.summable_pow_div_factorial 1)]
    congr 1
    ext k
    rw [one_pow, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  have hNm : Measurable fun ω => drawsToExceedOne ω := by
    refine measurable_to_countable' fun n => ?_
    rcases n with _ | n
    · have : (fun ω => drawsToExceedOne ω) ⁻¹' {0} = {ω | 0 < drawsToExceedOne ω}ᶜ := by
        ext ω
        simp
      rw [this]
      exact (hmeas 0).compl
    · have : (fun ω => drawsToExceedOne ω) ⁻¹' {n + 1} =
          {ω | n < drawsToExceedOne ω} ∩ {ω | n + 1 < drawsToExceedOne ω}ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_compl_iff, not_lt]
        omega
      rw [this]
      exact (hmeas n).inter (hmeas (n + 1)).compl
  have hNr : Measurable fun ω => (drawsToExceedOne ω : ℝ) := measurable_from_nat.comp hNm
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => by positivity)
    hNr.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_natCast]
  rw [hlint, ENNReal.toReal_ofReal (Real.exp_pos 1).le]

end MathlibExt.Probability.SumOfUniformsExceedsOne
