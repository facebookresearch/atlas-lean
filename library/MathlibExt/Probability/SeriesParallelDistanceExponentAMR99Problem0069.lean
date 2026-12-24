/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Analysis.Subadditive
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The distance exponent of the random series-parallel graph

Submultiplicativity of the expected distance gives its logarithmic growth exponent. At the
critical parameter, comparison with a uniform law on dyadic scales gives exponent zero.
On the supercritical side, binomial power series bound the distribution function and tail.
The convolution estimates involve the sum of the reciprocal squares, giving the limit
`π / √6` of the exponent divided by the square root of the distance from criticality.


## Attribution
Source: I. Benjamini, Euclidean vs. graph metric, in Erdős Centennial (Bolyai Soc. Math. Stud. 25,
Springer 2013), Question 9.6, PDF p. 18. UnsolvedMath record UM-10000069 (`AMR-099-0069`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Probability.SeriesParallelDistanceExponentAMR99Problem0069Wanted

open Filter Topology

/-- The law of `D_n(p)`, the graph distance between the two extremal vertices of the Hambly-Jordan
random series-parallel graph after `n` steps (every edge is replaced independently by two edges in
series with probability `p`, by two parallel edges otherwise): `D_0 = 1` and
`D_{n+1} = (D_n + D_n') E_n + min (D_n, D_n') (1 - E_n)` for independent copies `D_n, D_n'` and an
independent Bernoulli(`p`) variable `E_n` with `E_n = 1`
(probability `p`) is the series case. The parameter is clamped to `[0, 1]`. -/
noncomputable def distanceLaw (p : ℝ) : ℕ → MeasureTheory.Measure ℕ
  | 0 => MeasureTheory.Measure.dirac 1
  | n + 1 =>
    (ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p)).bind fun e =>
      (distanceLaw p n).bind fun a =>
        (distanceLaw p n).map fun b => if e then a + b else min a b

/-- The expectation `E[D_n(p)]` of the extremal distance after `n` steps. -/
noncomputable def expectedDistance (p : ℝ) (n : ℕ) : ℝ :=
  (∫⁻ k, (k : ENNReal) ∂distanceLaw p n).toReal

/-- Benjamini's Question 9.6 (Euclidean vs. graph metric): the growth exponent
`α(p) = lim_n (1/n) log E[D_n(p)]` exists for every
`p ∈ [0, 1]`, it vanishes at `p = 1/2` (so `δ(1/2) = 0`), and `α(1/2 + ε) / √ε → π / √6` as
`ε → 0+`. -/
def seriesParallelDistanceExponent : Prop :=
  ∃ α : ℝ → ℝ,
    (∀ p ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => Real.log (expectedDistance p n) / n) atTop (𝓝 (α p))) ∧
    α (1 / 2) = 0 ∧
    Tendsto (fun ε : ℝ => α (1 / 2 + ε) / Real.sqrt ε) (𝓝[>] 0) (𝓝 (Real.pi / Real.sqrt 6))

open MeasureTheory
open scoped ENNReal NNReal

private noncomputable abbrev coin (p : ℝ) :=
  ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p)

private def combine {α : Type*} [Add α] [Min α] (e : Bool) (a b : α) : α :=
  if e then a + b else min a b

private lemma lintegral_step (p : ℝ) (n : ℕ) (f : ℕ → ℝ≥0∞) :
    ∫⁻ x, f x ∂distanceLaw p (n + 1) =
      ∫⁻ e, ∫⁻ a, ∫⁻ b, f (combine e a b) ∂distanceLaw p n ∂distanceLaw p n ∂coin p := by
  simp only [distanceLaw, combine, coin, Measure.lintegral_bind Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable,
    lintegral_map Measurable.of_discrete Measurable.of_discrete]

private instance instDistanceProbability (p : ℝ) (n : ℕ) :
    IsProbabilityMeasure (distanceLaw p n) := by
  induction n with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ n ih =>
    have h := lintegral_step p n (fun _ => 1)
    simpa [isProbabilityMeasure_iff] using h

private lemma support_bounds (p : ℝ) (n : ℕ) :
    ∀ (f : ℕ → ℝ≥0∞) (l u : ℝ≥0∞),
      (∀ k, 1 ≤ k → k ≤ 2 ^ n → f k ∈ Set.Icc l u) →
        ∫⁻ k, f k ∂distanceLaw p n ∈ Set.Icc l u := by
  induction n with
  | zero =>
    intro f l u h
    simpa [distanceLaw] using h 1 le_rfl (by simp)
  | succ n ih =>
    intro f l u h
    rw [lintegral_step]
    have hb (e : Bool) :
        (∫⁻ a, ∫⁻ b, f (combine e a b) ∂distanceLaw p n ∂distanceLaw p n) ∈ Set.Icc l u := by
      apply ih
      intro a ha ha'
      apply ih
      intro b hb hb'
      apply h <;> cases e <;> simp [combine, pow_succ] <;> omega
    constructor
    · simpa using lintegral_mono (μ := coin p) (fun e => (hb e).1)
    · simpa using lintegral_mono (μ := coin p) (fun e => (hb e).2)

private noncomputable abbrev mean (p : ℝ) (n : ℕ) := ∫⁻ k, (k : ℝ≥0∞) ∂distanceLaw p n

private lemma mean_bounds (p : ℝ) (n : ℕ) : mean p n ∈ Set.Icc 1 (2 ^ n) := by
  apply support_bounds
  intro k hk hk'
  exact ⟨by exact_mod_cast hk, by exact_mod_cast hk'⟩

private lemma mean_ne_top (p : ℝ) (n : ℕ) : mean p n ≠ ⊤ :=
  ((mean_bounds p n).2.trans_lt (by finiteness)).ne

private lemma expectedDistance_one_le (p : ℝ) (n : ℕ) : 1 ≤ expectedDistance p n := by
  simpa [expectedDistance] using ENNReal.toReal_mono (mean_ne_top p n) (mean_bounds p n).1

-- Fixing one child in a sum or a minimum preserves the family of truncated shifts.
-- This allows the two independent child laws to be compared one at a time.
private def IsTruncatedShift (f : ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∃ a b, ∀ x, f x = min (x + a) b

private lemma truncated_mono {f : ℝ≥0∞ → ℝ≥0∞} (hf : IsTruncatedShift f) : Monotone f := by
  obtain ⟨a, b, h⟩ := hf
  intro x y hxy
  simpa only [h] using min_le_min_right b (add_le_add_left hxy a)

private lemma truncated_average (μ : Measure ℕ) [IsProbabilityMeasure μ] (X : ℕ → ℝ≥0∞)
    {f : ℝ≥0∞ → ℝ≥0∞} (hf : IsTruncatedShift f) :
    (∫⁻ i, f (X i) ∂μ) ≤ f (∫⁻ i, X i ∂μ) := by
  obtain ⟨a, b, h⟩ := hf
  simp only [h]
  apply le_min
  · calc
      _ ≤ ∫⁻ i, X i + a ∂μ := lintegral_mono fun _ => min_le_left _ _
      _ = _ := by rw [lintegral_add_left Measurable.of_discrete]; simp
  · simpa using lintegral_mono (μ := μ) (fun i => min_le_right (X i + a) b)

private lemma truncated_combine (e : Bool) (z : ℝ≥0∞) {f : ℝ≥0∞ → ℝ≥0∞}
    (hf : IsTruncatedShift f) : IsTruncatedShift (fun x => f (combine e x z)) := by
  obtain ⟨a, b, h⟩ := hf
  cases e with
  | true => exact ⟨z + a, b, fun x => by simp [h, combine, add_assoc]⟩
  | false =>
    exact ⟨a, min (z + a) b, fun x => by simp [h, combine, ← min_add_add_right, min_assoc]⟩

private lemma swap_integrals (μ ν : Measure ℕ) [SFinite μ] [SFinite ν] (g : ℕ → ℕ → ℝ≥0∞) :
    (∫⁻ x, ∫⁻ y, g x y ∂ν ∂μ) = ∫⁻ y, ∫⁻ x, g x y ∂μ ∂ν :=
  lintegral_lintegral_swap Measurable.of_discrete.aemeasurable

private lemma compare_pairs (e : Bool) (μ ν : Measure ℕ) [SFinite μ] [SFinite ν]
    (X Y : ℕ → ℝ≥0∞)
    (h : ∀ f, IsTruncatedShift f → (∫⁻ x, f (X x) ∂μ) ≤ ∫⁻ y, f (Y y) ∂ν)
    (f : ℝ≥0∞ → ℝ≥0∞) (hf : IsTruncatedShift f) :
    (∫⁻ x, ∫⁻ y, f (combine e (X x) (X y)) ∂μ ∂μ) ≤
      ∫⁻ x, ∫⁻ y, f (combine e (Y x) (Y y)) ∂ν ∂ν := by
  have hr (z : ℝ≥0∞) : IsTruncatedShift (fun x => f (combine e z x)) := by
    simpa only [combine, add_comm z, min_comm z] using truncated_combine e z hf
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, f (combine e (X x) (Y y)) ∂ν ∂μ :=
      lintegral_mono fun x => h _ (hr (X x))
    _ = ∫⁻ y, ∫⁻ x, f (combine e (X x) (Y y)) ∂μ ∂ν := swap_integrals μ ν _
    _ ≤ ∫⁻ y, ∫⁻ x, f (combine e (Y x) (Y y)) ∂ν ∂ν :=
      lintegral_mono fun y => h _ (truncated_combine e (Y y) hf)
    _ = _ := swap_integrals ν ν _

private lemma scale_combine (e : Bool) (c : ℝ≥0∞) (a b : ℕ) :
    c * (combine e a b : ℕ) = combine e (c * a) (c * b) := by
  cases e with
  | true => simp [combine, mul_add]
  | false =>
    change c * ↑(min a b) = min (c * a) (c * b)
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_right (Nat.cast_le.mpr h) c)]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_right (Nat.cast_le.mpr h) c)]

private lemma cast_combine (e : Bool) (a b : ℕ) :
    (combine e a b : ℕ) = combine e (a : ℝ≥0∞) b := by
  simpa only [one_mul] using scale_combine e 1 a b

private lemma compare_depth (p : ℝ) (n m : ℕ) (f : ℝ≥0∞ → ℝ≥0∞) (hf : IsTruncatedShift f) :
    (∫⁻ x, f x ∂distanceLaw p (n + m)) ≤ ∫⁻ x, f (mean p n * x) ∂distanceLaw p m := by
  induction m generalizing f with
  | zero =>
    simpa only [Nat.add_zero, distanceLaw, lintegral_dirac, Nat.cast_one, mul_one] using
      truncated_average (distanceLaw p n) (fun x => (x : ℝ≥0∞)) hf
  | succ m ih =>
    rw [Nat.add_succ, lintegral_step, lintegral_step]
    apply lintegral_mono
    intro e
    simp only [scale_combine]
    simpa only [cast_combine] using
      compare_pairs e (distanceLaw p (n + m)) (distanceLaw p m) (fun x => (x : ℝ≥0∞))
        (fun x => mean p n * x) ih f hf

private lemma expectedDistance_submultiplicative (p : ℝ) :
    Submultiplicative (expectedDistance p) := by
  intro n m
  have h := compare_depth p n m id ⟨0, ⊤, fun x => by simp⟩
  simp only [id_eq, lintegral_const_mul _ Measurable.of_discrete] at h
  simpa only [expectedDistance, ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (mean_ne_top p n) (mean_ne_top p m)) h

private lemma log_subadditive (p : ℝ) : Subadditive (fun n => Real.log (expectedDistance p n)) := by
  have hp (n : ℕ) : 0 < expectedDistance p n := zero_lt_one.trans_le (expectedDistance_one_le p n)
  intro n m
  simpa only [Real.log_mul (hp n).ne' (hp m).ne'] using
    Real.log_le_log (hp _) (expectedDistance_submultiplicative p n m)

private lemma log_bdd_below (p : ℝ) :
    BddBelow (Set.range (fun n : ℕ => Real.log (expectedDistance p n) / n)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (Real.log_nonneg (expectedDistance_one_le p n)) n.cast_nonneg

/-- The Fekete limit of the logarithms of the expected distances. -/
private noncomputable def distanceExponent (p : ℝ) : ℝ :=
  sInf ((fun n : ℕ => Real.log (expectedDistance p n) / n) '' Set.Ici 1)

private lemma lim_eq_distanceExponent (p : ℝ) : (log_subadditive p).lim = distanceExponent p := by
  rw [Subadditive.lim]
  rfl

/-- The normalized logarithm of the expected distance converges to the distance exponent. -/
private theorem tendsto_distanceExponent (p : ℝ) :
    Tendsto (fun n : ℕ => Real.log (expectedDistance p n) / n) atTop (𝓝 (distanceExponent p)) :=
  lim_eq_distanceExponent p ▸ (log_subadditive p).tendsto_lim (log_bdd_below p)

private noncomputable abbrev ranks (k : ℕ) : Measure ℕ :=
  (k : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range k, Measure.dirac i

private lemma ranks_integral (k : ℕ) (f : ℕ → ℝ≥0∞) :
    (∫⁻ i, f i ∂ranks k) = (k : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range k, f i := by
  simp [ranks, lintegral_smul_measure, lintegral_finsetSum_measure]

private instance instRanksProbability (k : ℕ) [NeZero k] : IsProbabilityMeasure (ranks k) := by
  simp [isProbabilityMeasure_iff, ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne k)
    (ENNReal.natCast_ne_top k)]

private lemma fair_integral (g : Bool → ℝ≥0∞) :
    (∫⁻ e, g e ∂coin (1 / 2)) = (2 : ℝ≥0∞)⁻¹ * (g true + g false) := by
  have hm : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have ht : unitInterval.toNNReal (Set.projIcc 0 1 zero_le_one (1 / 2 : ℝ)) = (2 : ℝ≥0)⁻¹ := by
    ext
    norm_num [Set.projIcc_of_mem zero_le_one hm]
  have hf : unitInterval.toNNReal (unitInterval.symm (Set.projIcc 0 1 zero_le_one (1 / 2 : ℝ))) =
      (2 : ℝ≥0)⁻¹ := by
    ext
    norm_num [Set.projIcc_of_mem zero_le_one hm, unitInterval.coe_symm_eq]
  rw [coin, ProbabilityTheory.bernoulliMeasure_def, ht, hf, lintegral_add_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, ENNReal.smul_def, smul_eq_mul, mul_add]
  norm_cast

-- When the two branches have different ranks, assign the sum to the larger rank.
-- The minimum is bounded by the value at the smaller rank. On a tie both ranks allow the sum.
private noncomputable def charge (X : ℕ → ℝ≥0∞) (i j : ℕ) := X i + if j ≤ i then X j else 0

private lemma charge_pair (X : ℕ → ℝ≥0∞) {f : ℝ≥0∞ → ℝ≥0∞} (hf : Monotone f) (i j : ℕ) :
    f (X i + X j) + f (min (X i) (X j)) ≤ f (charge X i j) + f (charge X j i) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simpa [charge, hij.le, hij.not_ge, add_comm] using
      add_le_add_left (hf (min_le_left (X i) (X j))) (f (X i + X j))
  · simpa [charge] using add_le_add_right (hf (le_self_add : X i ≤ X i + X i)) (f (X i + X i))
  · simpa [charge, hji.le, hji.not_ge] using
      add_le_add_right (hf (min_le_right (X i) (X j))) (f (X i + X j))

private lemma fair_rank_step (μ : Measure ℕ) [IsProbabilityMeasure μ] (X : ℕ → ℝ≥0∞)
    {f : ℝ≥0∞ → ℝ≥0∞} (hf : IsTruncatedShift f) :
    (∫⁻ e, ∫⁻ i, ∫⁻ j, f (combine e (X i) (X j)) ∂μ ∂μ ∂coin (1 / 2)) ≤
      ∫⁻ i, f (∫⁻ j, charge X i j ∂μ) ∂μ := by
  let A := ∫⁻ i, ∫⁻ j, f (charge X i j) ∂μ ∂μ
  have h : (∫⁻ i, ∫⁻ j, f (X i + X j) + f (min (X i) (X j)) ∂μ ∂μ) ≤ A + A := by
    calc
      _ ≤ ∫⁻ i, ∫⁻ j, f (charge X i j) + f (charge X j i) ∂μ ∂μ :=
        lintegral_mono fun i => lintegral_mono fun j => charge_pair X (truncated_mono hf) i j
      _ = A + A := by
        simp only [lintegral_add_left Measurable.of_discrete, A]
        rw [swap_integrals μ μ (fun i j => f (charge X j i))]
  rw [fair_integral]
  simp only [combine, Bool.false_eq_true, ite_false, ite_true]
  simp only [lintegral_add_left Measurable.of_discrete] at h
  calc
    _ ≤ 2⁻¹ * (A + A) := by gcongr
    _ = A := by rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by finiteness),
                         one_mul]
    _ ≤ _ := lintegral_mono fun i => truncated_average μ _ hf

private lemma geometric_ranks (k i : ℕ) :
    (∑ j ∈ Finset.range k, if j ≤ i then (2 : ℝ≥0∞) ^ j else 0) ≤ 2 * 2 ^ i := by
  rw [← Finset.sum_filter]
  have h : (Finset.range k).filter (· ≤ i) ⊆ Finset.range (i + 1) := by
    intro j hj
    simpa using Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2
  refine (Finset.sum_le_sum_of_subset h).trans ?_
  clear h
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [Finset.sum_range_succ]
    calc
      _ ≤ 2 * 2 ^ i + 2 ^ (i + 1) := add_le_add_left ih _
      _ = _ := by ring

private noncomputable abbrev factor (k : ℕ) : ℝ≥0∞ := 1 + (k : ℝ≥0∞)⁻¹ * 2

private lemma charge_bound (k : ℕ) [NeZero k] (c : ℝ≥0∞) (i : ℕ) :
    (∫⁻ j, charge (fun s => c * 2 ^ s) i j ∂ranks k) ≤ factor k * c * 2 ^ i := by
  simp only [charge, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  rw [ranks_integral]
  simp_rw [← mul_ite_zero, ← Finset.mul_sum]
  calc
    _ ≤ c * 2 ^ i + (k : ℝ≥0∞)⁻¹ * (c * (2 * 2 ^ i)) := by
      gcongr
      exact geometric_ranks k i
    _ = _ := by unfold factor; ring

private lemma critical_grid_bound (k : ℕ) [NeZero k] (n : ℕ) (f : ℝ≥0∞ → ℝ≥0∞)
    (hf : IsTruncatedShift f) :
    (∫⁻ x, f x ∂distanceLaw (1 / 2) n) ≤ ∫⁻ i, f (factor k ^ n * 2 ^ i) ∂ranks k := by
  induction n generalizing f with
  | zero =>
    simp only [distanceLaw, lintegral_dirac, Nat.cast_one, pow_zero, one_mul]
    have h (i : ℕ) := truncated_mono hf (one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (n := i))
    simpa only [lintegral_const, measure_univ, mul_one] using lintegral_mono (μ := ranks k) h
  | succ n ih =>
    rw [lintegral_step]
    calc
      _ ≤ ∫⁻ e, ∫⁻ i, ∫⁻ j, f (combine e (factor k ^ n * 2 ^ i) (factor k ^ n * 2 ^ j))
          ∂ranks k ∂ranks k ∂coin (1 / 2) := by
        apply lintegral_mono
        intro e
        simpa only [cast_combine] using
          compare_pairs e _ _ (fun x => (x : ℝ≥0∞)) _ ih f hf
      _ ≤ _ := (fair_rank_step _ _ hf).trans <| lintegral_mono fun i =>
        truncated_mono hf (by simpa only [pow_succ'] using charge_bound k (factor k ^ n) i)

private lemma critical_expected_le (k : ℕ) [NeZero k] (n : ℕ) :
    expectedDistance (1 / 2) n ≤ (1 + 2 / (k : ℝ)) ^ n * 2 ^ k := by
  have hav : (∫⁻ i, (2 : ℝ≥0∞) ^ i ∂ranks k) ≤ 2 ^ k := by
    rw [ranks_integral]
    calc
      _ ≤ (k : ℝ≥0∞)⁻¹ * ∑ _i ∈ Finset.range k, (2 : ℝ≥0∞) ^ k := by
        gcongr with i hi
        · norm_num
        · exact (Finset.mem_range.mp hi).le
      _ = _ := by simp [nsmul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne k) (ENNReal.natCast_ne_top k)]
  have hb := critical_grid_bound k n id ⟨0, ⊤, fun x => by simp⟩
  simp only [id_eq, lintegral_const_mul _ Measurable.of_discrete] at hb
  have h := hb.trans (mul_le_mul_right hav (factor k ^ n))
  have hk : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne k
  have hfin : factor k ≠ ⊤ := by unfold factor; finiteness
  have hx : (k : ℝ≥0∞)⁻¹ * 2 ≠ ⊤ := by finiteness
  simpa [expectedDistance, factor, ENNReal.toReal_add ENNReal.one_ne_top hx, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_pow, div_eq_inv_mul, hk] using
    ENNReal.toReal_mono (by finiteness : factor k ^ n * 2 ^ k ≠ ⊤) h

/-- At the fair parameter the normalized logarithm of the expected distance tends to zero. -/
private theorem critical_distance_exponent :
    Tendsto (fun n : ℕ => Real.log (expectedDistance (1 / 2) n) / n) atTop (𝓝 0) := by
  let L := distanceExponent (1 / 2)
  have hL := tendsto_distanceExponent (1 / 2)
  suffices h : L = 0 by rwa [← h]
  have hn : 0 ≤ L := ge_of_tendsto' hL fun n =>
    div_nonneg (Real.log_nonneg (expectedDistance_one_le _ _)) n.cast_nonneg
  refine le_antisymm ?_ hn
  apply ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hne : NeZero k := ⟨hk.ne'⟩
  let r : ℝ := 1 + 2 / (k : ℝ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hup : L ≤ Real.log r := by
    have ht : Tendsto (fun n : ℕ => Real.log r + Real.log ((2 : ℝ) ^ k) / n)
        atTop (𝓝 (Real.log r)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat
        (Real.log ((2 : ℝ) ^ k)))
    apply le_of_tendsto_of_tendsto hL ht
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hd : 0 < expectedDistance (1 / 2) n := zero_lt_one.trans_le (expectedDistance_one_le _ _)
    have hb : Real.log (expectedDistance (1 / 2) n) ≤ Real.log (r ^ n * 2 ^ k) :=
      Real.log_le_log hd (critical_expected_le k n)
    rw [Real.log_mul (pow_ne_zero _ hr.ne') (by positivity), Real.log_pow] at hb
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rwa [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne', mul_comm (Real.log r)]
  exact hup.trans ((Real.log_le_sub_one_of_pos hr).trans_eq (by dsimp [r]; ring))

private lemma finite_integral (p : ℝ) (n : ℕ) {f : ℕ → ℝ≥0∞} (hf : ∀ i, f i ≠ ⊤) :
    (∫⁻ i, f i ∂distanceLaw p n) ≠ ⊤ := by
  let u := ∑ i ∈ Finset.range (2 ^ n + 1), f i
  have hu : u ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun i _ => hf i)
  refine ((support_bounds p n f 0 u (fun i _ hi => ⟨zero_le, ?_⟩)).2.trans_lt hu.lt_top).ne
  exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

private lemma coin_average {p : ℝ} (hp : p ∈ Set.Icc 0 1) (g : Bool → ℝ≥0∞)
    (hg : ∀ e, g e ≠ ⊤) :
    (∫⁻ e, g e ∂coin p).toReal = p * (g true).toReal + (1 - p) * (g false).toReal := by
  rw [coin, ProbabilityTheory.bernoulliMeasure_def, lintegral_add_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, ENNReal.smul_def, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (hg true))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (hg false))]
  simp [ENNReal.toReal_mul, unitInterval.coe_symm_eq, Set.projIcc_of_mem zero_le_one hp]

open PowerSeries

-- The coefficient of degree k in (1 - X)⁻ˢ.
private noncomputable def binomGen (s : ℝ) : PowerSeries ℝ :=
  rescale (-1) (binomialSeries ℝ (-s))

private lemma binomGen_add (s t : ℝ) : binomGen (s + t) = binomGen s * binomGen t := by
  simp [binomGen, mul_comm]

private lemma binomGen_zero : binomGen 0 = 1 := by simp [binomGen]

private lemma binomCoeff (s : ℝ) (k : ℕ) :
    coeff k (binomGen s) = (-1) ^ k * Ring.choose (-s) k := by
  simp [binomGen, coeff_rescale, smul_eq_mul]

private lemma binomCoeff_zero (s : ℝ) : coeff 0 (binomGen s) = 1 := by
  simp [binomCoeff]

private lemma binomCoeff_succ (s : ℝ) (k : ℕ) :
    coeff (k + 1) (binomGen s) = ((k + s) / (k + 1)) * coeff k (binomGen s) := by
  have h := Ring.choose_smul_choose (-s) (Nat.le_succ k)
  simp only [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_succ, show k.succ - k = 1 by omega,
    Ring.choose_one_right] at h
  rw [binomCoeff, binomCoeff, pow_succ]
  field_simp
  linear_combination - h

private lemma binomCoeff_one (k : ℕ) : coeff k (binomGen 1) = 1 := by
  induction k with
  | zero => exact binomCoeff_zero _
  | succ k ih => rw [binomCoeff_succ, ih, div_self (by positivity), mul_one]

private noncomputable def atomGen (μ : Measure ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => μ.real {k}

private lemma coeff_cumulative (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) :
    coeff k (atomGen μ * binomGen 1) = μ.real (Set.Iic k) := by
  simp only [coeff_mul, binomCoeff_one, mul_one, atomGen, coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_measureReal_singleton]
  congr 1
  ext i
  simp

private lemma mean_indicator (μ : Measure ℕ) (s : Set ℕ) [DecidablePred (· ∈ s)] :
    (∫⁻ a, (if a ∈ s then 1 else 0 : ℝ≥0∞) ∂μ) = μ s := by
  rw [← lintegral_indicator_one (μ := μ) (MeasurableSet.of_discrete : MeasurableSet s)]
  apply lintegral_congr
  intro a
  by_cases h : a ∈ s <;> simp [h]

private lemma pair_sum_cdf (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) :
    (∫⁻ a, ∫⁻ b, (if a + b ≤ k then 1 else 0 : ℝ≥0∞) ∂μ ∂μ).toReal =
      coeff k (atomGen μ * (atomGen μ * binomGen 1)) := by
  classical
  have H (a : ℕ) : (∫⁻ b, (if a + b ≤ k then 1 else 0 : ℝ≥0∞) ∂μ) =
      if a ≤ k then μ (Set.Iic (k - a)) else 0 := by
    by_cases h : a ≤ k
    · simp only [ite_eq_left h, Nat.add_comm a, ← Nat.le_sub_iff_add_le h]
      simpa only [Set.mem_Iic] using mean_indicator μ (Set.Iic (k - a))
    · simp [show ∀ b, ¬ a + b ≤ k from by omega, h]
  simp only [H, lintegral_countable']
  rw [tsum_eq_sum (s := Finset.range (k + 1)) (fun i hi => by
    have : ¬ i ≤ k := by simpa using hi
    simp [this])]
  rw [ENNReal.toReal_sum (by intro i hi; finiteness)]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_cumulative]
  simp [hik, ENNReal.toReal_mul, atomGen, measureReal_def, mul_comm]

private lemma pair_min_tail (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) :
    (∫⁻ a, ∫⁻ b, (if k < min a b then 1 else 0 : ℝ≥0∞) ∂μ ∂μ).toReal =
      μ.real (Set.Ioi k) ^ 2 := by
  classical
  have H (a : ℕ) : (∫⁻ b, (if k < min a b then 1 else 0 : ℝ≥0∞) ∂μ) =
      (if k < a then 1 else 0 : ℝ≥0∞) * μ (Set.Ioi k) := by
    by_cases h : k < a
    · simpa only [Set.mem_Ioi, lt_min_iff, h, true_and, ite_true, one_mul] using
        mean_indicator μ (Set.Ioi k)
    · simp [lt_min_iff, h]
  simp_rw [H]
  have ht := mean_indicator μ (Set.Ioi k)
  simp only [Set.mem_Ioi] at ht
  rw [lintegral_mul_const _ Measurable.of_discrete, ht]
  simp [pow_two, ENNReal.toReal_mul, measureReal_def]

private noncomputable def pairLaw (μ : Measure ℕ) (e : Bool) : Measure ℕ :=
  (μ.prod μ).map fun ab => combine e ab.1 ab.2

private instance instPairProbability (μ : Measure ℕ) [IsProbabilityMeasure μ] (e : Bool) :
    IsProbabilityMeasure (pairLaw μ e) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

private lemma pair_indicator (μ : Measure ℕ) [IsProbabilityMeasure μ] (e : Bool) (s : Set ℕ)
    [DecidablePred (· ∈ s)] :
    pairLaw μ e s = ∫⁻ a, ∫⁻ b, (if combine e a b ∈ s then 1 else 0 : ℝ≥0∞) ∂μ ∂μ := by
  rw [← mean_indicator (pairLaw μ e) s, pairLaw, lintegral_map Measurable.of_discrete
    Measurable.of_discrete, lintegral_prod _ Measurable.of_discrete.aemeasurable]

private lemma lower_upper (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) :
    μ.real (Set.Ioi k) = 1 - μ.real (Set.Iic k) := by
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

private lemma cdf_step (p : ℝ) (hp : p ∈ Set.Icc 0 1) (n k : ℕ) :
    let μ := distanceLaw p n
    (distanceLaw p (n + 1)).real (Set.Iic k) =
      p * coeff k (atomGen μ * (atomGen μ * binomGen 1)) +
      (1 - p) * (1 - (1 - μ.real (Set.Iic k)) ^ 2) := by
  classical
  dsimp only
  let μ := distanceLaw p n
  have h (s : Set ℕ) : distanceLaw p (n + 1) s = ∫⁻ e, pairLaw μ e s ∂coin p := by
    rw [← mean_indicator (distanceLaw p (n + 1)) s, lintegral_step]
    exact lintegral_congr fun e => (pair_indicator μ e s).symm
  have htrue : (pairLaw μ true).real (Set.Iic k) = _ :=
    (congrArg ENNReal.toReal (pair_indicator μ true (Set.Iic k))).trans (pair_sum_cdf μ k)
  have hfalse : (pairLaw μ false).real (Set.Ioi k) = _ :=
    (congrArg ENNReal.toReal (pair_indicator μ false (Set.Ioi k))).trans (pair_min_tail μ k)
  rw [lower_upper, lower_upper] at hfalse
  rw [measureReal_def, h, coin_average hp _ (fun _ => measure_ne_top _ _)]
  change p * (pairLaw μ true).real _ + (1 - p) * (pairLaw μ false).real _ = _
  rw [htrue, show (pairLaw μ false).real (Set.Iic k) = 1 - (1 - μ.real (Set.Iic k)) ^ 2 by linarith]

private lemma binomCoeff_nonneg {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    0 ≤ coeff k (binomGen s) := by
  induction k with
  | zero => simp [binomCoeff_zero]
  | succ k ih => rw [binomCoeff_succ]; positivity

private abbrev CoeffLE (A B : PowerSeries ℝ) := ∀ k, coeff k A ≤ coeff k B

private lemma coeffLE_mul {A B : PowerSeries ℝ} (h : CoeffLE A B) (D : PowerSeries ℝ)
    (hD : ∀ k, 0 ≤ coeff k D) : CoeffLE (D * A) (D * B) := by
  intro k
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (hD _)

private lemma convolution_le {A B : PowerSeries ℝ} (hA : ∀ k, 0 ≤ coeff k A)
    (hB : ∀ k, 0 ≤ coeff k B) (h : CoeffLE (A * binomGen 1) (B * binomGen 1)) :
    CoeffLE (A * (A * binomGen 1)) (B * (B * binomGen 1)) := by
  intro k
  refine (coeffLE_mul h A hA k).trans ?_
  rw [mul_left_comm]
  exact coeffLE_mul h B hB k

private noncomputable def lowerGen (s : ℝ) : PowerSeries ℝ := X * binomGen (1 + s)

private lemma lower_cdf_gen (c d : ℝ) :
    (C c * (X * binomGen d)) * binomGen 1 = C c * lowerGen d := by
  rw [lowerGen, add_comm 1 d, binomGen_add]
  ring

private lemma lower_sum_gen (c d : ℝ) :
    (C c * (X * binomGen d)) * ((C c * (X * binomGen d)) * binomGen 1) =
      C (c ^ 2) * (X ^ 2 * binomGen (1 + 2 * d)) := by
  rw [two_mul d, binomGen_add, binomGen_add, map_pow]
  ring

private lemma min_cdf_bound {p w v : ℝ} (hp : 1 / 2 ≤ p) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hvw : v ≤ w) (hw : 2 * (1 - p) * w ≤ 1) :
    1 - (1 - v) ^ 2 ≤ 2 * w - w ^ 2 + (2 * p - 1) ^ 2 * w ^ 2 := by
  by_cases h : w ≤ 1
  · nlinarith [mul_nonneg (sub_nonneg.mpr hvw) (show 0 ≤ 2 - w - v by linarith),
      sq_nonneg ((2 * p - 1) * w)]
  · have hx : 0 ≤ (2 * p - 1) * w := mul_nonneg (by linarith) (hv.trans hvw)
    have hy : w - 1 ≤ (2 * p - 1) * w := by linarith
    nlinarith [sq_nonneg (1 - v), mul_self_le_mul_self (by linarith : 0 ≤ w - 1) hy]

-- A bound on the cumulative coefficients persists under convolution because both
-- generating functions have nonnegative masses. Squaring the series describes the sum
-- branch. The minimum branch has cumulative probability 1 - (1 - F)².
private lemma cdf_envelope {p d : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) (hd : 0 ≤ d)
    (hcoef : ∀ k, p * coeff k (X ^ 2 * binomGen (1 + 2 * d)) ≤
      (1 - p) * (1 - (2 * p - 1) ^ 2) * (coeff k (lowerGen d)) ^ 2) (n k : ℕ) :
    (distanceLaw p n).real (Set.Iic k) ≤
      (2 * (1 - p)) ^ n * coeff k (lowerGen d) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [lowerGen, distanceLaw, measureReal_def, Set.mem_Iic]
    | succ k =>
      rw [lowerGen, coeff_succ_X_mul, pow_zero, one_mul]
      refine measureReal_le_one.trans ?_
      induction k with
      | zero => simp [binomCoeff_zero]
      | succ k ih =>
        rw [binomCoeff_succ]
        apply one_le_mul_of_one_le_of_one_le _ ih
        exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  | succ n ih =>
    let c := (2 * (1 - p)) ^ n
    have hp' : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
    have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
    have hc : 0 ≤ c := by dsimp [c]; positivity
    let μ := distanceLaw p n
    let B : PowerSeries ℝ := C c * (X * binomGen d)
    have hdom : CoeffLE (atomGen μ * binomGen 1) (B * binomGen 1) := by
      intro i
      rw [coeff_cumulative, show B * binomGen 1 = _ from lower_cdf_gen c d, coeff_C_mul]
      exact ih i
    have hB (i : ℕ) : 0 ≤ coeff i B := by
      change 0 ≤ coeff i (C c * (X * binomGen d))
      rw [coeff_C_mul]
      apply mul_nonneg hc
      cases i with
      | zero => simp
      | succ i => rw [coeff_succ_X_mul]; exact binomCoeff_nonneg hd _
    have hsum := convolution_le (A := atomGen μ) (fun i => measureReal_nonneg) hB hdom k
    change _ ≤ coeff k ((C c * (X * binomGen d)) * ((C c * (X * binomGen d)) * binomGen 1))
      at hsum
    rw [lower_sum_gen, coeff_C_mul] at hsum
    let w := c * coeff k (lowerGen d)
    change _ ≤ (2 * (1 - p)) ^ (n + 1) * _
    rw [pow_succ', mul_assoc]
    change _ ≤ 2 * (1 - p) * w
    by_cases hw : 1 ≤ 2 * (1 - p) * w
    · exact measureReal_le_one.trans hw
    rw [cdf_step p hp' n k]
    have hm := min_cdf_bound hp.1 (measureReal_nonneg (μ := μ) (s := Set.Iic k))
      measureReal_le_one (ih k) (le_of_not_ge hw)
    have H := mul_le_mul_of_nonneg_left (hcoef k) (sq_nonneg c)
    dsimp only [w, μ, c] at *
    nlinarith only [mul_le_mul_of_nonneg_left hsum hp'.1, mul_le_mul_of_nonneg_left hm hq, H]

private noncomputable abbrev shape (d : ℝ) (k : ℕ) := coeff k (binomGen (1 + d))

private lemma shape_zero (d : ℝ) : shape d 0 = 1 := binomCoeff_zero _

private lemma shape_succ (d : ℝ) (k : ℕ) :
    shape d (k + 1) = (1 + d / (k + 1)) * shape d k := by
  rw [shape, binomCoeff_succ]
  congr 1
  field_simp
  ring

private lemma shape_pos {d : ℝ} (hd : -1 < d) (k : ℕ) : 0 < shape d k := by
  induction k with
  | zero => rw [shape_zero]; norm_num
  | succ k ih =>
    rw [shape_succ]
    apply mul_pos _ ih
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hh := (lt_div_iff₀ hk).mpr (show (-1 : ℝ) * (k + 1) < d by
      linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith

private noncomputable def ratio (d : ℝ) (k : ℕ) := shape (2 * d) k / (shape d k) ^ 2

-- Dividing the coefficient for twice the parameter by the square of the coefficient
-- isolates one factor per degree. The sum of the quadratic losses tends to the Basel sum.
private lemma ratio_succ {d : ℝ} (hd : -1 < d) (k : ℕ) :
    ratio d (k + 1) = ratio d k * (1 - (d / (k + 1 + d)) ^ 2) := by
  have h : (0 : ℝ) < k + 1 + d := by linarith [Nat.cast_nonneg (α := ℝ) k]
  simp only [ratio, shape_succ]
  field_simp
  ring

private lemma ratio_mono {d : ℝ} (hd : -1 < 2 * d) : Antitone (ratio d) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [ratio_succ (by linarith)]
  exact mul_le_of_le_one_right (div_nonneg (shape_pos hd k).le (sq_nonneg _))
    (sub_le_self _ (sq_nonneg _))

private lemma shifted_ratio_mono {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    Monotone (fun k : ℕ => shape (2 * d) k / (shape d (k + 1)) ^ 2) := by
  apply monotone_nat_of_le_succ
  intro k
  have h (i : ℕ) : 0 < shape d i := shape_pos (by linarith) _
  rw [div_le_div_iff₀ (pow_pos (h _) _) (pow_pos (h _) _)]
  rw [shape_succ (2 * d) k, shape_succ d (k + 1)]
  have hf : 0 ≤ shape (2 * d) k * (shape d (k + 1)) ^ 2 :=
    mul_nonneg (shape_pos (by linarith) _).le (sq_nonneg _)
  have hh : (1 + d / ((k : ℝ) + 1 + 1)) ^ 2 ≤ (1 + 2 * d / (k + 1)) := by
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity) (mul_nonneg hd (sub_nonneg.mpr hd'))]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hh hf]

private lemma ratio_shift_le {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (k m : ℕ) :
    shape (2 * d) k / (shape d (k + 1)) ^ 2 ≤ ratio d m := by
  let j := max k m
  refine (shifted_ratio_mono hd hd' (le_max_left k m)).trans ?_
  apply le_trans _ (ratio_mono (d := d) (by linarith) (le_max_right k m))
  apply div_le_div_of_nonneg_left (shape_pos (by linarith) _).le (sq_pos_of_pos (shape_pos
    (by linarith) j))
  apply pow_le_pow_left₀ (shape_pos (by linarith) j).le
  rw [shape_succ d j]
  nlinarith [mul_nonneg (div_nonneg hd (by positivity : 0 ≤ (j : ℝ) + 1))
    (shape_pos (by linarith : -1 < d) j).le]

private noncomputable abbrev baselSum (m : ℕ) :=
  ∑ i ∈ Finset.range m, (1 : ℝ) / ((i : ℝ) + 1) ^ 2

private lemma baselSum_tendsto : Tendsto baselSum atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  change Tendsto (fun m => ∑ i ∈ Finset.range m, (1 : ℝ) / ((i : ℝ) + 1) ^ 2) _ _
  simpa using h.tendsto_sum_nat

private lemma baselSum_nonneg (m : ℕ) : 0 ≤ baselSum m := Finset.sum_nonneg fun _ _ => by positivity

private lemma baselSum_le (m : ℕ) : baselSum m ≤ Real.pi ^ 2 / 6 := by
  apply ge_of_tendsto baselSum_tendsto
  filter_upwards [eventually_ge_atTop m] with n hn
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun _ _ _ => by positivity

private lemma ratio_lower_neg {d : ℝ} (hd : 0 ≤ d) (hh : d < 1 / 2) (k : ℕ) :
    1 - (d / (1 - d)) ^ 2 * baselSum k ≤ ratio (-d) k := by
  induction k with
  | zero => simp [ratio, shape_zero, baselSum]
  | succ k ih =>
    have hp : 0 ≤ ratio (-d) k := div_nonneg (shape_pos (by linarith) _).le (sq_nonneg _)
    have ht := ratio_mono (d := -d) (by linarith) (Nat.zero_le k)
    have ht' : ratio (-d) k ≤ 1 := by simpa [ratio, shape_zero] using ht
    have hn : (0 : ℝ) < k + 1 - d := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hx : d / (k + 1 - d) ≤ (d / (1 - d)) / (k + 1) := by
      rw [div_div, div_le_div_iff₀ hn (mul_pos (by linarith : 0 < 1 - d) (by positivity))]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg d)]
    rw [ratio_succ (by linarith), show baselSum (k + 1) = _ from Finset.sum_range_succ _ _]
    have hy := pow_le_pow_left₀ (div_nonneg hd hn.le) hx 2
    rw [div_pow (d / (1 - d))] at hy
    simp only [neg_div, neg_sq, ← sub_eq_add_neg]
    change 1 - _ * (baselSum k + _) ≤ _
    rw [div_eq_mul_inv _ (((k : ℝ) + 1) ^ 2)] at hy
    rw [one_div]
    nlinarith only [ih, mul_le_mul_of_nonneg_right ht' (sq_nonneg (d / (k + 1 - d))), hy]

private lemma ratio_upper_pos {d : ℝ} (hd : 0 ≤ d) (k : ℕ) :
    ratio d k * (1 + (d / (1 + d)) ^ 2 * baselSum k) ≤ 1 := by
  induction k with
  | zero => simp [ratio, shape_zero, baselSum]
  | succ k ih =>
    let t := (d / (1 + d)) ^ 2 * (1 / ((k : ℝ) + 1) ^ 2)
    have hbase : 0 ≤ (d / (1 + d)) ^ 2 * baselSum k := mul_nonneg (sq_nonneg _) (baselSum_nonneg _)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hB : d / (1 + d) / ((k : ℝ) + 1) ≤ d / (k + 1 + d) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left hd (by positivity)
        (by nlinarith [mul_nonneg hd k.cast_nonneg])
    have he : t ≤ (d / (k + 1 + d)) ^ 2 := by
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ d / (1 + d) / ((k : ℝ) + 1)) hB 2
      rw [div_pow (d / (1 + d))] at hh
      simpa only [t, one_div, div_eq_mul_inv, one_mul] using hh
    have hr : 0 ≤ ratio d k := div_nonneg (shape_pos (by linarith) _).le (sq_nonneg _)
    rw [ratio_succ (by linarith), show baselSum (k + 1) = _ from Finset.sum_range_succ _ _]
    apply le_trans _ ih
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hr
    dsimp [t] at *
    nlinarith only [he, mul_nonneg (sq_nonneg (d / (k + 1 + d))) hbase,
      mul_nonneg (sq_nonneg (d / (k + 1 + d))) ht]

private noncomputable abbrev difference : PowerSeries ℝ := 1 - X

private lemma difference_gen : difference = binomGen (-1) := by
  change 1 - X = rescale (-1) (binomialSeries ℝ (-(-1 : ℝ)))
  rw [neg_neg, ← Nat.cast_one (R := ℝ), binomialSeries_nat, pow_one, map_add, map_one,
    Nat.cast_one, rescale_neg_one_X, sub_eq_add_neg]

private lemma difference_cancel : difference * binomGen 1 = 1 := by
  rw [difference_gen, ← binomGen_add, neg_add_cancel, binomGen_zero]

private lemma coeff_difference (A : PowerSeries ℝ) (k : ℕ) :
    coeff (k + 1) (difference * A) = coeff (k + 1) A - coeff k A := by
  rw [difference, sub_mul, one_mul, map_sub, coeff_succ_X_mul]

private lemma coeff_difference_zero (A : PowerSeries ℝ) :
    coeff 0 (difference * A) = coeff 0 A := by
  rw [difference, sub_mul, one_mul, map_sub, coeff_zero_X_mul, sub_zero]

-- P bounds the true distribution function from below, but its constant coefficient
-- can be negative. Taking the positive part gives a sequence with nonnegative increments.
-- At degree k where P is nonnegative, the two sequences agree, so the exceptional
-- mass at degree zero contributes nothing to their convolution difference.
private lemma square_cdf_le (A P : PowerSeries ℝ)
    (hA : ∀ i, 0 ≤ coeff i A) (hP : Monotone (fun i => coeff i P))
    (hle : CoeffLE P (A * binomGen 1)) (k : ℕ) (hk : 0 ≤ coeff k P) :
    coeff k ((difference * P) * P) ≤ coeff k (A * (A * binomGen 1)) := by
  let Q : PowerSeries ℝ := PowerSeries.mk fun i => max 0 (coeff i P)
  have hQ (i : ℕ) : coeff i Q = max 0 (coeff i P) := coeff_mk _ _
  have h' (i : ℕ) : coeff i P ≤ coeff i Q := hQ i ▸ le_max_right _ _
  have hQ' (i : ℕ) : 0 ≤ coeff i (difference * Q) := by
    cases i with
    | zero => rw [coeff_difference_zero, hQ]; exact le_max_left _ _
    | succ i =>
      rw [coeff_difference, hQ, hQ]
      exact sub_nonneg.mpr (max_le_max_left _ (hP i.le_succ))
  have cancel (S : PowerSeries ℝ) : (difference * S) * binomGen 1 = S := by
    rw [mul_right_comm, difference_cancel, one_mul]
  have hQA : CoeffLE ((difference * Q) * binomGen 1) (A * binomGen 1) := by
    rw [cancel]
    intro i
    rw [hQ]
    refine max_le ?_ (hle _)
    rw [coeff_mul]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hA _) (by rw [binomCoeff_one]; norm_num)
  have hconv := convolution_le hQ' hA hQA k
  rw [cancel] at hconv
  refine le_trans ?_ hconv
  have haux : coeff k ((difference * P) * P) ≤ coeff k ((difference * P) * Q) := by
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_le_sum
    rintro ⟨i,j⟩ hij
    cases i with
    | zero =>
      have : j = k := by simpa using Finset.mem_antidiagonal.mp hij
      subst j
      rw [hQ, max_eq_right hk]
    | succ i =>
      apply mul_le_mul_of_nonneg_left (h' j)
      rw [coeff_difference]
      exact sub_nonneg.mpr (hP i.le_succ)
  apply haux.trans
  rw [mul_right_comm difference P Q]
  exact coeffLE_mul h' (difference * Q) hQ' k

private lemma tail_envelope {p d : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) (hd : 0 ≤ d) (hh : d < 1 / 2)
    (hz : (d / (1 - d)) ^ 2 * (Real.pi ^ 2 / 6) ≤ (2 * p - 1) / p) (n k : ℕ) :
    (distanceLaw p n).real (Set.Ioi k) ≤ (2 * p) ^ n * shape (-d) k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [pow_zero, shape_zero, one_mul]; exact measureReal_le_one
    | succ k =>
      simp [distanceLaw, measureReal_def, shape_pos (by linarith : -1 < -d) _ |>.le]
  | succ n ih =>
    let c := (2 * p) ^ n
    have hp0 : 0 < p := by linarith [hp.1]
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hq := sub_nonneg.mpr hp.2
    let P := binomGen 1 - C c * binomGen (1 + -d)
    have hP (i : ℕ) : coeff i P = 1 - c * shape (-d) i := by
      simp [P, binomCoeff_one, coeff_C_mul]
    let μ := distanceLaw p n
    have hle : CoeffLE P (atomGen μ * binomGen 1) := by
      intro i
      have hi := ih i
      rw [lower_upper] at hi
      rw [hP, coeff_cumulative]
      linarith
    have hm : Monotone (fun i => coeff i P) := by
      apply monotone_nat_of_le_succ
      intro i
      rw [hP, hP, shape_succ]
      have hx : -d / ((i : ℝ) + 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hx
        (mul_nonneg hc (shape_pos (by linarith : -1 < -d) i).le)]
    rw [pow_succ', mul_assoc]
    by_cases htr : 1 ≤ (2 * p) * (c * shape (-d) k)
    · exact measureReal_le_one.trans htr
    have hw : c * shape (-d) k ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ 2 * p - 1 by linarith [hp.1])
        (mul_nonneg hc (shape_pos (by linarith : -1 < -d) k).le)]
    have hconv := square_cdf_le (atomGen μ) P (fun _ => measureReal_nonneg) hm hle k
      (by rw [hP]; linarith)
    have hpoly : difference * P * P = binomGen 1 - C (2 * c) * binomGen (1 + -d) +
        C (c ^ 2) * binomGen (1 + -(2 * d)) := by
      have hsingle : difference * binomGen (1 + -d) = binomGen (-d) := by
        rw [binomGen_add, ← mul_assoc, difference_cancel, one_mul]
      have hdouble : binomGen (-d) * binomGen (1 + -d) = binomGen (1 + -(2 * d)) := by
        rw [← binomGen_add]; congr 1; ring
      have hmass : difference * P = 1 - C c * binomGen (-d) := by
        rw [show difference * P =
          difference * binomGen 1 - difference * (C c * binomGen (1 + -d)) from mul_sub ..,
          difference_cancel, mul_left_comm difference, hsingle]
      rw [hmass, sub_mul, one_mul]
      dsimp only [P]
      rw [mul_sub]
      rw [show C c * binomGen (-d) * binomGen 1 = C c * binomGen (1 + -d) by
        rw [binomGen_add]; ring]
      rw [show C c * binomGen (-d) * (C c * binomGen (1 + -d)) =
        C (c ^ 2) * binomGen (1 + -(2 * d)) by rw [← hdouble, map_pow C c 2]; ring,
        map_mul, map_ofNat]
      ring
    rw [hpoly, map_add, map_sub, coeff_C_mul, coeff_C_mul, binomCoeff_one] at hconv
    have hr := (ratio_lower_neg hd hh k)
    have hz' := (le_div_iff₀ hp0).mp hz
    have hbound : (1 - p) / p ≤ ratio (-d) k := by
      apply (div_le_iff₀ hp0).mpr
      nlinarith only [hz', mul_le_mul_of_nonneg_right hr hp0.le,
        mul_le_mul_of_nonneg_left (baselSum_le k) (mul_nonneg hp0.le (sq_nonneg (d / (1 - d))))]
    have hr' := (le_div_iff₀ (pow_pos (shape_pos (by linarith : -1 < -d) k) 2)).mp hbound
    rw [div_mul_eq_mul_div, div_le_iff₀ hp0] at hr'
    rw [lower_upper, cdf_step p ⟨hp0.le, hp.2⟩ n k]
    have hi := ih k
    rw [lower_upper] at hi
    have hv := mul_self_le_mul_self (by rw [← lower_upper]; exact measureReal_nonneg) hi
    dsimp only [shape, c, μ] at *
    rw [show 2 * -d = -(2 * d) by ring] at hr'
    nlinarith only [mul_le_mul_of_nonneg_left hconv hp0.le, mul_le_mul_of_nonneg_left hv hq,
      mul_le_mul_of_nonneg_left hr' (sq_nonneg ((2 * p) ^ n))]

private lemma shape_le_exp {d : ℝ} (hd : -1 < d) (k : ℕ) :
    shape d k ≤ Real.exp (d * harmonic k) := by
  induction k with
  | zero => simp [shape_zero]
  | succ k ih =>
    rw [shape_succ, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ,
      mul_add, Real.exp_add, mul_comm (Real.exp (d * harmonic k))]
    apply mul_le_mul _ ih (shape_pos hd k).le (Real.exp_pos _).le
    simpa [div_eq_mul_inv, add_comm] using Real.add_one_le_exp (d / (k + 1))

private lemma lower_coeff_bound {d p : ℝ} (hd : 0 ≤ d) (hh : d ≤ 1) (hp : p ∈ Set.Icc (1 / 2) 1)
    (hz : 1 ≤ (2 * (1 - p)) ^ 2 * (1 + (d / (1 + d)) ^ 2 * (Real.pi ^ 2 / 6))) (k : ℕ) :
    p * coeff k (X ^ 2 * binomGen (1 + 2 * d)) ≤
      (1 - p) * (1 - (2 * p - 1) ^ 2) * (coeff k (lowerGen d)) ^ 2 := by
  have hp0 : 0 ≤ p := by linarith [hp.1]
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  rw [show (1 - p) * (1 - (2 * p - 1) ^ 2) = p * (2 * (1 - p)) ^ 2 by ring, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp0
  cases k with
  | zero => simp [pow_two, lowerGen]
  | succ k =>
    rw [lowerGen, coeff_succ_X_mul, pow_two, mul_assoc, coeff_succ_X_mul]
    cases k with
    | zero => simp [shape_zero, sq_nonneg]
    | succ k =>
      rw [coeff_succ_X_mul]
      let r := shape (2 * d) k / (shape d (k + 1)) ^ 2
      have H (m : ℕ) : r * (1 + (d / (1 + d)) ^ 2 * baselSum m) ≤ 1 := by
        refine (mul_le_mul_of_nonneg_right (ratio_shift_le hd hh k m) ?_).trans
          (ratio_upper_pos hd m)
        positivity [baselSum_nonneg m]
      have hlim : r * (1 + (d / (1 + d)) ^ 2 * (Real.pi ^ 2 / 6)) ≤ 1 :=
        le_of_tendsto' (tendsto_const_nhds.mul (tendsto_const_nhds.add
          (tendsto_const_nhds.mul baselSum_tendsto))) H
      have hpos : 0 < 1 + (d / (1 + d)) ^ 2 * (Real.pi ^ 2 / 6) := by positivity
      have hr : r ≤ (2 * (1 - p)) ^ 2 := (mul_le_mul_iff_left₀ hpos).mp (hlim.trans hz)
      exact (div_le_iff₀ (sq_pos_of_pos (shape_pos (by linarith : -1 < d) _))).mp hr

private lemma tail_markov (p : ℝ) (n k : ℕ) :
    (k : ℝ) * (distanceLaw p n).real (Set.Ioi k) ≤ expectedDistance p n := by
  have h : (k : ℝ≥0∞) * distanceLaw p n (Set.Ioi k) ≤ mean p n := by
    calc
      _ ≤ (k : ℝ≥0∞) * distanceLaw p n {i : ℕ | (k : ℝ≥0∞) ≤ i} := by
        gcongr
        intro i hi
        change (k : ℝ≥0∞) ≤ (i : ℝ≥0∞)
        exact_mod_cast (le_of_lt hi : k ≤ i)
      _ ≤ _ := mul_meas_ge_le_lintegral Measurable.of_discrete _
  simpa [expectedDistance, measureReal_def, ENNReal.toReal_mul] using
    ENNReal.toReal_mono (mean_ne_top p n) h

private lemma lower_rate {d p : ℝ} (hd : 0 < d) (hh : d ≤ 1) (hp : p ∈ Set.Icc (1 / 2) 1)
    (hp1 : p < 1) (hz : 1 ≤ (2 * (1 - p)) ^ 2 * (1 + (d / (1 + d)) ^ 2 * (Real.pi ^ 2 / 6))) :
    -(Real.log (2 * (1 - p))) ≤ d * distanceExponent p := by
  let a := 2 * (1 - p)
  have ha : 0 < a := by dsimp [a]; linarith
  have H (n : ℕ) : -Real.log a ≤ d * (Real.log (expectedDistance p n) / n) +
      (Real.log 2 + d * (1 + Real.log 3)) / n ∨ n = 0 := by
    by_cases h0 : n = 0
    · exact Or.inr h0
    left
    let M := expectedDistance p n
    have hM : 1 ≤ M := expectedDistance_one_le _ _
    let k := ⌈2 * M⌉₊
    have hk := Nat.le_ceil (2 * M)
    have hk' := Nat.ceil_lt_add_one (show 0 ≤ 2 * M by linarith)
    have hkpos : 0 < k := by exact_mod_cast (show 0 < (k : ℝ) by dsimp [k]; linarith)
    have hm := tail_markov p n k
    rw [lower_upper] at hm
    have hc : 1 / 2 ≤ (distanceLaw p n).real (Set.Iic k) := by
      by_contra! hl
      have := mul_lt_mul_of_pos_left hl (Nat.cast_pos.mpr hkpos : 0 < (k : ℝ))
      change (k : ℝ) * (1 - _) ≤ M at hm
      linarith
    have he := cdf_envelope hp hd.le (lower_coeff_bound hd.le hh hp hz) n k
    have hkshape : coeff k (lowerGen d) ≤ Real.exp (d * (1 + Real.log (3 * M))) := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      rw [hj, lowerGen, coeff_succ_X_mul]
      apply (shape_le_exp (by linarith : -1 < d) j).trans
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hd.le
      refine (harmonic_le_one_add_log j).trans ?_
      by_cases hj0 : j = 0
      · simp only [hj0, Nat.cast_zero, Real.log_zero, add_zero]
        linarith [Real.log_nonneg (show 1 ≤ 3 * M by linarith)]
      · apply add_le_add_right
        apply Real.log_le_log (by positivity)
        dsimp only [k] at hj
        rw [hj, Nat.cast_succ] at hk'
        linarith
    have hb := (hc.trans he).trans (mul_le_mul_of_nonneg_left hkshape (pow_nonneg ha.le n))
    change (1 : ℝ) / 2 ≤ a ^ n * Real.exp _ at hb
    have hl := Real.log_le_log (by norm_num) hb
    rw [Real.log_mul (pow_pos ha _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
      Real.log_div one_ne_zero (by norm_num), Real.log_one, Real.log_mul (by norm_num)
      (by linarith : M ≠ 0)] at hl
    dsimp only [M] at hl
    rw [← mul_div_assoc, ← add_div, le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    linarith
  have hlim := (tendsto_const_nhds (x := d)).mul (tendsto_distanceExponent p)
  have hlim' := hlim.add (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2 + d * (1 + Real.log 3)))
  rw [add_zero] at hlim'
  apply ge_of_tendsto hlim'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (H n).resolve_right hn.ne'

private lemma distance_support (p : ℝ) (n : ℕ) :
    ∀ᵐ k ∂distanceLaw p n, 1 ≤ k ∧ k ≤ 2 ^ n := by
  classical
  let s : Set ℕ := {k | ¬ (1 ≤ k ∧ k ≤ 2 ^ n)}
  have h := support_bounds p n (fun k => if k ∈ s then 1 else 0) 0 0
    (fun k hk hk' => by simp [s, hk, hk'])
  rw [ae_iff]
  exact nonpos_iff_eq_zero.mp ((mean_indicator (distanceLaw p n) s).symm.trans_le h.2)

private lemma integrable_level (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    Integrable f (distanceLaw p n) := by
  apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
    (∑ i ∈ Finset.range (2 ^ n + 1), ‖f i‖)
  filter_upwards [distance_support p n] with k hk
  exact Finset.single_le_sum (fun i _ => norm_nonneg (f i))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2))

private noncomputable def moment (p : ℝ) (n : ℕ) (s : ℝ) :=
  ∫ k, (k : ℝ) ^ s ∂distanceLaw p n

private lemma moment_nonneg (p : ℝ) (n : ℕ) (s : ℝ) : 0 ≤ moment p n s :=
  integral_nonneg fun k => Real.rpow_nonneg k.cast_nonneg _

private lemma moment_one (p : ℝ) (n : ℕ) : moment p n 1 = expectedDistance p n := by
  unfold moment expectedDistance
  rw [← integral_toReal Measurable.of_discrete.aemeasurable
    (ae_of_all _ (fun k : ℕ => (ENNReal.natCast_ne_top k).lt_top))]
  simp

private lemma step_real (p : ℝ) (hp : p ∈ Set.Icc 0 1) (n : ℕ) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    let μ := distanceLaw p n
    (∫ k, f k ∂distanceLaw p (n + 1)) = p * (∫ a, ∫ b, f (a + b) ∂μ ∂μ) +
      (1 - p) * (∫ a, ∫ b, f (min a b) ∂μ ∂μ) := by
  dsimp only
  let μ := distanceLaw p n
  let g (e a b) := ENNReal.ofReal (f (combine e a b))
  have h (e : Bool) : (∫⁻ a, ∫⁻ b, g e a b ∂μ ∂μ).toReal = ∫ a, ∫ b, f (combine e a b) ∂μ ∂μ := by
    rw [← integral_toReal Measurable.of_discrete.aemeasurable (ae_of_all _ fun a =>
      (finite_integral p n (fun b => ENNReal.ofReal_ne_top)).lt_top)]
    apply integral_congr_ae <| ae_of_all _ fun a => ?_
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun b => hf (combine e a b))
      Measurable.of_discrete.aestronglyMeasurable).symm
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf)
    Measurable.of_discrete.aestronglyMeasurable,
    lintegral_step, coin_average hp _ (fun e => finite_integral p n fun a =>
      finite_integral p n fun b => ENNReal.ofReal_ne_top)]
  change p * (∫⁻ a, ∫⁻ b, g true a b ∂μ ∂μ).toReal + (1 - p) *
    (∫⁻ a, ∫⁻ b, g false a b ∂μ ∂μ).toReal = _
  rw [h, h]
  rfl

private lemma moment_step_le {p s t : ℝ} (hp : p ∈ Set.Icc 0 1) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t ≤ 1) (n : ℕ) :
    moment p (n + 1) (s + t) ≤
      2 * p * moment p n (s + t) + (1 - p) * moment p n s * moment p n t := by
  let μ := distanceLaw p n
  have mono (f g : ℕ → ℕ → ℝ) (h : ∀ a b, f a b ≤ g a b) :
      (∫ a, ∫ b, f a b ∂μ ∂μ) ≤ ∫ a, ∫ b, g a b ∂μ ∂μ :=
    integral_mono (integrable_level p n _) (integrable_level p n _) fun a =>
      integral_mono (integrable_level p n _) (integrable_level p n _) (h a)
  have hsum := mono (fun a b => ((a + b : ℕ) : ℝ) ^ (s + t))
    (fun a b => (a : ℝ) ^ (s + t) + (b : ℝ) ^ (s + t)) (fun a b => by
      push_cast
      exact Real.rpow_add_le_add_rpow a.cast_nonneg b.cast_nonneg (add_nonneg hs ht) hst)
  have hmin := mono (fun a b => ((min a b : ℕ) : ℝ) ^ (s + t))
    (fun a b => (a : ℝ) ^ s * (b : ℝ) ^ t)
    (fun a b => by
      by_cases h : min a b = 0
      · rcases (add_nonneg hs ht).eq_or_lt with hz | hz
        · have hs' : s = 0 := by linarith
          have ht' : t = 0 := by linarith
          simp [hs', ht']
        · rw [h, Nat.cast_zero, Real.zero_rpow hz.ne']
          positivity
      · rw [Real.rpow_add (by exact_mod_cast Nat.pos_of_ne_zero h)]
        gcongr <;> first | exact min_le_left _ _ | exact min_le_right _ _)
  dsimp only [μ] at hsum hmin
  simp only [integral_add (integrable_level p n _) (integrable_level p n _), integral_const,
    probReal_univ, one_smul] at hsum
  simp only [integral_const_mul, integral_mul_const] at hmin
  rw [moment, step_real p hp n _ (fun k => Real.rpow_nonneg k.cast_nonneg _)]
  dsimp only [moment, μ] at *
  nlinarith only [mul_le_mul_of_nonneg_left hsum hp.1, mul_le_mul_of_nonneg_left hmin
    (sub_nonneg.mpr hp.2)]

-- Split the support into dyadic intervals. In each interval the tail estimate cancels
-- the growth of the fractional power, leaving a factor linear in the depth.
private lemma seed_moment {p d s : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) (hd : 0 ≤ d) (hh : d < 1 / 2)
    (hz : (d / (1 - d)) ^ 2 * (Real.pi ^ 2 / 6) ≤ (2 * p - 1) / p)
    (hs : 0 ≤ s) (hsd : s ≤ d) (n : ℕ) :
    moment p n s ≤ 2 * ((n : ℝ) + 1) * (2 * p) ^ n := by
  let μ := distanceLaw p n
  let S (i : ℕ) := Set.Ioi (2 ^ i - 1 : ℕ)
  let f (i : ℕ) : ℕ → ℝ := (S i).indicator (fun _ => ((2 : ℝ) ^ i) ^ s * 2)
  have hpow (i : ℕ) : 2 ^ i - 1 + 1 = (2 : ℕ) ^ i :=
    Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have hint (i : ℕ) : (∫ k, f i k ∂μ) ≤ 2 * (2 * p) ^ n := by
    rw [show (∫ k, f i k ∂μ) = μ.real (S i) * (((2 : ℝ) ^ i) ^ s * 2) from
      (integral_indicator_const _ MeasurableSet.of_discrete)]
    have h := tail_envelope hp hd hh hz n (2 ^ i - 1)
    have he := shape_le_exp (by linarith : -1 < -d) (2 ^ i - 1)
    have hlog := log_add_one_le_harmonic (2 ^ i - 1)
    rw [hpow] at hlog
    push_cast at hlog
    have hshape : shape (-d) (2 ^ i - 1) ≤ ((2 : ℝ) ^ i) ^ (-d) := by
      apply he.trans
      rw [Real.rpow_def_of_pos (by positivity)]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hlog hd]
    have hx : ((2 : ℝ) ^ i) ^ (-d) * ((2 ^ i) ^ s) ≤ 1 := by
      rw [← Real.rpow_add (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (by linarith)
    have hpn : 0 ≤ (2 * p) ^ n := by have := hp.1; positivity
    have ht := (h.trans (mul_le_mul_of_nonneg_left hshape hpn))
    change μ.real (S i) ≤ _ at ht
    nlinarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ ((2 : ℝ) ^ i) ^ s * 2),
      mul_le_mul_of_nonneg_left hx hpn]
  calc
    moment p n s ≤ ∫ k, ∑ i ∈ Finset.range (n + 1), f i k ∂μ := by
      apply integral_mono_ae (integrable_level p n _) (integrable_level p n _)
      filter_upwards [distance_support p n] with k hk
      let j := Nat.log 2 k
      have h1 := Nat.pow_log_le_self 2 (Nat.ne_of_gt hk.1)
      have h2 := Nat.lt_pow_succ_log_self (b := 2) (by decide) k
      have hj : j ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h1.trans hk.2)
      have hmem : k ∈ S j := by change 2 ^ j - 1 < k; change 2 ^ j ≤ k at h1; have := hpow j; omega
      apply le_trans _ (Finset.single_le_sum (f := fun i => f i k)
        (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) (Finset.mem_range.mpr
          (Nat.lt_succ_of_le hj)))
      rw [show f j k = _ from Set.indicator_of_mem hmem _]
      change (k : ℝ) ^ s ≤ ((2 : ℝ) ^ j) ^ s * 2
      calc
        _ ≤ ((2 : ℝ) ^ (j + 1)) ^ s := Real.rpow_le_rpow k.cast_nonneg (by exact_mod_cast h2.le) hs
        _ = ((2 : ℝ) ^ j) ^ s * (2 : ℝ) ^ s := by
          rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num)]
        _ ≤ _ := by gcongr; exact Real.rpow_le_self_of_one_le (by norm_num) (by linarith)
    _ = _ := integral_finsetSum _ (fun _ _ => integrable_level p n _)
    _ ≤ ∑ _i ∈ Finset.range (n + 1), 2 * (2 * p) ^ n := Finset.sum_le_sum fun i _ => hint i
    _ = _ := by simp; ring

private noncomputable abbrev momentBound (b : ℝ) (n : ℕ) := 2 * ((n : ℝ) + 1) ^ 2 * b ^ n

-- Starting at order 1/J, raise the moment order by 1/J at a time. Independence bounds
-- the minimum branch by the product of the two lower moments.
private lemma bootstrap_moments {p : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) {J : ℕ} (hJ : 0 < J)
    (hseed : ∀ n, moment p n (1 / (J : ℝ)) ≤ 2 * ((n : ℝ) + 1) * (2 * p) ^ n)
    (n j : ℕ) (hj : j ≤ J) :
    moment p n ((j : ℝ) / J) ≤ (momentBound (2 * p) n) ^ j := by
  have hp0 : 0 ≤ p := by linarith [hp.1]
  have hb : 1 ≤ 2 * p := by linarith [hp.1]
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  induction n generalizing j with
  | zero =>
    simp [moment, distanceLaw, momentBound, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)]
  | succ n ih =>
    let B := momentBound (2 * p) n
    let D := momentBound (2 * p) (n + 1)
    have hB : 0 ≤ B := by dsimp [B, momentBound]; positivity
    have hstep : (2 * p) * B + 2 * ((n : ℝ) + 1) * (2 * p) ^ n ≤ D := by
      dsimp [B, D, momentBound]
      push_cast
      rw [pow_succ (2 * p) n]
      have hb' : 0 ≤ (2 * p) ^ n := by positivity
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hb',
        mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg (by positivity : 0 ≤ 4 * (n : ℝ) + 6) hb'), hb']
    have hBD : B ≤ D := by
      nlinarith [mul_le_mul_of_nonneg_right hb hB,
        show 0 ≤ 2 * ((n : ℝ) + 1) * (2 * p) ^ n by positivity]
    cases j with
    | zero => simp [moment]
    | succ j =>
      have hs : 0 ≤ (j : ℝ) / J := by positivity
      have ht : 0 ≤ 1 / (J : ℝ) := by positivity
      have heq : (j : ℝ) / J + 1 / J = (↑(j + 1 : ℕ) : ℝ) / J := by push_cast; ring
      have hj' : (↑(j + 1 : ℕ) : ℝ) / J ≤ 1 := (div_le_one hJ').mpr (by exact_mod_cast hj)
      have h := moment_step_le (p := p) ⟨hp0, hp.2⟩ hs ht (heq ▸ hj') n
      rw [heq] at h
      refine h.trans ?_
      have hprod : (1 - p) * moment p n ((j : ℝ) / J) * moment p n (1 / (J : ℝ)) ≤
          B ^ j * (2 * ((n : ℝ) + 1) * (2 * p) ^ n) := by
        apply mul_le_mul _ (hseed _) (moment_nonneg ..) (pow_nonneg hB _)
        exact (mul_le_of_le_one_left (moment_nonneg ..) (by linarith)).trans (ih j (by omega))
      have hlarge := mul_le_mul_of_nonneg_left (ih (j + 1) hj) (by positivity : 0 ≤ 2 * p)
      change _ ≤ (2 * p) * B ^ (j + 1) at hlarge
      calc
        _ ≤ (2 * p) * B ^ (j + 1) + B ^ j * (2 * ((n : ℝ) + 1) * (2 * p) ^ n) :=
          add_le_add hlarge hprod
        _ = ((2 * p) * B + 2 * ((n : ℝ) + 1) * (2 * p) ^ n) * B ^ j := by ring
        _ ≤ D * D ^ j :=
          mul_le_mul hstep (pow_le_pow_left₀ hB hBD _) (pow_nonneg hB _) (hB.trans hBD)
        _ = _ := (pow_succ' D j).symm

private lemma upper_rate {d p : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) (hd : 0 < d) (hh : d < 1 / 2)
    (hz : (d / (1 - d)) ^ 2 * (Real.pi ^ 2 / 6) ≤ (2 * p - 1) / p) :
    distanceExponent p ≤ (1 / d + 1) * Real.log (2 * p) := by
  let J := ⌈1 / d⌉₊
  have hJreal : 1 / d ≤ (J : ℝ) := Nat.le_ceil _
  have hJ' : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJreal
  have hJ : 0 < J := Nat.cast_pos.mp hJ'
  have hsmall : 1 / (J : ℝ) ≤ d := (div_le_iff₀ hJ').mpr (by linarith [(div_le_iff₀ hd).mp hJreal])
  have hmean (n : ℕ) : expectedDistance p n ≤ momentBound (2 * p) n ^ J := by
    have h := bootstrap_moments hp hJ (seed_moment hp hd.le hh hz (by positivity) hsmall) n J le_rfl
    simpa [hJ'.ne', moment_one] using h
  have hb : 1 ≤ 2 * p := by linarith [hp.1]
  have hbp : 0 < 2 * p := zero_lt_one.trans_le hb
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def, add_assoc] using h
  have hlim : Tendsto (fun n : ℕ => (J : ℝ) *
      ((Real.log 2 / n + 2 * (Real.log ((n : ℝ) + 1) / n)) + Real.log (2 * p))) atTop
      (𝓝 ((J : ℝ) * Real.log (2 * p))) := by
    simpa using tendsto_const_nhds (x := (J : ℝ)) |>.mul
      (((tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add (hlog.const_mul 2)).add_const
        (Real.log (2 * p)))
  have hj := Nat.ceil_lt_add_one (show 0 ≤ 1 / d by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hj.le (Real.log_nonneg hb))
  apply le_of_tendsto_of_tendsto (tendsto_distanceExponent p) hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hl := Real.log_le_log (zero_lt_one.trans_le (expectedDistance_one_le p n)) (hmean n)
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  simp only [momentBound, Real.log_pow, Real.log_mul (by positivity : 2 * ((n : ℝ) + 1) ^ 2 ≠ 0)
    (pow_ne_zero _ hbp.ne'), Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero _ hn1.ne')] at hl
  field_simp
  simpa using hl

-- Use different binomial parameters for the upper and lower bounds. With r² = ε,
-- the two estimates for the scaled exponent approach K from opposite sides.
private lemma scaled_bounds (K ε r : ℝ) (hK : 0 < K) (hK2 : K ^ 2 = Real.pi ^ 2 / 6)
    (hr : 0 < r) (hr2 : r ^ 2 = ε) (hsmall : 4 * r < K * (1 - 2 * ε)) :
    K * (1 - 2 * ε) - 2 * r ≤ distanceExponent (1 / 2 + ε) / r ∧
    distanceExponent (1 / 2 + ε) / r ≤ K * (1 + 2 * ε) + 4 * r := by
  let p := 1 / 2 + ε
  have he : 0 < ε := hr2 ▸ sq_pos_of_pos hr
  have hv : 0 < 1 - 2 * ε := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hK.le h]
  have hp : p ∈ Set.Icc (1 / 2) 1 := by dsimp [p]; constructor <;> linarith
  have hp0 : 0 < p := by dsimp [p]; linarith
  have ha : 2 * (1 - p) = 1 - 2 * ε := by dsimp [p]; ring
  have hb : 2 * p = 1 + 2 * ε := by dsimp [p]; ring
  let A := K * (1 - 2 * ε) - 2 * r
  let B := K * (1 + 2 * ε) + 2 * r
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 < B := by dsimp [B]; positivity
  have hl : 0 < 2 * r / A := by positivity
  have hu : 0 < 2 * r / B := by positivity
  have hl1 : 2 * r / A ≤ 1 := (div_le_one hA).mpr (by dsimp [A]; linarith)
  have hu1 : 2 * r / B < 1 / 2 := (div_lt_iff₀ hB).mpr (by
    dsimp [B]; nlinarith [mul_pos hK he])
  have hzl : (2 * r / A) / (1 + 2 * r / A) = 2 * r / (K * (1 - 2 * ε)) := by
    rw [one_add_div hA.ne', div_div_div_cancel_right₀ hA.ne',
      show A + 2 * r = K * (1 - 2 * ε) by dsimp [A]; ring]
  have hzu : (2 * r / B) / (1 - 2 * r / B) = 2 * r / (K * (1 + 2 * ε)) := by
    rw [one_sub_div hB.ne', div_div_div_cancel_right₀ hB.ne',
      show B - 2 * r = K * (1 + 2 * ε) by dsimp [B]; ring]
  have hlow : 1 ≤ (2 * (1 - p)) ^ 2 *
      (1 + ((2 * r / A) / (1 + 2 * r / A)) ^ 2 * (Real.pi ^ 2 / 6)) := by
    rw [hzl, ha, ← hK2, mul_add, mul_one]
    have hc : (1 - 2 * ε) ^ 2 * ((2 * r / (K * (1 - 2 * ε))) ^ 2 * K ^ 2) = (2 * r) ^ 2 := by
      field_simp [hv.ne', hK.ne']
    rw [hc]
    nlinarith [sq_nonneg ε]
  have hupp : ((2 * r / B) / (1 - 2 * r / B)) ^ 2 * (Real.pi ^ 2 / 6) ≤ (2 * p - 1) / p := by
    rw [hzu, ← hK2, hb]
    have hc : (2 * r / (K * (1 + 2 * ε))) ^ 2 * K ^ 2 = (2 * r) ^ 2 / (1 + 2 * ε) ^ 2 := by
      field_simp
    rw [hc, div_le_div_iff₀ (by positivity) hp0]
    dsimp [p]
    rw [mul_pow, hr2]
    nlinarith [sq_nonneg ε, mul_nonneg he.le (sq_nonneg ε)]
  have hlo := lower_rate hl hl1 hp (by dsimp [p]; linarith) hlow
  have hup := upper_rate hp hu hu1 hupp
  rw [ha] at hlo
  rw [hb] at hup
  have hlog := Real.log_le_sub_one_of_pos hv
  have hlog' := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * ε)
  constructor
  · apply (le_div_iff₀ hr).mpr
    change A * r ≤ distanceExponent p
    rw [div_mul_eq_mul_div, le_div_iff₀ hA] at hlo
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * r by positivity)).mp
    calc
      2 * r * (A * r) = 2 * ε * A := by rw [← hr2]; ring
      _ ≤ (-(Real.log (1 - 2 * ε))) * A := mul_le_mul_of_nonneg_right (by linarith) hA.le
      _ ≤ _ := hlo
  · apply (div_le_iff₀ hr).mpr
    have hh := mul_le_mul_of_nonneg_left hlog' (by positivity : 0 ≤ 1 / (2 * r / B) + 1)
    have hh' := hup.trans hh
    rw [show 1 + 2 * ε - 1 = 2 * ε by ring] at hh'
    calc
      distanceExponent p ≤ _ := hh'
      _ = (K * (1 + 2 * ε) + 4 * r) * r := by dsimp [B]; rw [← hr2]; field_simp; ring

private lemma near_critical_limit :
    Tendsto (fun ε : ℝ => distanceExponent (1 / 2 + ε) / Real.sqrt ε)
      (𝓝[>] 0) (𝓝 (Real.pi / Real.sqrt 6)) := by
  let K := Real.pi / Real.sqrt 6
  have hK : 0 < K := by dsimp [K]; positivity
  have hK2 : K ^ 2 = Real.pi ^ 2 / 6 := by dsimp [K]; rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hi : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun ε : ℝ => K * (1 - 2 * ε)) (𝓝[>] 0) (𝓝 K) := by
    simpa using (tendsto_const_nhds (x := K)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hi.const_mul 2))
  have hp : Tendsto (fun ε : ℝ => K * (1 + 2 * ε)) (𝓝[>] 0) (𝓝 K) := by
    simpa using (tendsto_const_nhds (x := K)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add (hi.const_mul 2))
  have hsr : Tendsto (fun ε : ℝ => 4 * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by simpa using hs.const_mul 4
  have hboth := (hsr.eventually_lt hm hK).and self_mem_nhdsWithin
  have H := hboth.mono fun ε ⟨hlt, hε⟩ => scaled_bounds K ε (Real.sqrt ε) hK hK2
    (Real.sqrt_pos.mpr hε) (Real.sq_sqrt (le_of_lt hε)) hlt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun ε => K * (1 - 2 * ε) - 2 * Real.sqrt ε)
    (h := fun ε => K * (1 + 2 * ε) + 4 * Real.sqrt ε)
  · simpa using hm.sub (hs.const_mul 2)
  · simpa using hp.add hsr
  · exact H.mono fun _ h => h.1
  · exact H.mono fun _ h => h.2

/--
Resolved true: the exponent `α(p) = lim_n (1/n) log E[D_n(p)]` exists for every `p ∈ [0, 1]`,
`α(1/2) = 0`, so `δ(1/2) = 0` as Benjamini asked, and `α(1/2 + ε)` behaves like `π √(ε/6)` as `ε →
0+`. This module proves all three conclusions directly: existence of `α(p)` on `[0, 1]`, vanishing
at `p = 1/2`, and the right-hand scaling limit `lim_{ε→0+} α(1/2 + ε)/√ε = π/√6`.
Source: I. Benjamini, Euclidean vs. graph metric, in Erdős Centennial (Bolyai Soc. Math. Stud.
25, Springer 2013), Question 9.6, PDF p. 18; related literature: X. Chen, B. Derrida,
T. Duquesne and Z. Shi, The distance on the slightly supercritical random series-parallel
graph, Adv. Appl. Probab. (2025), doi:10.1017/apr.2025.10023 (not read; unverified).
-/
public theorem seriesParallelDistanceExponent_holds : seriesParallelDistanceExponent
    := by
  refine ⟨distanceExponent, fun p _ => tendsto_distanceExponent p, ?_, near_critical_limit⟩
  exact tendsto_nhds_unique (tendsto_distanceExponent _) critical_distance_exponent

end MathlibExt.Probability.SeriesParallelDistanceExponentAMR99Problem0069Wanted
