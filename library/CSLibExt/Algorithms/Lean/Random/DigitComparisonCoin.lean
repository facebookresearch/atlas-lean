/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.DDGTree
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A coin of any bias from fair bits

The digit-comparison tree of a sequence of binary digits `d` reads bits `b₀ b₁ …` and stops at
the first index `i` with `bᵢ ≠ dᵢ`, returning `dᵢ`. Fed independent fair bits, it outputs `true`
with probability `∑ᵢ dᵢ 2^{-(i+1)}`, it is still running after `n` flips with probability
`2^{-n}`, and it reads `2` bits on average.

## Implementation notes

* The prefix masses are computed directly on cylinders of the product measure: the runs still
  going after `n` flips are those whose first `n` bits are `d₀ … d_{n-1}`, and a run stops at
  flip `i + 1` with output `a` exactly when its first `i` bits agree with `d`, `bᵢ ≠ dᵢ` and
  `dᵢ = a`. The output law is the limit of the masses by depth `n`
  (`DDGTree.tendsto_prefixMass`).
* The digit `dᵢ` is `true` for `1`, and the digit sum is a sum of nonnegative reals.

## References

* L. Devroye, *Non-Uniform Random Variate Generation*, Springer, 1986, read in the author's
  posting of Chapter XV (the version read), Section 1.2, pp. 769–770.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Cslib.Algorithms.Lean.Sampling

-- The digit-comparison evaluation of a finite list of bits against the digits `d`: the digit at
-- the first mismatch, or `none` if the list agrees with `d` so far.
@[nolint docBlame]
def digitCompare : (ℕ → Bool) → List Bool → Option Bool
  | _, [] => none
  | d, b :: w => if b = d 0 then digitCompare (fun i => d (i + 1)) w else some (d 0)

-- Once the evaluation has returned a digit, appending bits does not change it.
theorem digitCompare_append (d : ℕ → Bool) (w u : List Bool) (a : Bool)
    (h : digitCompare d w = some a) : digitCompare d (w ++ u) = some a := by
  induction w generalizing d with
  | nil => simp [digitCompare] at h
  | cons b w ih =>
    simp only [digitCompare, List.cons_append] at h ⊢
    split_ifs at h ⊢ with hb
    · exact ih _ h
    · exact h

-- The digit-comparison tree of the digits `d`, as a DDG tree on `Bool`.
@[nolint docBlame]
def digitComparisonTree (d : ℕ → Bool) : DDGTree Bool where
  eval := digitCompare d
  absorbing := digitCompare_append d

-- The fair bias `1 / 2` as a point of the unit interval.
@[nolint docBlame]
noncomputable abbrev fairBias : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem digitCompare_ofFn_eq_none_iff (n : ℕ) (d bits : ℕ → Bool) :
    digitCompare d (List.ofFn fun i : Fin n => bits i) = none ↔ ∀ i < n, bits i = d i := by
  induction n generalizing d bits with
  | zero => simp [digitCompare]
  | succ n ih =>
    simp only [List.ofFn_succ, digitCompare, Fin.val_zero, Fin.val_succ]
    split_ifs with hb
    · rw [ih (fun i => d (i + 1)) (fun i => bits (i + 1))]
      constructor
      · intro h i hi
        rcases i with _ | i
        · exact hb
        · exact h i (by omega)
      · intro h i hi
        exact h (i + 1) (by omega)
    · simp only [false_iff, not_forall]
      exact ⟨0, by omega, hb⟩

private theorem digitCompare_ofFn_eq_some_iff (n : ℕ) (d bits : ℕ → Bool) (a : Bool) :
    digitCompare d (List.ofFn fun i : Fin n => bits i) = some a ↔
      ∃ i < n, (∀ j < i, bits j = d j) ∧ bits i ≠ d i ∧ d i = a := by
  induction n generalizing d bits with
  | zero => simp [digitCompare]
  | succ n ih =>
    simp only [List.ofFn_succ, digitCompare, Fin.val_zero, Fin.val_succ]
    split_ifs with hb
    · rw [ih (fun i => d (i + 1)) (fun i => bits (i + 1))]
      constructor
      · rintro ⟨i, hi, hpre, hne, hda⟩
        refine ⟨i + 1, by omega, fun j hj => ?_, hne, hda⟩
        rcases j with _ | j
        · exact hb
        · exact hpre j (by omega)
      · rintro ⟨i, hi, hpre, hne, hda⟩
        rcases i with _ | i
        · exact absurd hb hne
        · exact ⟨i, by omega, fun j hj => hpre (j + 1) (by omega), hne, hda⟩
    · constructor
      · intro h
        exact ⟨0, by omega, fun j hj => absurd hj (Nat.not_lt_zero _), hb, Option.some.inj h⟩
      · rintro ⟨i, hi, hpre, hne, hda⟩
        rcases i with _ | i
        · rw [hda]
        · exact absurd (hpre 0 (by omega)) hb

private theorem coinStream_fairBias_cylinder (s : Finset ℕ) (t : ℕ → Bool) :
    DDGTree.coinStream fairBias (Set.pi (s : Set ℕ) fun i => {t i}) = (2⁻¹ : ℝ≥0∞) ^ s.card := by
  have h := DDGTree.coinStream_half
  change DDGTree.coinStream fairBias = _ at h
  rw [h, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton (t i))]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, Finset.prod_const]

private theorem prefixMass_none (d : ℕ → Bool) (n : ℕ) :
    (digitComparisonTree d).prefixMass fairBias n none = (2⁻¹ : ℝ≥0∞) ^ n := by
  have hset : {bits | (digitComparisonTree d).evalPrefix n bits = none} =
      Set.pi ((Finset.range n : Finset ℕ) : Set ℕ) fun i => {d i} := by
    ext bits
    simp only [Set.mem_pi, Finset.coe_range, Set.mem_Iio, Set.mem_singleton_iff]
    exact digitCompare_ofFn_eq_none_iff n d bits
  rw [DDGTree.prefixMass, hset, coinStream_fairBias_cylinder, Finset.card_range]

private theorem prefixMass_some (d : ℕ → Bool) (n : ℕ) (a : Bool) :
    (digitComparisonTree d).prefixMass fairBias n (some a) =
      ∑ i ∈ Finset.range n, if d i = a then (2⁻¹ : ℝ≥0∞) ^ (i + 1) else 0 := by
  classical
  let t : ℕ → ℕ → Bool := fun i j => if j = i then !d i else d j
  have hset : {bits | (digitComparisonTree d).evalPrefix n bits = some a} =
      ⋃ i ∈ (Finset.range n).filter (fun i => d i = a),
        Set.pi ((Finset.range (i + 1) : Finset ℕ) : Set ℕ) fun j => {t i j} := by
    ext bits
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_range, Set.mem_pi,
      Finset.coe_range, Set.mem_Iio, Set.mem_singleton_iff, exists_prop]
    change digitCompare d _ = some a ↔ _
    rw [digitCompare_ofFn_eq_some_iff]
    constructor
    · rintro ⟨i, hi, hpre, hne, hda⟩
      refine ⟨i, ⟨hi, hda⟩, fun j hj => ?_⟩
      by_cases hji : j = i
      · subst hji
        simp only [t, ↓reduceIte]
        cases hb : bits j <;> cases hd : d j <;> simp_all
      · simp only [t, hji, ↓reduceIte]
        exact hpre j (by omega)
    · rintro ⟨i, ⟨hi, hda⟩, h⟩
      refine ⟨i, hi, fun j hj => ?_, ?_, hda⟩
      · have := h j (by omega)
        simpa [t, Nat.ne_of_lt hj] using this
      · have := h i (by omega)
        simp only [t, ↓reduceIte] at this
        rw [this]
        cases d i <;> simp
  rw [DDGTree.prefixMass, hset, measure_biUnion_finset, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [coinStream_fairBias_cylinder, Finset.card_range]
    · rfl
  · intro i hi i' hi' hne
    rw [Function.onFun, Set.disjoint_left]
    intro bits h1 h2
    simp only [Set.mem_pi, Finset.coe_range, Set.mem_Iio, Set.mem_singleton_iff] at h1 h2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have e1 := h1 i (by omega)
      have e2 := h2 i (by omega)
      simp only [t, ↓reduceIte, Nat.ne_of_lt hlt] at e1 e2
      rw [e1] at e2
      cases d i <;> simp at e2
    · have e1 := h1 i' (by omega)
      have e2 := h2 i' (by omega)
      simp only [t, ↓reduceIte, Nat.ne_of_lt hlt] at e1 e2
      rw [e2] at e1
      cases d i' <;> simp at e1
  · intro i _
    exact MeasurableSet.pi (Finset.range (i + 1)).countable_toSet
      fun j _ => measurableSet_singleton _

private theorem outputMass_eq_tsum (d : ℕ → Bool) (a : Bool) :
    (digitComparisonTree d).outputMass fairBias a =
      ∑' i, if d i = a then (2⁻¹ : ℝ≥0∞) ^ (i + 1) else 0 := by
  refine tendsto_nhds_unique ((digitComparisonTree d).tendsto_prefixMass fairBias a) ?_
  simp_rw [prefixMass_some]
  exact ENNReal.tendsto_nat_tsum _

private theorem tsum_two_inv_pow_succ : ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1) = 1 := by
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private theorem digitSum_coe (ρ : ℝ≥0) (d : ℕ → Bool)
    (hd : HasSum (fun i => if d i then (1 / 2 : ℝ≥0) ^ (i + 1) else 0) ρ) :
    ∑' i, (if d i = true then (2⁻¹ : ℝ≥0∞) ^ (i + 1) else 0) = ρ := by
  rw [← hd.tsum_eq, ENNReal.coe_tsum hd.summable]
  refine tsum_congr fun i => ?_
  split_ifs
  · rw [ENNReal.coe_pow, one_div, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
  · rfl

private theorem outputMass_true (ρ : ℝ≥0) (d : ℕ → Bool)
    (hd : HasSum (fun i => if d i then (1 / 2 : ℝ≥0) ^ (i + 1) else 0) ρ) :
    (digitComparisonTree d).outputMass fairBias true = ρ := by
  rw [outputMass_eq_tsum, digitSum_coe ρ d hd]

private theorem outputMass_false (ρ : ℝ≥0) (d : ℕ → Bool)
    (hd : HasSum (fun i => if d i then (1 / 2 : ℝ≥0) ^ (i + 1) else 0) ρ) :
    (digitComparisonTree d).outputMass fairBias false = 1 - (ρ : ℝ≥0∞) := by
  have hsplit : (∑' i, if d i = true then (2⁻¹ : ℝ≥0∞) ^ (i + 1) else 0) +
      (∑' i, if d i = false then (2⁻¹ : ℝ≥0∞) ^ (i + 1) else 0) = 1 := by
    rw [← tsum_add, ← tsum_two_inv_pow_succ]
    refine tsum_congr fun i => ?_
    cases d i <;> simp
  rw [digitSum_coe ρ d hd] at hsplit
  rw [outputMass_eq_tsum]
  exact ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top (by rw [add_comm]; exact hsplit)

private theorem summable_succ_pow_mul_half (k : ℕ) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ k * (1 / 2 : ℝ) ^ n := by
  have hs : Summable fun n : ℕ => (n : ℝ) ^ k * (1 / 2 : ℝ) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one k (by norm_num)
  have hs1 := (summable_nat_add_iff 1).mpr hs
  refine (hs1.mul_left 2).congr fun n => ?_
  simp only [Nat.cast_add, Nat.cast_one, pow_succ]
  ring

/-- **A coin of any bias from fair bits with two expected flips.** Let
$d_0 d_1 d_2 \dots \in \{0, 1\}^{\mathbb{N}}$, with the digit $1$ written `true`, and let
$\rho = \sum_{i \ge 0} d_i 2^{-(i+1)}$, a nonnegative real number.
The digit-comparison tree, a DDG tree on `Bool`, reads bits $b_0 b_1 \dots$ and, at the first
index $i$ with $b_i \ne d_i$, outputs $d_i$. Under independent fair bits:

1. it outputs $1$ with probability exactly $\rho$ and $0$ with probability exactly $1 - \rho$;
2. it is still running after $n$ flips with probability exactly $2^{-n}$, and its expected number
   of flips is exactly $2$, independently of $\rho$;
3. if the digit $d_n$, compared only when flip $n + 1$ is read, costs $w_n \ge 0$, the expected
   total cost is $\sum_{n \ge 0} w_n 2^{-n}$, which is finite whenever $w_n$ is bounded by a
   polynomial in $n$, that is, $w_n \le C (n + 1)^k$ for some $C \ge 0$ and $k \in \mathbb{N}$.

Here the probability of an output is the DDG tree's eventual output mass, the expected cost is
the DDG tree's expected cost, $\sum_{n \ge 0} w_n$ times the probability of still running after
$n$ flips, and the expected number of flips is the expectation of the stopping time.

Source's version: for $p \ne 1/2$ with binary expansion $p = 0.p_1 p_2 \dots$, Devroye's
Binomial$(1, p)$ generator reads random bits until the first $i$ with $B_i \ne p_i$ and returns $1$
if $B_i < p_i$ and $0$ otherwise. The source notes that it returns the indicator of $U \le p$ for
the uniform variate $U = 0.B_1 B_2 \dots$, recognizing the inversion method, and that the
probability of exiting after $i$ bits is $2^{-i}$, so that the expected number of bits is $2$,
independently of $p$. The case $\rho = 1/2$, the statement for every digit sequence with sum
$\rho$ (both binary expansions of a dyadic $\rho$, and all ones for $\rho = 1$), and the digit
costs of part 3 are derived here.

Source: L. Devroye, *Non-Uniform Random Variate Generation*, Springer, 1986, in the author's
posting of Chapter XV (the version read), Section 1.2, pp. 769–770. -/
theorem digitComparisonTree_spec (ρ : ℝ≥0) (d : ℕ → Bool)
    (hd : HasSum (fun i => if d i then (1 / 2 : ℝ≥0) ^ (i + 1) else 0) ρ) :
    ((digitComparisonTree d).outputMass fairBias true = ρ ∧
      (digitComparisonTree d).outputMass fairBias false = 1 - (ρ : ℝ≥0∞)) ∧
      (∀ n : ℕ, DDGTree.coinStream fairBias
        {bits | (n : ℕ∞) < (digitComparisonTree d).stopTime bits} = (2⁻¹ : ℝ≥0∞) ^ n) ∧
      ∫⁻ bits, ((digitComparisonTree d).stopTime bits : ℝ≥0∞) ∂DDGTree.coinStream fairBias = 2 ∧
      ∀ w : ℕ → ℝ≥0,
        (digitComparisonTree d).expectedCost fairBias w = ∑' n, (w n : ℝ≥0∞) * 2⁻¹ ^ n ∧
          ((∃ (C : ℝ≥0) (k : ℕ), ∀ n, w n ≤ C * (n + 1) ^ k) →
            (digitComparisonTree d).expectedCost fairBias w ≠ ⊤) := by
  set T := digitComparisonTree d
  have hrun (n : ℕ) : DDGTree.coinStream fairBias {bits | (n : ℕ∞) < T.stopTime bits} =
      (2⁻¹ : ℝ≥0∞) ^ n := by
    have hset : {bits | (n : ℕ∞) < T.stopTime bits} = {bits | T.evalPrefix n bits = none} :=
      Set.ext fun bits => T.lt_stopTime_iff bits n
    rw [hset]
    exact prefixMass_none d n
  have hcost (w : ℕ → ℝ≥0) : T.expectedCost fairBias w = ∑' n, (w n : ℝ≥0∞) * 2⁻¹ ^ n := by
    rw [DDGTree.expectedCost]
    exact tsum_congr fun n => by rw [prefixMass_none]
  refine ⟨⟨outputMass_true ρ d hd, outputMass_false ρ d hd⟩, hrun, ?_, fun w => ⟨hcost w, ?_⟩⟩
  · rw [← DDGTree.expectedCost_one, hcost]
    simp only [ENNReal.coe_one, one_mul]
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  · rintro ⟨C, k, hw⟩
    rw [hcost]
    have hsum : Summable fun n : ℕ => w n * (1 / 2 : ℝ≥0) ^ n := by
      refine NNReal.summable_of_le (f := fun n : ℕ => C * ((n : ℝ≥0) + 1) ^ k * (1 / 2) ^ n)
        (fun n => mul_le_mul_of_nonneg_right (hw n) (by positivity)) ?_
      rw [← NNReal.summable_coe]
      refine ((summable_succ_pow_mul_half k).mul_left (C : ℝ)).congr fun n => ?_
      push_cast
      ring
    have hcoe : (fun n => (w n : ℝ≥0∞) * 2⁻¹ ^ n) =
        fun n => ((w n * (1 / 2) ^ n : ℝ≥0) : ℝ≥0∞) := by
      funext n
      rw [ENNReal.coe_mul, ENNReal.coe_pow, one_div, ENNReal.coe_inv two_ne_zero,
        ENNReal.coe_ofNat]
    rw [hcoe]
    exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hsum

end Cslib.Algorithms.Lean.Sampling
