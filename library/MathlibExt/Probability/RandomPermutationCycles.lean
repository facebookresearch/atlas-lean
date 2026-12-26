/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.Moments.Variance
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import MathlibExt.Combinatorics.Enumerative.Stirling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycles of a uniform permutation

Read the cycles in order of their least elements, starting each at its least element. With $r$
labels still to read, record the rank of the next image among the remaining choices, ranking the
choice that closes the current cycle first. This encodes a permutation by one independent uniform
digit of each radix $r=1,\ldots,n$. Its zero digits mark the ends of the cycles.

The probability statements use the caller's measurable spaces on permutations and assume
measurable singletons. The limit theorems accept a family of such spaces, inferred by default.

Source: Rick Durrett, *Probability: Theory and Examples*, 5th ed.,
[Example 2.2.8 and Lemma 2.2.9, pp. 60–61](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=68).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Equiv MetaMathlibExt
open scoped ENNReal Topology

namespace ProbabilityTheory.RandomPermutation

private abbrev Digit {n : ℕ} (i : Fin n) := Fin (i.val + 1)

/-- **Cycle-ending indicator.** Write a permutation of $n$ labels in cycles in increasing order of
least element, starting each cycle there. For $0\le i<n$, this indicator is $1$ if the label in
position $n-i$ ends its cycle, and $0$ otherwise. Positions are numbered starting at $1$.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed.,
[Example 2.2.8, pp. 60–61](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=68). -/
@[expose] def cycleEnd {n : ℕ} (i : Fin n) (σ : Perm (Fin n)) : ℝ :=
  if encode n σ i = 0 then 1 else 0
where
  /-- **Mixed-radix encoding of a permutation by cycle exploration.** For $n$ labels this is a
  bijection between permutations and digit vectors $(d_j)_{0\le j<n}$ with $0\le d_j<j+1$.
  Start each cycle at its least label and read cycles in increasing order of those labels.
  When $n>0$, the first step sets $d_{n-1}$; each later step sets the next lower-indexed digit.
  The digit is the zero-based rank of the next image among the unused images, with the image
  closing the current cycle listed first and the other images in increasing order. Thus $0$
  closes the current cycle; the empty permutation corresponds to the empty digit vector.

  Source: R. Durrett, *Probability: Theory and Examples*, 5th ed., construction in the
  [proof of Lemma 2.2.9, p. 61](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=69),
  adapted here. -/
  encode : (m : ℕ) → Perm (Fin m) ≃ ((j : Fin m) → Fin (j.val + 1))
    | 0 => Equiv.ofUnique _ _
    | m + 1 => Perm.decomposeFin.trans <| (Equiv.prodCongrRight fun j ↦
        let order := Fin.cases (motive := fun _ ↦ Perm (Fin m)) 1 Fin.cycleRange j
        order.permCongr.trans (encode m)).trans <| Fin.snocEquiv (fun j ↦ Fin (j.val + 1))

private lemma count_relabel {n : ℕ} (τ σ : Perm (Fin n)) :
    cycleQuotientCount (τ.permCongr σ) = cycleQuotientCount σ := by
  have h : τ.permCongr σ = τ * σ * τ⁻¹ := rfl
  simp only [h, cycleQuotientCount_eq, Perm.card_fixedPoints, Perm.cycleType_conj]

/-- **Counting cycles by their ends.** The number of cycles of a permutation of $n$ labels,
including fixed points, is the sum of its $n$ cycle-ending indicators.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed.,
[Example 2.2.8, pp. 60–61](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=68). -/
theorem cycleQuotientCount_eq_sum_cycleEnd : ∀ {n : ℕ} (σ : Perm (Fin n)),
    (cycleQuotientCount σ : ℝ) = ∑ i, cycleEnd i σ := by
  intro n
  induction n with
  | zero => intro σ; simp [cycleQuotientCount]
  | succ n ih =>
    intro σ
    obtain ⟨⟨j, τ⟩, rfl⟩ := Perm.decomposeFin.symm.surjective σ
    rw [Fin.sum_univ_castSucc]
    simp only [cycleEnd, cycleEnd.encode, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.prodCongrRight_apply, Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last]
    change _ = (∑ i, cycleEnd i (_ : Perm (Fin n))) + _
    rw [← ih, count_relabel]
    cases j using Fin.cases with
    | zero => simp [cycleQuotientCount_decomposeFin_zero]
    | succ j => simp [cycleQuotientCount_decomposeFin_succ]

variable {n : ℕ}

local notation:max "𝕌" n:arg => uniformOn (Set.univ : Set (Perm (Fin n)))
private abbrev digitLaw (i : Fin n) := uniformOn (Set.univ : Set (Digit i))

section FixedSize

variable [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]

variable (n) in
private lemma code_preserving :
    MeasurePreserving (cycleEnd.encode n) (𝕌 n) (Measure.pi digitLaw) := by
  refine ⟨measurable_of_finite _, Measure.ext_of_singleton fun x ↦ ?_⟩
  have hpre : (cycleEnd.encode n) ⁻¹' {x} = {(cycleEnd.encode n).symm x} := by
    ext; simp [Equiv.eq_symm_apply]
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _), hpre,
    Measure.pi_singleton]
  have hc := Fintype.card_congr (cycleEnd.encode n)
  rw [Fintype.card_pi] at hc
  simp only [digitLaw, uniformOn_univ, Measure.count_singleton, one_div, hc, Nat.cast_prod]
  exact ENNReal.prod_inv_distrib (fun _ _ _ _ _ ↦ Or.inr (by simp))

private lemma digit_preserving (i : Fin n) :
    MeasurePreserving (fun σ ↦ cycleEnd.encode n σ i) (𝕌 n) (digitLaw i) :=
  (measurePreserving_eval digitLaw i).comp (code_preserving n)

variable (n) in
/-- **Independence of cycle endings.** For a uniform permutation of $n$ labels the $n$
cycle-ending indicators are mutually independent.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed.,
[Lemma 2.2.9, p. 61](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=69). -/
theorem iIndepFun_cycleEnd : iIndepFun (@cycleEnd n) (𝕌 n) := by
  have hd : iIndepFun (fun (i : Fin n) (σ : Perm (Fin n)) ↦ cycleEnd.encode n σ i) (𝕌 n) := by
    apply (iIndepFun_iff_map_fun_eq_pi_map fun _ ↦ (measurable_of_finite _).aemeasurable).2
    simpa only [(digit_preserving _).map_eq] using (code_preserving n).map_eq
  exact hd.comp (fun _ x ↦ if x = 0 then (1 : ℝ) else 0) (fun _ ↦ measurable_of_finite _)

/-- **Probability of closing a cycle.** For a uniform permutation of $n$ labels and $0\le i<n$,
the probability of a cycle ending at position $n-i$ is $1/(i+1)$.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed.,
[Lemma 2.2.9, p. 61](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=69). -/
theorem measureReal_cycleEnd_eq_one (i : Fin n) :
    (𝕌 n).real {σ | cycleEnd i σ = 1} = ((i.val : ℝ) + 1)⁻¹ := by
  have he : {σ | cycleEnd i σ = 1} = (fun σ ↦ cycleEnd.encode n σ i) ⁻¹' ({0} : Set (Digit i)) := by
    ext; simp [cycleEnd]
  rw [he, (digit_preserving i).measureReal_preimage (measurableSet_singleton _).nullMeasurableSet]
  simp [Measure.real_def, digitLaw, uniformOn_univ, ENNReal.toReal_add]

private lemma mean_end (i : Fin n) : (∫ σ, cycleEnd i σ ∂𝕌 n) = ((i.val : ℝ) + 1)⁻¹ := by
  rw [← measureReal_cycleEnd_eq_one, ← integral_indicator_one (MeasurableSet.of_discrete)]
  apply integral_congr_ae
  filter_upwards with σ
  by_cases h : cycleEnd.encode n σ i = 0 <;> simp [cycleEnd, h]

private lemma sum_inv (n : ℕ) : ∑ i : Fin n, ((i.val : ℝ) + 1)⁻¹ = harmonic n := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹)]
  simp [harmonic]

variable (n) in
/-- **Mean number of cycles.** For a uniform permutation of $n$ labels, the expected number of
cycles, counting fixed points, is the harmonic number $H_n$.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed.,
[Example 2.2.8, p. 61](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=69). -/
theorem integral_cycleQuotientCount : (∫ σ, (cycleQuotientCount σ : ℝ) ∂𝕌 n) = harmonic n := by
  simp_rw [cycleQuotientCount_eq_sum_cycleEnd]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  simp_rw [mean_end]
  exact sum_inv n

variable (n) in
/-- **Exact variance of the number of cycles.** For a uniform permutation of $n$ labels, the
variance of the number of cycles, counting fixed points, equals $\sum_{r=1}^n(1/r-1/r^2)$.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed.,
[Lemma 2.2.9, p. 61](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=69),
for the independent Bernoulli indicators and their probabilities. The exact sum is derived here. -/
theorem variance_cycleQuotientCount :
    Var[fun σ ↦ (cycleQuotientCount σ : ℝ); 𝕌 n] =
      ∑ i : Fin n, (((i.val : ℝ) + 1)⁻¹ - (((i.val : ℝ) + 1)⁻¹) ^ 2) := by
  classical
  have heq : (fun σ : Perm (Fin n) ↦ (cycleQuotientCount σ : ℝ)) = ∑ i, cycleEnd i := by
    ext σ; simpa only [Finset.sum_apply] using cycleQuotientCount_eq_sum_cycleEnd σ
  have hLp (i : Fin n) : MemLp (cycleEnd i) 2 (𝕌 n) :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).2
      (eLpNorm_lt_top_of_finite .of_discrete)
  rw [heq, IndepFun.variance_sum (fun i _ ↦ hLp i) (fun _ _ _ _ hij ↦
    (iIndepFun_cycleEnd n).indepFun hij)]
  have hv (i : Fin n) : Var[cycleEnd i; 𝕌 n] = ((i.val : ℝ) + 1)⁻¹ - (((i.val : ℝ) + 1)⁻¹)^2 := by
    have hs : cycleEnd i ^ 2 = cycleEnd i := by
      ext σ; by_cases h : cycleEnd.encode n σ i = 0 <;> simp [cycleEnd, Pi.pow_apply, h]
    rw [variance_eq_sub (hLp i), hs, mean_end]
  simp_rw [hv]

variable (n) in
/-- **Harmonic upper bound on the variance of the cycle count.** For a uniform permutation of $n$
labels, the variance of the number of cycles, counting fixed points, is at most $H_n$.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed.,
[Example 2.2.8, p. 61](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=69). -/
theorem variance_cycleQuotientCount_le :
    Var[fun σ ↦ (cycleQuotientCount σ : ℝ); 𝕌 n] ≤ harmonic n := by
  rw [variance_cycleQuotientCount, ← sum_inv]
  exact Finset.sum_le_sum fun i _ ↦ sub_le_self _ (sq_nonneg _)

end FixedSize

private lemma log_nat_atTop : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma harmonic_div_log :
    Tendsto (fun n : ℕ ↦ (harmonic n : ℝ) / Real.log n) atTop (𝓝 1) := by
  have h := (Real.tendsto_harmonic_sub_log.div_atTop log_nat_atTop).add_const 1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [log_nat_atTop.eventually_gt_atTop 0] with n hn
  change ((harmonic n : ℝ) - Real.log n) / Real.log n + 1 = _
  field_simp [ne_of_gt hn]
  ring

/-- **Concentration of the centered cycle count.** Let $K_n$ count all cycles of a uniform
permutation of $n$ labels and let $H_n$ be the $n$th harmonic number. For every $a>1/2$,
$(K_n-H_n)/(\log n)^a$ tends to zero in probability as $n$ tends to infinity: for each $c>0$,
the probability that its absolute value is at least $c$ tends to zero.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed.,
[Example 2.2.8, equation (∗), p. 61](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=69). -/
theorem tendsto_centered_cycleQuotientCount (a c : ℝ) (ha : 1 / 2 < a) (hc : 0 < c)
    (mPerm : ∀ n : ℕ, MeasurableSpace (Perm (Fin n)) := by infer_instance)
    [∀ n, MeasurableSingletonClass (Perm (Fin n))] :
    Tendsto (fun n : ℕ ↦ (𝕌 n) {σ | c ≤ |((cycleQuotientCount σ : ℝ) - harmonic n) /
      (Real.log n) ^ a|}) atTop (𝓝 0) := by
  have hpow := (tendsto_rpow_atTop (y := 2 * a - 1) (by linarith)).comp log_nat_atTop
  have hu := (harmonic_div_log.div_atTop hpow).div_const (c ^ 2)
  have hu' := ENNReal.tendsto_ofReal hu
  simp only [zero_div, ENNReal.ofReal_zero] at hu'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu' (Eventually.of_forall
    fun _ ↦ zero_le) _
  filter_upwards [log_nat_atTop.eventually_gt_atTop 0] with n hn
  let L := Real.log n
  have hL : 0 < L := hn
  have hb : 0 < L ^ a := Real.rpow_pos_of_pos hL _
  have hp : 0 < c * L ^ a := mul_pos hc hb
  have hX : MemLp (fun σ : Perm (Fin n) ↦ (cycleQuotientCount σ : ℝ)) 2 (𝕌 n) :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).2
      (eLpNorm_lt_top_of_finite .of_discrete)
  have h := meas_ge_le_variance_div_sq hX hp
  rw [integral_cycleQuotientCount] at h
  change (𝕌 n) {σ | c ≤ |((cycleQuotientCount σ : ℝ) - harmonic n) / L ^ a|} ≤ _
  simp_rw [abs_div, abs_of_pos hb, le_div_iff₀ hb]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ (harmonic n : ℝ) / (c * L ^ a) ^ 2 := by
      exact div_le_div_of_nonneg_right (variance_cycleQuotientCount_le n) (sq_nonneg _)
    _ = (harmonic n : ℝ) / L / L ^ (2 * a - 1) / c ^ 2 := by
      have hid : (L ^ a) ^ (2 : ℕ) = L * L ^ (2 * a - 1) := calc
        _ = L ^ (a * 2) := by rw [Real.rpow_mul hL.le, Real.rpow_two]
        _ = L ^ (1 + (2 * a - 1)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hL, Real.rpow_one]
      rw [mul_pow, hid]; ring

/-- **Weak law for the number of cycles.** If $K_n$ counts all cycles of a uniform permutation of
$n$ labels, then $K_n/\log n$ tends to $1$ in probability: for every $c>0$ the probability that
$|K_n/\log n-1|\ge c$ tends to zero.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed.,
[Example 2.2.8, conclusion after (∗), p. 61](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=69). -/
theorem tendsto_cycleQuotientCount_div_log (c : ℝ) (hc : 0 < c)
    (mPerm : ∀ n : ℕ, MeasurableSpace (Perm (Fin n)) := by infer_instance)
    [∀ n, MeasurableSingletonClass (Perm (Fin n))] :
    Tendsto (fun n : ℕ ↦ (𝕌 n) {σ | c ≤ |(cycleQuotientCount σ : ℝ) / Real.log n - 1|})
      atTop (𝓝 0) := by
  have h := tendsto_centered_cycleQuotientCount 1 (c / 2) (by norm_num) (half_pos hc)
  simp only [Real.rpow_one] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ zero_le) _
  have hm := (harmonic_div_log.sub_const 1).abs
  simp only [sub_self, abs_zero] at hm
  filter_upwards [hm.eventually_lt_const (half_pos hc)] with n hn
  refine measure_mono fun σ hσ ↦ ?_
  change c ≤ |(cycleQuotientCount σ : ℝ) / Real.log n - 1| at hσ
  change |(harmonic n : ℝ) / Real.log n - 1| < c / 2 at hn
  change c / 2 ≤ |((cycleQuotientCount σ : ℝ) - harmonic n) / Real.log n|
  rw [sub_div]
  linarith [abs_sub_le ((cycleQuotientCount σ : ℝ) / Real.log n)
    ((harmonic n : ℝ) / Real.log n) 1]

end ProbabilityTheory.RandomPermutation
