/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steps wasted by static batching of generations

How much of the decoding time does a static batch waste? A static batch decodes $B \ge 1$
generations together, one token per active generation per step, and holds all $B$ slots until its
longest generation ends. The numbers $X_j$ of tokens before the stop tokens are independent, with
$P(X_j=n)=(1-q)^n q$ for $n=0,1,\dots$ and a common stop probability $0<q\le 1$. Generation $j$ uses
$X_j+1$ useful slot-steps, including its stop step. The batch takes $\max_j (X_j + 1)$ steps, with
mean $\sum_{j=1}^{B} (-1)^{j+1} \binom{B}{j} / (1 - (1 - q)^j)$. The ratio of the mean number of
useful slot-steps to the mean number of slot-steps held tends to $1/H_B$ as $q \to 0$ from above,
where $H_B = 1 + 1/2 + \dots + 1/B$.

* `batchSteps`, `meanBatchSteps`: the number of steps $\max_j (x_j + 1)$ of a static batch whose
  generations emit $x_j$ tokens before their stop tokens, and the alternating sum
  $m(q) = \sum_{j=1}^{B} (-1)^{j+1} \binom{B}{j} / (1 - (1 - q)^j)$.
* `integral_batchSteps`: for $0 < q \le 1$ and independent geometric numbers of tokens of
  parameter $q$ before the stop tokens of $B$ generations, the mean number of steps of a static
  batch is $m(q)$.
* `usefulShare_eq`: for $B \ge 1$, $0 < q \le 1$ and independent geometric numbers of tokens of
  parameter $q$ before the stop tokens, the ratio of the mean number of useful slot-steps to the
  mean number of slot-steps held by a static batch is $1/(q\,m(q))$.
* `tendsto_usefulShare`: for $B \ge 1$, $1/(q\,m(q))$ tends to $1/H_B$ as $q \to 0$ from above.

**Reading.** For a static batch of $B \ge 1$ generations that stop independently with probability
$q \in (0, 1]$ at each step, the useful share, defined as the ratio of mean useful slot-steps to
mean held slot-steps, is $1/(q\,m(q))$, and it tends to $1/H_B$ as $q \to 0$ from above: $2/3$ for
$B = 2$. With $B = 2$ and $q = 1/2$ the batch takes $8/3$ steps on average and the share is $3/4$.

## References

* G.-I. Yu, J. S. Jeong, G.-W. Kim, S. Kim and B.-G. Chun, *Orca: A distributed serving system for
  transformer-based generative models*, 16th USENIX Symposium on Operating Systems Design and
  Implementation (OSDI), 2022.
* B. Eisenberg, *On the expectation of the maximum of IID geometric random variables*, Statist.
  Probab. Lett. 78 (2008), 135–143.
-/

@[expose] public section

namespace Cslib.MachineLearning.StaticBatchPadding

open MeasureTheory ProbabilityTheory Finset Filter Topology

/-- **The number of steps of a static batch, which holds its slots until its longest generation
ends.** For $B$ generations, generation $j$ emitting $x_j$ tokens before its stop token, the number
of decoding steps of the batch is $\max_j (x_j + 1)$; for $B = 0$ it is $0$, the supremum over an
empty set of natural numbers.

Source: introduced here as notation. -/
def batchSteps {B : ℕ} (x : Fin B → ℕ) : ℕ := univ.sup fun j => x j + 1

/-- **The alternating sum $\sum_{j=1}^{B} (-1)^{j+1} \binom{B}{j} / (1 - (1 - q)^j)$, the mean
number of steps of a static batch of $B$ generations with independent geometric numbers of tokens of
parameter $q \in (0, 1]$.** For a batch size $B$ and a real $q$, the value is that sum, a term whose
denominator is $0$ being $0$ by the convention $x/0 = 0$: for $q = 0$ every denominator is $0$ and
the value is $0$, and for $q = 2$ the terms of even $j$ are $0$; for $B = 0$ it is the empty sum
$0$. That it is the mean number of steps is the theorem on the integral of the number
of steps below.

Source: introduced here as notation. -/
noncomputable def meanBatchSteps (B : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ Icc 1 B, (-1) ^ (j + 1) * (B.choose j : ℝ) / (1 - (1 - q) ^ j)

section Proofs

-- the alternating sum of the binomial coefficients `C(B + 1, j + 1)` is one
private lemma sum_neg_one_pow_choose_succ (B : ℕ) :
    ∑ j ∈ range (B + 1), (-1 : ℝ) ^ j * ((B + 1).choose (j + 1) : ℝ) = 1 := by
  have h := Int.alternating_sum_range_choose_of_ne (n := B + 1) (by omega)
  rw [sum_range_succ'] at h
  have h' : (∑ j ∈ range (B + 1), ((-1 : ℤ) ^ (j + 1) * ((B + 1).choose (j + 1) : ℤ)) : ℝ) +
      1 = 0 := by
    exact_mod_cast (by simpa using h)
  push_cast at h'
  have : ∑ j ∈ range (B + 1), (-1 : ℝ) ^ j * ((B + 1).choose (j + 1) : ℝ) =
      -∑ j ∈ range (B + 1), (-1 : ℝ) ^ (j + 1) * ((B + 1).choose (j + 1) : ℝ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  linarith

-- the alternating sum `∑ (-1)^j C(B, j + 1) / (j + 1)` is the harmonic number `H_B`
private lemma sum_choose_div_eq_harmonic (B : ℕ) :
    ∑ j ∈ range B, (-1 : ℝ) ^ j * (B.choose (j + 1) : ℝ) / (j + 1) = harmonic B := by
  induction B with
  | zero => simp
  | succ B ih =>
    have hsplit : ∀ j ∈ range (B + 1), (-1 : ℝ) ^ j * ((B + 1).choose (j + 1) : ℝ) / (j + 1) =
        (-1 : ℝ) ^ j * ((B + 1).choose (j + 1) : ℝ) / (B + 1) +
          (-1 : ℝ) ^ j * (B.choose (j + 1) : ℝ) / (j + 1) := by
      intro j _
      have hc : ((B + 1).choose (j + 1) : ℝ) = (B.choose j : ℝ) + (B.choose (j + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ B j
      have hm : ((B + 1 : ℕ) : ℝ) * (B.choose j : ℝ) =
          ((B + 1).choose (j + 1) : ℝ) * (j + 1 : ℕ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq B j
      push_cast at hm
      have hj : (j : ℝ) + 1 ≠ 0 := by positivity
      have hB : (B : ℝ) + 1 ≠ 0 := by positivity
      have key : ((B + 1).choose (j + 1) : ℝ) / (j + 1) =
          ((B + 1).choose (j + 1) : ℝ) / (B + 1) + (B.choose (j + 1) : ℝ) / (j + 1) := by
        rw [div_add_div _ _ hB hj, div_eq_div_iff hj (mul_ne_zero hB hj)]
        linear_combination ((j : ℝ) + 1) * hm + ((j : ℝ) + 1) * ((B : ℝ) + 1) * hc
      calc (-1 : ℝ) ^ j * ((B + 1).choose (j + 1) : ℝ) / (j + 1)
          = (-1 : ℝ) ^ j * (((B + 1).choose (j + 1) : ℝ) / (j + 1)) := by ring
        _ = (-1 : ℝ) ^ j * (((B + 1).choose (j + 1) : ℝ) / (B + 1) +
            (B.choose (j + 1) : ℝ) / (j + 1)) := by rw [key]
        _ = _ := by ring
    rw [sum_congr rfl hsplit, sum_add_distrib, ← sum_div, sum_neg_one_pow_choose_succ,
      sum_range_succ, ih, Nat.choose_succ_self, harmonic_succ]
    push_cast
    ring

-- a sum over `1 ≤ j ≤ B` as a sum over `j < B` shifted by one
private lemma sum_Icc_one_eq (B : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Icc 1 B, g j = ∑ j ∈ range B, g (j + 1) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [add_comm 1]

-- `1 - (1 - q)^j = q ∑_{u < j} (1 - q)^u`
private lemma one_sub_pow_eq (q : ℝ) (j : ℕ) :
    1 - (1 - q) ^ j = q * ∑ u ∈ range j, (1 - q) ^ u := by
  have h := geom_sum_mul (1 - q) j
  linear_combination h

-- `1 - (1 - x)^B` expanded by the binomial theorem
private lemma one_sub_one_sub_pow (x : ℝ) (B : ℕ) :
    1 - (1 - x) ^ B = ∑ j ∈ Icc 1 B, (-1) ^ (j + 1) * (B.choose j : ℝ) * x ^ j := by
  have h := add_pow (-x) 1 B
  simp only [one_pow, mul_one] at h
  rw [show 1 - x = -x + 1 by ring, h, sum_range_succ', sum_Icc_one_eq]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [sub_add_cancel_right, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [neg_pow x (j + 1)]
  ring

end Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℕ}
  {q : unitInterval} {X : Fin B → Ω → ℕ}

section Proofs

-- the mean of a natural-number-valued variable with summable tails is their sum
private lemma integral_nat_eq_tsum {N : Ω → ℕ} (hN : AEMeasurable N P)
    (hs : Summable fun k : ℕ => P.real {ω | k < N ω}) :
    Integrable (fun ω => (N ω : ℝ)) P ∧ ∫ ω, (N ω : ℝ) ∂P = ∑' k : ℕ, P.real {ω | k < N ω} := by
  have hnull : ∀ k : ℕ, NullMeasurableSet {ω | k < N ω} P := fun k =>
    hN.nullMeasurable (measurableSet_Ioi (a := k))
  have hpt : ∀ ω, ENNReal.ofReal (N ω : ℝ) = ∑' k : ℕ, {ω | k < N ω}.indicator 1 ω := by
    intro ω
    rw [ENNReal.ofReal_natCast, tsum_eq_sum (s := range (N ω)) (fun k hk => by
      simp only [mem_range, not_lt] at hk
      simp [not_lt.2 hk])]
    rw [sum_congr rfl (g := fun _ => (1 : ENNReal)) (fun k hk => by
      simp [mem_range.1 hk])]
    simp
  have hlin : ∫⁻ ω, ENNReal.ofReal (N ω : ℝ) ∂P = ∑' k : ℕ, P {ω | k < N ω} := by
    simp_rw [hpt]
    rw [lintegral_tsum (f := fun k ω => {ω | k < N ω}.indicator 1 ω) (fun k => by
      exact (aemeasurable_const.indicator₀ (hnull k) :
        AEMeasurable ({ω | k < N ω}.indicator (fun _ => (1 : ENNReal))) P))]
    congr 1
    funext k
    exact lintegral_indicator_one₀ (hnull k)
  have hfin : ∑' k : ℕ, P {ω | k < N ω} = ENNReal.ofReal (∑' k : ℕ, P.real {ω | k < N ω}) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs]
    congr 1
    funext k
    rw [ofReal_measureReal]
  have hmeas : AEStronglyMeasurable (fun ω => (N ω : ℝ)) P :=
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp_aemeasurable hN).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[P] fun ω => (N ω : ℝ) := ae_of_all _ fun ω => Nat.cast_nonneg _
  refine ⟨⟨hmeas, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn, hlin, hfin]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, hlin, hfin,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ => measureReal_nonneg)]

-- a geometric variable is below `k` with probability `1 - (1 - q)^k`
omit [IsProbabilityMeasure P] in
private lemma measureReal_lt (hq : q ≠ 0) {Y : Ω → ℕ} (hY : HasLaw Y (geometricMeasure q) P)
    (k : ℕ) : P.real {ω | Y ω < k} = 1 - (1 - (q : ℝ)) ^ k := by
  have h := hY.measureReal_eq (p := fun n => n < k) (Set.to_countable _).measurableSet
  have hset : {n : ℕ | n < k} = ↑(range k) := by
    ext n
    simp
  rw [h, hset, ← sum_measureReal_singleton]
  simp_rw [geometricMeasure_real_singleton hq]
  rw [← sum_mul, one_sub_pow_eq, mul_comm]

-- the number of steps of the batch is a measurable function of the lengths
omit [IsProbabilityMeasure P] in
private lemma aemeasurable_batchSteps (hX : ∀ j, HasLaw (X j) (geometricMeasure q) P) :
    AEMeasurable (fun ω => batchSteps (fun j => X j ω)) P :=
  (measurable_of_countable batchSteps).comp_aemeasurable
    (AEMeasurable.of_eval fun j => (hX j).aemeasurable)

-- the batch takes more than `k` steps with probability `1 - (1 - (1 - q)^k)^B`
private lemma measureReal_lt_batchSteps (hq : q ≠ 0) (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (geometricMeasure q) P) (k : ℕ) :
    P.real {ω | k < batchSteps (fun j => X j ω)} = 1 - (1 - (1 - (q : ℝ)) ^ k) ^ B := by
  have hset : {ω | batchSteps (fun j => X j ω) ≤ k} =
      ⋂ j ∈ (univ : Finset (Fin B)), X j ⁻¹' {n | n < k} := by
    ext ω
    simp only [batchSteps, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Finset.sup_le_iff,
      mem_univ, forall_const, Nat.add_one_le_iff]
  have hle : P.real {ω | batchSteps (fun j => X j ω) ≤ k} = (1 - (1 - (q : ℝ)) ^ k) ^ B := by
    rw [hset, measureReal_def, hind.measure_inter_preimage_eq_mul univ
      (fun j _ => (Set.to_countable _).measurableSet), ENNReal.toReal_prod]
    simp_rw [← measureReal_def]
    have hj : ∀ j, P.real (X j ⁻¹' {n | n < k}) = 1 - (1 - (q : ℝ)) ^ k :=
      fun j => measureReal_lt hq (hX j) k
    simp_rw [hj]
    rw [prod_const, card_univ, Fintype.card_fin]
  have hcompl : {ω | k < batchSteps (fun j => X j ω)} =
      {ω | batchSteps (fun j => X j ω) ≤ k}ᶜ := by
    ext ω
    simp
  have hnull : NullMeasurableSet {ω | batchSteps (fun j => X j ω) ≤ k} P :=
    (aemeasurable_batchSteps hX).nullMeasurable (measurableSet_Iic (a := k))
  rw [hcompl, probReal_compl_eq_one_sub₀ hnull, hle]

-- a generation takes `1 / q` steps on average
private lemma integral_length (hq : q ≠ 0) {Y : Ω → ℕ} (hY : HasLaw Y (geometricMeasure q) P) :
    Integrable (fun ω => ((Y ω + 1 : ℕ) : ℝ)) P ∧ ∫ ω, ((Y ω + 1 : ℕ) : ℝ) ∂P = 1 / q := by
  have hr0 : (0 : ℝ) ≤ 1 - q := by linarith [q.2.2]
  have hr1 : (1 : ℝ) - q < 1 := by
    have : (0 : ℝ) < q := lt_of_le_of_ne q.2.1 (fun h => hq (Subtype.ext h.symm))
    linarith
  have htail : ∀ k : ℕ, P.real {ω | k < Y ω + 1} = (1 - (q : ℝ)) ^ k := by
    intro k
    have hcompl : {ω | k < Y ω + 1} = {ω | Y ω < k}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
      omega
    have hnull : NullMeasurableSet {ω | Y ω < k} P :=
      hY.aemeasurable.nullMeasurable (measurableSet_Iio (a := k))
    rw [hcompl, probReal_compl_eq_one_sub₀ hnull, measureReal_lt hq hY]
    ring
  have hY1 : AEMeasurable (fun ω => Y ω + 1) P :=
    (measurable_of_countable (fun n : ℕ => n + 1)).comp_aemeasurable hY.aemeasurable
  obtain ⟨hint, heq⟩ := integral_nat_eq_tsum hY1
    (by simp_rw [htail]; exact summable_geometric_of_lt_one hr0 hr1)
  refine ⟨hint, ?_⟩
  rw [heq]
  simp_rw [htail]
  rw [tsum_geometric_of_lt_one hr0 hr1]
  ring

end Proofs

section Proofs

-- the number of steps of the batch is integrable, with mean `meanBatchSteps B q`
private lemma batchSteps_integrable_eq (hq : q ≠ 0) (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (geometricMeasure q) P) :
    Integrable (fun ω => (batchSteps (fun j => X j ω) : ℝ)) P ∧
      ∫ ω, (batchSteps (fun j => X j ω) : ℝ) ∂P = meanBatchSteps B q := by
  have hq0 : (0 : ℝ) < q := lt_of_le_of_ne q.2.1 (fun h => hq (Subtype.ext h.symm))
  have hr0 : (0 : ℝ) ≤ 1 - q := by linarith [q.2.2]
  have hr1 : (1 : ℝ) - q < 1 := by linarith
  -- each tail is a finite combination of geometric sequences
  have htail : ∀ k : ℕ, P.real {ω | k < batchSteps (fun j => X j ω)} =
      ∑ j ∈ Icc 1 B, (-1) ^ (j + 1) * (B.choose j : ℝ) * ((1 - (q : ℝ)) ^ j) ^ k := by
    intro k
    rw [measureReal_lt_batchSteps hq hind hX, one_sub_one_sub_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [← pow_mul, ← pow_mul, mul_comm k j]
  have hsum : ∀ j ∈ Icc 1 B, Summable fun k : ℕ =>
      (-1) ^ (j + 1) * (B.choose j : ℝ) * ((1 - (q : ℝ)) ^ j) ^ k := by
    intro j hj
    have hj1 : j ≠ 0 := by have := (mem_Icc.1 hj).1; omega
    exact (summable_geometric_of_lt_one (pow_nonneg hr0 j) (pow_lt_one₀ hr0 hr1 hj1)).mul_left _
  obtain ⟨hint, heq⟩ := integral_nat_eq_tsum (aemeasurable_batchSteps hX)
    (by simp_rw [htail]; exact summable_sum hsum)
  refine ⟨hint, ?_⟩
  rw [heq]
  simp_rw [htail]
  rw [Summable.tsum_finsetSum hsum, meanBatchSteps]
  refine sum_congr rfl fun j hj => ?_
  have hj1 : j ≠ 0 := by have := (mem_Icc.1 hj).1; omega
  rw [tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg hr0 j) (pow_lt_one₀ hr0 hr1 hj1),
    div_eq_mul_inv]

end Proofs

/-- **For a stop probability $0 < q \le 1$ and independent geometric numbers of tokens before the
stop tokens of $B$ generations, a static batch takes
$\sum_{j=1}^{B} (-1)^{j+1} \binom{B}{j} / (1 - (1 - q)^j)$ steps on average.** Let
$X_0, \dots, X_{B-1}$ be independent random variables with the geometric law of parameter $q$,
$P(X_j = n) = (1 - q)^n q$, with $0 < q \le 1$. Then the mean of $\max_j (X_j + 1)$, taking the
empty maximum to be $0$, is $\sum_{j=1}^{B} (-1)^{j+1} \binom{B}{j} / (1 - (1 - q)^j)$.

Source: for the underlying expected maximum of i.i.d. geometric variables, see B. Eisenberg, *On the
expectation of the maximum of IID geometric random variables*, Statist. Probab. Lett. 78 (2008),
135–143. The statement is written here for stop-inclusive static batches, including the empty-batch
convention; the proof is derived here. -/
theorem integral_batchSteps (hq : q ≠ 0) (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (geometricMeasure q) P) :
    ∫ ω, (batchSteps (fun j => X j ω) : ℝ) ∂P = meanBatchSteps B q :=
  (batchSteps_integrable_eq hq hind hX).2

/-- **For $B \ge 1$ generations, a stop probability $0 < q \le 1$ and independent geometric numbers
of tokens before the stop tokens, the ratio of the mean number of useful slot-steps to the mean
number of slot-steps held by a static batch is $1/(q\,m)$, with $m$ the mean number of steps of the
batch.** Let $X_0, \dots, X_{B-1}$ be independent random variables with the geometric law of
parameter $q$, $0 < q \le 1$, and $B \ge 1$. Then the mean over all outcomes of $\sum_j (X_j + 1)$,
divided by $B$ times the mean of $\max_j (X_j + 1)$, is $1/(q\,m)$, where
$m = \sum_{j=1}^{B} (-1)^{j+1} \binom{B}{j} / (1 - (1 - q)^j)$.

Source: Request-level batching and iteration-level scheduling are discussed by G.-I. Yu, J. S.
Jeong, G.-W. Kim, S. Kim and B.-G. Chun, *Orca: A distributed serving system for transformer-based
generative models*, OSDI (2022). The ratio-of-means calculation for the specified independent
geometric model and its proof are given here. -/
theorem usefulShare_eq (hB : 1 ≤ B) (hq : q ≠ 0) (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (geometricMeasure q) P) :
    (∫ ω, ((∑ j, (X j ω + 1) : ℕ) : ℝ) ∂P) / (B * ∫ ω, (batchSteps (fun j => X j ω) : ℝ) ∂P) =
      1 / ((q : ℝ) * meanBatchSteps B q) := by
  have hq0 : (0 : ℝ) < q := lt_of_le_of_ne q.2.1 (fun h => hq (Subtype.ext h.symm))
  have hlen := fun j => integral_length hq (hX j)
  obtain ⟨hint, hmean⟩ := batchSteps_integrable_eq hq hind hX
  -- the mean number of useful slot-steps is `B / q`
  have hsum : ∫ ω, ((∑ j, (X j ω + 1) : ℕ) : ℝ) ∂P = B * (1 / q) := by
    simp_rw [Nat.cast_sum]
    rw [integral_finsetSum _ fun j _ => (hlen j).1]
    simp_rw [fun j => (hlen j).2]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the mean number of steps is at least the mean length of one generation
  have hpos : 0 < meanBatchSteps B q := by
    have h0 : ∫ ω, ((X ⟨0, by omega⟩ ω + 1 : ℕ) : ℝ) ∂P ≤
        ∫ ω, (batchSteps (fun j => X j ω) : ℝ) ∂P :=
      integral_mono (hlen _).1 hint fun ω => by
        exact_mod_cast Finset.le_sup (f := fun j => X j ω + 1) (mem_univ (⟨0, by omega⟩ : Fin B))
    rw [(hlen _).2, hmean] at h0
    exact lt_of_lt_of_le (by positivity) h0
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  rw [hsum, hmean]
  field_simp

/-- **For fixed $B \ge 1$, the reciprocal $1/(q\,m(q))$ for the alternating batch formula $m(q)$
tends to the reciprocal of the $B$th harmonic number as real $q$ tends to $0$ from above.** Let
$B \ge 1$ and let $m(q) = \sum_{j=1}^{B} (-1)^{j+1} \binom{B}{j} / (1 - (1 - q)^j)$. Then
$1/(q\,m(q))$ tends to $1/H_B$ as $q$ tends to $0$ from above, where $H_B = \sum_{k=1}^{B} 1/k$. The
theorem is about this formula, which is the ratio of the means for $0 < q \le 1$ by the theorem on
the useful share.

Source: for the underlying expected maximum of i.i.d. geometric variables, see B. Eisenberg, *On the
expectation of the maximum of IID geometric random variables*, Statist. Probab. Lett. 78 (2008),
135–143. This fixed-batch reciprocal-ratio limit is written here for the alternating formula, and
its proof is derived here. -/
theorem tendsto_usefulShare (hB : 1 ≤ B) :
    Tendsto (fun q : ℝ => 1 / (q * meanBatchSteps B q)) (𝓝[>] 0) (𝓝 (1 / (harmonic B : ℝ))) := by
  -- the terms `q / (1 - (1 - q)^j)` extend continuously to `1 / j` at `q = 0`
  set F : ℝ → ℝ := fun q => ∑ j ∈ Icc 1 B,
    (-1) ^ (j + 1) * (B.choose j : ℝ) / ∑ u ∈ range j, (1 - q) ^ u with hF
  have hF0 : Tendsto F (𝓝 0) (𝓝 (harmonic B : ℝ)) := by
    have hval : F 0 = harmonic B := by
      simp only [hF, sub_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
      rw [sum_Icc_one_eq, ← sum_choose_div_eq_harmonic]
      refine sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [← hval]
    refine tendsto_finsetSum _ fun j hj => ?_
    have hj : (1 : ℕ) ≤ j := (mem_Icc.1 hj).1
    refine Tendsto.div tendsto_const_nhds ?_ ?_
    · exact ((continuous_finsetSum _ fun u _ =>
        (continuous_const.sub continuous_id).pow u).tendsto 0)
    · simp only [sub_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast (show j ≠ 0 by omega)
  have heq : F =ᶠ[𝓝[>] 0] fun q => q * meanBatchSteps B q := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq0 : q ≠ 0 := ne_of_gt hq
    simp only [hF]
    rw [meanBatchSteps, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [one_sub_pow_eq q j, ← mul_div_assoc, mul_div_mul_left _ _ hq0]
  have hpos : (0 : ℚ) < harmonic B := by
    unfold harmonic
    exact sum_pos (fun u _ => by positivity) (nonempty_range_iff.2 (by omega))
  have hH : (harmonic B : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have h := (hF0.mono_left nhdsWithin_le_nhds).congr' heq
  exact (tendsto_const_nhds (x := (1 : ℝ))).div h hH

end Cslib.MachineLearning.StaticBatchPadding
