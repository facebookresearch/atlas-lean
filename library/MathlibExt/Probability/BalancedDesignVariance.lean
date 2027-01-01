/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.Probability.Causality.CausalIdentification
import Mathlib.Tactic

/-!
# Minimax variance for fixed-size subset sampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, p. 68. Vadhan averages sampled oracle
values and gives a tail inequality for pairwise independent samples. Here draws comprise a
fixed-size subset, so pair balance rather than independent repetition gives the finite minimax
variance.
-/

open Finset

namespace MathlibExt.Probability.BalancedDesignVariance

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "N" => Fintype.card I
local notation "level" => fun n ↦ Finset.powersetCard n (Finset.univ : Finset I)

/-- **Expectation on subsets of fixed size.** For a finite population $I$ of size $N$,
sum the statistic $f$ against the weights $w$ on its $n$-element subsets. Values of $w$
outside that layer have no effect.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Algorithm 2.24, p. 24, samples uniform oracle locations. Here randomness selects a
fixed-size subset with a possibly nonuniform law. -/
@[expose] public noncomputable def avg (n : ℕ) (w f : Finset I → ℝ) := ∑ S ∈ level n, w S * f S

/-- **Inclusion probability.** For a size-$n$ law on a finite population, sum the masses
of the samples containing a prescribed subset $U$. Singletons and pairs determine the first
two moments of a binary population estimate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Proposition 3.28, p. 68, concerns pairwise independence. Here joint inclusion is measured
without assuming independence. -/
@[expose] public noncomputable def inc (n : ℕ) (w : Finset I → ℝ) (U : Finset I) :=
  avg n w fun S ↦ if U ⊆ S then 1 else 0

/-- **Fair design.** Size-$n$ samples have nonnegative mass summing to one and each of the
$N$ individuals has inclusion probability $n/N$. When the sample mean is used below $n>0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Algorithm 2.24, p. 24, uses uniform draws. This definition instead requires equal
individual inclusion in an arbitrary fixed-size subset law. -/
@[expose] public def Fair (n : ℕ) (w : Finset I → ℝ) : Prop :=
  (∀ S ∈ level n, 0 ≤ w S) ∧ (∑ S ∈ level n, w S) = 1 ∧ ∀ i : I, inc n w {i} = n / (N : ℝ)

/-- **Simple random sampling.** Each size-$n$ sample from $N$ individuals has weight
$1/\binom Nn$. The function gives this same value to every subset of $I$, whatever its
size. For $0<N$ and $n≤N$ it is positive off the size-$n$ layer too and is not a probability
mass function on all subsets of $I$; only its values on $n$-element subsets form a law.
For $N=n=0$ the only subset has weight one. For $n>N$ the function is identically zero.
Averages against it agree with `Causality.randExp`
(`avg_simple_eq_randExp`).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Algorithm 2.24, p. 24, estimates an average. The comparator here is uniform sampling
*without replacement*, not the independent draws in the algorithm. -/
@[expose] public noncomputable def simple (n : ℕ) (_ : Finset I) : ℝ := 1 / (N).choose n

omit [DecidableEq I] in
/-- **Uniform averages agree with complete randomization.** For every size $n$ and every
statistic $f$ of a subset, the average of $f$ against the simple-random-sampling weights on
$n$-element subsets equals `Causality.randExp n f`, the sum of $f$ over the $n$-element subsets
of $I$ divided by $\binom Nn$ (both sides are $0$ when $n>N$). -/
public theorem avg_simple_eq_randExp (n : ℕ) (f : Finset I → ℝ) :
    avg n (simple n) f = MathlibExt.Probability.Causality.randExp n f := by
  simp only [avg, simple, MathlibExt.Probability.Causality.randExp, ← mul_sum]
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_one]

private theorem simple_inc {n : ℕ} (hn : n ≤ N) (U : Finset I) :
    inc n (simple n) U = (n.choose U.card : ℝ) / (N).choose U.card := by
  classical
  have hN := card_le_univ U
  have pos : 0 < ((N).choose n : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have pos' : 0 < ((N).choose U.card : ℝ) := by exact_mod_cast Nat.choose_pos hN
  unfold inc avg simple
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul]
  by_cases h : U.card ≤ n
  · rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) h, card_univ]
    field_simp; exact_mod_cast (mul_comm _ _).trans (Nat.choose_mul (n := N) h).symm
  · have he : (level n).filter (fun T ↦ U ⊆ T) = ∅ := filter_eq_empty_iff.mpr fun T ht hh ↦
      h ((card_le_card hh).trans (mem_powersetCard.mp ht).2.le)
    simp [he, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

private theorem choose_two (m : ℕ) : (m.choose 2 : ℝ) * 2 = m * ((m : ℝ) - 1) := by
  cases m with
  | zero => norm_num
  | succ d => simpa [Nat.choose_one_right] using
      congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq (d + 1) 1)

private noncomputable def rate (m n : ℕ) : ℝ := (n : ℝ) * (n - 1) / ((m : ℝ) * (m - 1))

/-- **Uniform design inclusions.** For $N≥2$ and $0≤n≤N$, simple random sampling is fair
and includes each distinct pair with probability $n(n-1)/(N(N-1))$. This covers the
empty comparison layer, whose mean will not be divided by its size, and the census $n=N$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Proposition 3.28, p. 68, uses independent pairs. The distinct-pair rate here is the
without-replacement value. -/
public theorem simple_design {n : ℕ} (hN : 2 ≤ N) (hn : n ≤ N) : Fair n (simple n : Finset I → ℝ) ∧
    ∀ i j : I, i ≠ j → inc n (simple n) {i, j} = (n : ℝ) * (n - 1) / ((N : ℝ) * (N - 1)) := by
  have pos : 0 < ((N).choose n : ℝ) := by exact_mod_cast Nat.choose_pos hn
  refine ⟨⟨fun _ _ ↦ by unfold simple; positivity, ?_, fun i ↦ by simp [simple_inc hn]⟩, ?_⟩
  · simp [simple, card_powersetCard, pos.ne']
  · intro i j hij; rw [simple_inc hn, card_pair hij]
    have h2 : 0 < ((N).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hN
    have NN : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hd : (N : ℝ) * (N - 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    apply (div_eq_div_iff h2.ne' hd).mpr
    rw [← choose_two N, ← choose_two n]; ring

/-- **Squared-error risk on a binary population.** The marked set $T$ represents the ones;
its population mean is $|T|/N$ and the size-$n$ sample mean is $|S∩T|/n$. For a fair law
their expected squared difference is the estimator variance when $0<n≤N$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Algorithm 2.24, p. 24, outputs a sample average. Here the error is computed for a finite
binary population sampled by a subset design. -/
@[expose] public noncomputable def risk (n : ℕ) (w : Finset I → ℝ) (T : Finset I) :=
  avg n w fun S ↦ (((S ∩ T).card : ℝ) / n - T.card / (N : ℝ)) ^ 2

omit [DecidableEq I] in
private theorem exchange (n : ℕ) (w : Finset I → ℝ) {J : Type*} (T : Finset J)
    (f : J → Finset I → ℝ) :
    avg n w (fun S ↦ ∑ i ∈ T, f i S) = ∑ i ∈ T, avg n w (f i) := by
  simp only [avg, mul_sum]; rw [sum_comm]

private noncomputable def bit (i : I) (S : Finset I) : ℝ := if i ∈ S then 1 else 0
omit [Fintype I] in
private theorem sum_bit (T S : Finset I) : (∑ i ∈ T, bit i S) = (S ∩ T).card := by
  simp [bit, inter_comm]

private theorem first {n : ℕ} {w : Finset I → ℝ} (h : Fair n w) (T : Finset I) :
    avg n w (fun S ↦ ((S ∩ T).card : ℝ)) = T.card * (n / (N : ℝ)) := by
  simp_rw [← sum_bit, exchange]; have he (i : I) : avg n w (bit i) = n / (N : ℝ) := by
    change avg n w (fun S ↦ if i ∈ S then 1 else 0) = _
    simpa only [inc, singleton_subset_iff] using h.2.2 i
  simp [he]

private theorem second (n : ℕ) (w : Finset I → ℝ) (T : Finset I) :
    avg n w (fun S ↦ (((S ∩ T).card : ℝ)) ^ 2) = ∑ i ∈ T, ∑ j ∈ T, inc n w {i, j} := by
  simp_rw [← sum_bit, sq, Finset.sum_mul_sum, exchange]; apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; unfold inc avg; apply Finset.sum_congr rfl; intro S _
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [bit, insert_subset_iff, singleton_subset_iff, hi, hj]

private theorem balanced2 {n : ℕ} {w : Finset I → ℝ} (h : Fair n w)
    (hb : ∀ i j : I, i ≠ j → inc n w {i, j} = rate N n) (T : Finset I) :
    avg n w (fun S ↦ ((S ∩ T).card : ℝ) ^ 2) =
      T.card * (n / (N : ℝ)) + T.card * (T.card - 1 : ℝ) * rate N n := by
  rw [second]
  have he (i j : I) : inc n w {i, j} =
      (if j = i then n / (N : ℝ) - rate N n else 0) + rate N n := by
    by_cases e : j = i
    · subst j; simp [h.2.2]
    · simp [e, hb i j (Ne.symm e)]
  simp_rw [he, sum_add_distrib]; simp +contextual; ring

omit [DecidableEq I] in
private theorem quadratic (n : ℕ) (w : Finset I → ℝ) (f : Finset I → ℝ) (d c : ℝ) :
    avg n w (fun S ↦ (f S / d - c) ^ 2) = avg n w (fun S ↦ f S ^ 2) / d ^ 2 -
      2 * c / d * avg n w f + c ^ 2 * ∑ S ∈ level n, w S := by
  unfold avg; simp only [sum_div, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply Finset.sum_congr rfl; intro S _; ring

/-- **Fairness suffices for unbiasedness.** In a finite population of size $N$, take a
size-$n$ sample with $n>0$ and equal inclusion probabilities. For any marked subset $T$ the
expected sample mean equals $|T|/N$, regardless of the joint inclusion probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Algorithm 2.24, p. 24, averages uniform oracle draws. Here the first-order inclusion
condition replaces the independent sampling model. -/
public theorem unbiased {n : ℕ} {w : Finset I → ℝ} (hn : 0 < n) (h : Fair n w) (T : Finset I) :
    avg n w (fun S ↦ ((S ∩ T).card : ℝ) / n) = T.card / (N : ℝ) := by
  have hh : avg n w (fun S ↦ ((S ∩ T).card : ℝ) / n) =
      avg n w (fun S ↦ ((S ∩ T).card : ℝ)) / n := by
    simp [avg, sum_div, mul_div_assoc]
  rw [hh, first h]; field_simp

/-- **Equal pair inclusion gives the finite-population variance.** Assume $N≥2$, $0<n≤N$,
equal first-order inclusion, and the simple random sampling inclusion rate for every pair.
On any binary population with $q$ ones the estimate is unbiased and its risk is
$q(N-q)(N-n)/(nN^2(N-1))$. This includes $q=0,N$ and $n=1,N$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Proposition 3.28, p. 68, bounds a tail using pairwise independent observations. Here
balanced joint inclusion instead gives an exact variance. -/
public theorem balanced {n : ℕ} {w : Finset I → ℝ} (hN : 2 ≤ N) (hn : 0 < n) (h : Fair n w)
    (hb : ∀ i j : I, i ≠ j → inc n w {i, j} = (n : ℝ) * (n - 1) / ((N : ℝ) * (N - 1)))
    (T : Finset I) :
    let q : ℝ := T.card
    avg n w (fun S ↦ ((S ∩ T).card : ℝ) / n) = q / N ∧
    risk n w T = q * (N - q) * (N - n) / (n * N ^ 2 * (N - 1)) := by
  intro q; have NN : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd : (N : ℝ) - 1 ≠ 0 := by linarith
  refine ⟨unbiased hn h T, ?_⟩
  rw [risk, quadratic, first h, balanced2 h hb, h.2.1, mul_one]; dsimp [q, rate]
  field_simp; ring

/-- **Risk averaged over all weight-$q$ binary populations.** For $N≥2$, $0<n≤N$ and
$0≤q≤N$, every fair size-$n$ design has the same average risk as simple random sampling.
The average is uniform over all $q$-subsets of marked individuals, not over design choices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Algorithm 2.24, p. 24, estimates an oracle mean. This fixed-layer identity follows here by
exchanging the random marked set and the sample. -/
public theorem average {n q : ℕ} {w : Finset I → ℝ} (hN : 2 ≤ N) (hn : 0 < n) (hq : q ≤ N)
    (h : Fair n w) :
    avg q (simple q) (risk n w) = (q : ℝ) * (N - q) * (N - n) / (n * N ^ 2 * (N - 1)) := by
  let V := (q : ℝ) * (N - q) * (N - n) / (n * N ^ 2 * (N - 1))
  have ⟨hf, hb⟩ := simple_design hN hq
  have NN : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd : (N : ℝ) - 1 ≠ 0 := by linarith
  have localRisk (S : Finset I) (hs : S ∈ level n) :
      avg q (simple q) (fun T ↦ (((T ∩ S).card : ℝ) / n - q / (N : ℝ)) ^ 2) = V := by
    rw [quadratic, first hf, balanced2 hf hb, hf.2.1, (mem_powersetCard.mp hs).2]
    dsimp [V, rate]; field_simp; ring
  calc _ = ∑ T ∈ level q, ∑ S ∈ level n, w S * (simple q T *
              (((T ∩ S).card : ℝ) / n - q / (N : ℝ)) ^ 2) := by
             unfold avg risk avg; apply Finset.sum_congr rfl; intro T hT
             rw [mul_sum, (mem_powersetCard.mp hT).2]; apply Finset.sum_congr rfl
             intro S _; dsimp only; rw [inter_comm S T]; ring
       _ = _ := by rw [sum_comm]; simp_rw [← mul_sum]; change (∑ S ∈ level n, w S * avg q _ _) = _
                   calc _ = ∑ S ∈ level n, w S * V :=
                              Finset.sum_congr rfl fun S hs ↦ by rw [localRisk S hs]
                        _ = _ := by rw [← sum_mul, h.2.1, one_mul]

/-- **Average risk under complete randomization of the marked set.** For $N≥2$, $0<n≤N$ and
$0≤q≤N$, and every fair size-$n$ design, `Causality.randExp q` of the risk (its average over
the $q$-element marked sets $T$, uniformly) equals $q(N-q)(N-n)/(nN^2(N-1))$. -/
public theorem randExp_risk {n q : ℕ} {w : Finset I → ℝ} (hN : 2 ≤ N) (hn : 0 < n) (hq : q ≤ N)
    (h : Fair n w) :
    MathlibExt.Probability.Causality.randExp q (risk n w) =
      (q : ℝ) * (N - q) * (N - n) / (n * N ^ 2 * (N - 1)) := by
  rw [← avg_simple_eq_randExp, average hN hn hq h]

/-- **Minimax and equalizer criterion at each weight.** Among $N≥2$ individuals sample
$n>0$ with equal first inclusions. For $0≤q≤N$, the simple design's constant risk is a
lower bound on every design's worst risk over weight-$q$ populations. Attaining this
ceiling is equivalent to matching the simple design on *every* such population.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Proposition 3.28, p. 68, gives a probability bound. This minimax and equality conclusion
uses the design-independent average, not a tail inequality. -/
public theorem minimax {n q : ℕ} {w : Finset I → ℝ} (hN : 2 ≤ N) (hn : 0 < n) (hq : q ≤ N)
    (h : Fair n w) : let V := (q : ℝ) * (N - q) * (N - n) / (n * N ^ 2 * (N - 1))
    (∃ T ∈ level q, V ≤ risk n w T) ∧
    ((∀ T ∈ level q, risk n w T ≤ V) ↔ ∀ T ∈ level q, risk n w T = V) := by
  intro V; have hp : 0 < ((N).choose q : ℝ) := by exact_mod_cast Nat.choose_pos hq
  have eqn := average hN hn hq h
  have hs : ∑ T ∈ level q, risk n w T = ∑ _T ∈ level q, V := by
    simp only [avg, simple, ← mul_sum] at eqn
    change 1 / ((N).choose q : ℝ) * _ = V at eqn
    rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul, ← eqn]; field_simp
  have ne : (level q).Nonempty := card_pos.mp (by simpa [card_powersetCard] using Nat.choose_pos hq)
  exact ⟨exists_le_of_sum_le ne hs.ge, ⟨fun hle ↦ (sum_eq_sum_iff_of_le hle).mp hs,
    fun hh T ht ↦ (hh T ht).le⟩⟩

private theorem row {n : ℕ} {w : Finset I → ℝ} (h : Fair n w) (i : I) :
    ∑ j : I, inc n w {i, j} = n * (n / (N : ℝ)) := by
  have he (j : I) : inc n w {i, j} = avg n w (fun S ↦ bit i S * bit j S) := by
    unfold inc avg; apply Finset.sum_congr rfl; intro S _
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [bit, insert_subset_iff, hi, hj]
  simp_rw [he, ← exchange, ← mul_sum, sum_bit, inter_univ]; rw [← h.2.2 i]
  simp only [avg, inc]; rw [mul_sum]; apply Finset.sum_congr rfl; intro S hS
  rw [(mem_powersetCard.mp hS).2]; by_cases hi : i ∈ S <;> simp [bit, hi, mul_comm]

omit [DecidableEq I] in
private theorem descend (d : I → I → ℝ) (sym : ∀ i j, d i j = d j i) (diag : ∀ i, d i i = 0)
    (hz : ∀ i, ∑ j, d i j = 0) {q : ℕ} (hq : q + 2 ≤ N)
    (H : ∀ T : Finset I, T.card = q → ∑ i ∈ T, ∑ j ∈ T, d i j = 0) {m : ℕ} (hm : m ≤ q) :
    ∀ T : Finset I, T.card = m → ∑ i ∈ T, ∑ j ∈ T, d i j = 0 := by
  classical
  induction hm using Nat.decreasingInduction with
  | self => exact H
  | of_succ m hm ih =>
    intro T ht; let A := ∑ i ∈ T, ∑ j ∈ T, d i j
    have step (a) (ha : a ∈ Tᶜ) : A + 2 * ∑ i ∈ T, d i a = 0 := by
      have hn := mem_compl.mp ha
      have hh := ih (insert a T) (by rw [card_insert_of_notMem hn, ht])
      simp only [sum_insert hn, diag, zero_add, sum_add_distrib] at hh
      have same : (∑ i ∈ T, d a i) = ∑ i ∈ T, d i a := Finset.sum_congr rfl fun i _ ↦ sym a i
      rw [same] at hh; dsimp [A]; linarith
    have outer (i) : (∑ a ∈ Tᶜ, d i a) = -(∑ a ∈ T, d i a) := by
      have hh := sum_compl_add_sum T (d i); rw [hz] at hh; linarith
    have hh := sum_eq_zero step
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      sum_comm (s := Tᶜ) (t := T) (f := fun a i ↦ d i a)] at hh
    simp only [outer, sum_neg_distrib] at hh
    have pos : 2 < Tᶜ.card := by rw [card_compl, ht]; omega
    change (Tᶜ.card : ℝ) * A + 2 * -A = 0 at hh
    have hp : (Tᶜ.card : ℝ) - 2 ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast pos.ne')
    exact (mul_eq_zero.mp (show ((Tᶜ.card : ℝ) - 2) * A = 0 by linarith)).resolve_left hp

/-- **Pair regularity is necessary and sufficient at every interior weight.** For $N≥4$,
$0<n≤N$ and $2≤q≤N-2$, a fair design is minimax on weight-$q$ binary signals exactly when
each distinct pair has its simple-random-sampling inclusion probability. Thus two-ones
populations already test optimality at every interior weight. The endpoints are excluded:
singletons and their complements cannot distinguish pair inclusions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Proposition 3.28, p. 68, concerns pairwise independent tails. The fixed-size minimax
equality and its converse below are established separately. -/
public theorem rigidity {n q : ℕ} {w : Finset I → ℝ} (hn : 0 < n) (hnN : n ≤ N) (hq : 2 ≤ q)
    (hN : q + 2 ≤ N) (h : Fair n w) :
    (∀ T ∈ level q, risk n w T ≤ (q : ℝ) * (N - q) * (N - n) / (n * N ^ 2 * (N - 1))) ↔
      ∀ i j : I, i ≠ j → inc n w {i, j} = (n : ℝ) * (n - 1) / ((N : ℝ) * (N - 1)) := by
  have h2 : 2 ≤ N := by omega
  have ⟨hs, hb⟩ := simple_design h2 hnN
  constructor
  · intro hh; have flat := (minimax h2 hn (by omega : q ≤ N) h).2.mp hh
    let d (i j : I) := inc n w {i, j} - inc n (simple n) {i, j}
    have sym (i j) : d i j = d j i := by simp only [d, pair_comm i j]
    have diag (i) : d i i = 0 := by simp [d, h.2.2, hs.2.2]
    have hz (i) : ∑ j, d i j = 0 := by simp only [d, sum_sub_distrib, row h, row hs, sub_self]
    have HD (T : Finset I) (ht : T.card = q) : ∑ i ∈ T, ∑ j ∈ T, d i j = 0 := by
      have hh := flat T (mem_powersetCard.mpr ⟨subset_univ _, ht⟩)
      have he : risk n w T = risk n (simple n) T := hh.trans
        (by simpa only [ht] using (balanced h2 hn hs hb T).2.symm)
      simp only [risk, quadratic, first h, first hs, h.2.1, hs.2.1, second] at he
      simp only [add_left_inj, sub_left_inj, div_left_inj₀ (by positivity : (n : ℝ) ^ 2 ≠ 0)] at he
      simp only [d, sum_sub_distrib, he, sub_self]
    intro i j hij; have hh := descend d sym diag hz hN HD hq {i, j} (card_pair hij)
    simp [hij, diag, sym j i] at hh
    change inc n w {i, j} = _; rw [← hb i j hij, ← sub_eq_zero]; change d i j = 0; linarith
  · intro hb T ht; have he := (balanced h2 hn h hb T).2
    simpa only [(mem_powersetCard.mp ht).2] using he.le

end MathlibExt.Probability.BalancedDesignVariance
