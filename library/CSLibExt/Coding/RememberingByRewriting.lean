/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.RepetitionMajority
public import CSLibExt.Crypto.SymmetricKey.PilingUp
public import MathlibExt.Probability.HoeffdingBounded
public import Mathlib.Probability.Independence.Integration

/-!
# Remembering a bit by writing it down again

A reader sees only the last tokens of a text. A bit is written at the beginning, and much later the
reader is asked for it. Must the bit be lost? Not if the text writes it down again before it leaves
the window; but copies with errors fade, and copies kept in blocks fade much more slowly.

* `bitAfterCopies`, `copyMajority`, `bitAfterBlocks`: the bit after $n$ single copies, each the
  previous bit changed by a flip; the majority of $k$ copies of a bit; and the bit after $n$ blocks
  of $k$ copies, each block copying the majority of the previous block.
* `measureReal_guess_eq_half`: if a fair bit is independent of everything an answer can use, the
  answer is right with probability exactly $1/2$.
* `bitAfterCopies_eq_self`: copies without errors keep the bit for ever.
* `measureReal_bitAfterCopies_eq`: with independent flips of probability $e$, the bit after $n$
  copies is right with probability $(1 + (1 - 2e)^n)/2$, which tends to $1/2$ for $0 < e < 1$.
* `measureReal_bitAfterBlocks_eq`: for $k$ odd and independent flips of probability $\varepsilon$,
  the bit after $n$ blocks of $k$ copies is right with probability
  $(1 + (1 - 2e_k)^n)/2 \ge 1 - n e_k$, where $e_k$ is the probability that a majority of $k$ copies
  is wrong.
* `binomTail_le_exp`: $e_k \le \exp(-2k(1/2 - \varepsilon)^2)$ for $k$ odd and
  $0 \le \varepsilon \le 1/2$.
* `measureReal_bitAfterBlocks_ge`: for $k$ odd, independent flips of probability
  $\varepsilon < 1/2$, $\delta > 0$, $n \ge 1$ blocks and
  $k \ge \log(n/\delta)/(2(1/2 - \varepsilon)^2)$ copies per block, the bit is right with
  probability at least $1 - \delta$.

**Windows (not formalized).** If the reader sees only the last $W$ tokens and is asked for the bit
after $L \ge W$ further tokens which, together with the reader's own randomness, are independent of
the bit, then everything the answer can use is independent of the bit, so the first theorem applies:
an answer that uses randomness is a function of the visible tokens and that randomness. While a
block of $k$ copies is written, the text must still show the whole block before it: a window of
$2k - 1$ tokens is enough.

**Reading.** What is no longer in the window is not lost if the text writes it down again before it
leaves the window. Errors of copying add up: with single copies and flips of probability $0 < e < 1$
the memory fades at an exponential rate. With blocks of $k$ copies and flips of probability
$\varepsilon < 1/2$, the last theorem allows a number $n$ of blocks as large as
$\delta \exp(2k(1/2 - \varepsilon)^2)$ for an error at most $\delta$: the guaranteed memory time
grows exponentially with the number $k$ of copies kept in the window. Not claimed: that the errors
of a real model are independent, what is worth writing down, the cost of the tokens, codes better
than repetition.

## References

* D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University
  Press (2003) (not read; unverified). Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to
  Learning*, author edition of August 16, 2024, §17.2, p. 345, uses majority voting for binary
  repetition and expresses its bit error as a binomial upper tail in the worked channel with
  crossover 0.11 (not read; unverified).
  <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> The odd-length formula at every
  crossover is not stated there.
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August
  16, 2024, §14.2, pp. 280–282, describes likelihood-ratio decisions (not read; unverified).
  <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
* Matsui's piling-up lemma (EUROCRYPT 1993 / CRYPTO 1994) (not read; unverified), for the exclusive
  or of independent bits.
* Valiant and Wootters, *CS265/CME309: Randomized Algorithms and Probabilistic Analysis*, Lecture 1,
  §2, Lemma 2.2 (not read; unverified), for a failed majority of independent trials.
* F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1, Proposition 1.2
  (stated for $Z_i \in [0, 1]$) and the first bullet after Corollary 1.1 (the range $[a, b]$) (not
  read; unverified); W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963), Theorem 2 (not read;
  unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open Cslib.CodingTheory.BoundedDistanceBSC Cslib.Complexity.BPPAmplification
open Cslib.Crypto.SymmetricKey.PilingUp (bitSign bitSign_xor)

namespace Cslib.CodingTheory.RememberingByRewriting

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Bit after copies.** For a bit $X$ and bits $G_0, G_1, \dots$ (the flips), the bit after $0$
copies is $X$, and the bit after $n + 1$ copies is the bit after $n$ copies, changed when $G_n$ is
true. So the bit after $n$ copies is $X$ changed once for each true flip among
$G_0, \dots, G_{n-1}$.

Source: introduced here. -/
def bitAfterCopies (X : Ω → Bool) (G : ℕ → Ω → Bool) : ℕ → Ω → Bool
  | 0 => X
  | n + 1 => fun ω ↦ xor (bitAfterCopies X G n ω) (G n ω)

/-- **Majority of the copies of a bit.** For a bit $b$, a number $k$ and a word $e$ of $k$ elements
of the field with two elements (the flips), the majority of the $k$ copies of $b$, the $i$-th
changed when $e_i \ne 0$: it is true when more than $k/2$ of the copies are true.

Source: introduced here. -/
def copyMajority {k : ℕ} (b : Bool) (e : Fin k → ZMod 2) : Bool :=
  majority (fun i ↦ if e i = 0 then b else !b)

/-- **Bit after blocks of copies.** For a bit $X$, a number $k$ and words $F_0, F_1, \dots$ of $k$
flips, the bit after $0$ blocks is $X$, and the bit after $n + 1$ blocks is the majority of the $k$
copies of the bit after $n$ blocks, with the flips $F_n$.

Source: introduced here. -/
def bitAfterBlocks {k : ℕ} (X : Ω → Bool) (F : ℕ → Ω → (Fin k → ZMod 2)) : ℕ → Ω → Bool
  | 0 => X
  | n + 1 => fun ω ↦ copyMajority (bitAfterBlocks X F n ω) (F n ω)

/-! ### Signs -/

private theorem bitSign_injective : Function.Injective bitSign := by
  intro a b h
  cases a <;> cases b <;> simp [bitSign] at h ⊢ <;> linarith

private theorem measurable_sgn : Measurable bitSign := measurable_of_countable _

-- The indicator of equal bits in terms of signs.
private theorem ite_eq_sgn (a b : Bool) :
    (if a = b then (1 : ℝ) else 0) = (1 + bitSign a * bitSign b) / 2 := by
  cases a <;> cases b <;> simp [bitSign]

-- The mean of the sign of a bit.
private theorem integral_sgn [IsProbabilityMeasure μ] {B : Ω → Bool} (hB : Measurable B) :
    ∫ ω, bitSign (B ω) ∂μ = 1 - 2 * μ.real {ω | B ω = true} := by
  have hset : MeasurableSet {ω | B ω = true} := hB (measurableSet_singleton true)
  have h : (fun ω ↦ bitSign (B ω)) = fun ω ↦ 1 - 2 * {ω | B ω = true}.indicator 1 ω := by
    funext ω
    by_cases hb : B ω = true <;> simp [bitSign, hb]
    norm_num
  have hi : Integrable ({ω | B ω = true}.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hset
  rw [h, integral_sub (integrable_const 1) (hi.const_mul 2), integral_const, integral_const_mul,
    integral_indicator_one hset, probReal_univ, smul_eq_mul, mul_one]

-- The probability of two equal bits from the mean of the product of their signs.
private theorem measureReal_eq_of_sgn [IsProbabilityMeasure μ] {A B : Ω → Bool}
    (hA : Measurable A) (hB : Measurable B) :
    μ.real {ω | A ω = B ω} = (1 + ∫ ω, bitSign (A ω) * bitSign (B ω) ∂μ) / 2 := by
  have hset : MeasurableSet {ω | A ω = B ω} := measurableSet_eq_fun hA hB
  have hint : Integrable (fun ω ↦ bitSign (A ω) * bitSign (B ω)) μ :=
    Integrable.of_bound ((measurable_sgn.comp hA).mul (measurable_sgn.comp hB)).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by cases A ω <;> cases B ω <;> simp [bitSign])
  rw [← integral_indicator_one hset]
  have h : {ω | A ω = B ω}.indicator (1 : Ω → ℝ) =
      fun ω ↦ (1 + bitSign (A ω) * bitSign (B ω)) / 2 := by
    funext ω
    rw [← ite_eq_sgn]
    simp [Set.indicator_apply]
  rw [h, integral_div, integral_add (integrable_const 1) hint, integral_const, probReal_univ,
    smul_eq_mul, mul_one]

/-- **If a fair bit $X$ is independent of a random variable $Z$, every answer $g(Z)$ is right with
probability exactly $1/2$.** Let $(\Omega, P)$ be a probability space, $X$ a measurable bit with
$P(X = \mathrm{true}) = 1/2$, $Z$ a measurable random variable with values in a measurable space,
independent of $X$ (everything the answer can use), and $g$ a measurable function of $Z$ with values
in bits. Then $P(g(Z) = X) = 1/2$.

Source: derived here. -/
theorem measureReal_guess_eq_half [IsProbabilityMeasure μ] {β : Type*} [MeasurableSpace β]
    {X : Ω → Bool} {Z : Ω → β} (hX : Measurable X) (hZ : Measurable Z)
    (hfair : μ.real {ω | X ω = true} = 1 / 2) (hind : IndepFun X Z μ) {g : β → Bool}
    (hg : Measurable g) :
    μ.real {ω | g (Z ω) = X ω} = 1 / 2 := by
  have hgZ : Measurable (fun ω ↦ g (Z ω)) := hg.comp hZ
  have hind' : IndepFun (fun ω ↦ bitSign (g (Z ω))) (fun ω ↦ bitSign (X ω)) μ :=
    (hind.comp measurable_sgn (measurable_sgn.comp hg)).symm
  rw [measureReal_eq_of_sgn hgZ hX, hind'.integral_fun_mul_eq_mul_integral
    (measurable_sgn.comp hgZ).aestronglyMeasurable (measurable_sgn.comp hX).aestronglyMeasurable]
  change (1 + (∫ ω, bitSign (g (Z ω)) ∂μ) * ∫ ω, bitSign (X ω) ∂μ) / 2 = 1 / 2
  rw [integral_sgn hX, hfair]
  ring

omit [MeasurableSpace Ω] in
/-- **If no flip is true, the bit after $n$ copies is $X$, for every $n$.** For a bit $X$ on a set
$\Omega$ and flips $G_m$ that are false at every point, the bit after $n$ copies equals $X$ for
every $n$.

Source: derived here. -/
theorem bitAfterCopies_eq_self (X : Ω → Bool) {G : ℕ → Ω → Bool} (hG : ∀ n ω, G n ω = false)
    (n : ℕ) : bitAfterCopies X G n = X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext ω
    simp only [bitAfterCopies, ih, hG n ω, Bool.xor_false]

/-- **For independent flips that are true with probability $e$, the bit after $n$ copies equals $X$
with probability $(1 + (1 - 2e)^n)/2$, which tends to $1/2$ when $0 < e < 1$.** Let $(\Omega, P)$ be
a probability space, $X$ any bit on $\Omega$, and $G_0, G_1, \dots$ independent measurable bits with
$P(G_m = \mathrm{true}) = e$ for every $m$. Then:

1. for every $n$, the bit after $n$ copies equals $X$ with probability $(1 + (1 - 2e)^n)/2$;
2. if $0 < e < 1$, this probability tends to $1/2$ as $n \to \infty$.

Source: derived here, except that item 1 is the case of equal biases $1/2 - e$ of the piling-up
lemma, as stated in the library: for independent bits with
$P(\mathrm{false}) = 1/2 + \varepsilon_i$, the exclusive or of $n \ge 1$ of them is false with
probability $1/2 + 2^{n-1} \prod_i \varepsilon_i$, and with probability $1$ for $n = 0$; the library
cites Matsui's piling-up lemma (EUROCRYPT 1993 / CRYPTO 1994) (not read; unverified). -/
theorem measureReal_bitAfterCopies_eq [IsProbabilityMeasure μ] (X : Ω → Bool) {G : ℕ → Ω → Bool}
    (hGm : ∀ n, Measurable (G n)) (hind : iIndepFun G μ) {e : ℝ}
    (he : ∀ n, μ.real {ω | G n ω = true} = e) :
    (∀ n, μ.real {ω | bitAfterCopies X G n ω = X ω} = (1 + (1 - 2 * e) ^ n) / 2) ∧
      (0 < e → e < 1 →
        Tendsto (fun n ↦ μ.real {ω | bitAfterCopies X G n ω = X ω}) atTop (𝓝 (1 / 2))) := by
  -- The sign of the bit after `n` copies.
  have hsgn : ∀ n ω,
      bitSign (bitAfterCopies X G n ω) = bitSign (X ω) * ∏ i ∈ Finset.range n, bitSign (G i ω) := by
    intro n ω
    induction n with
    | zero => simp [bitAfterCopies]
    | succ n ih => rw [Finset.prod_range_succ, ← mul_assoc, ← ih, bitAfterCopies, bitSign_xor]
  have hsq : ∀ b, bitSign b * bitSign b = 1 := fun b ↦ by cases b <;> simp [bitSign]
  have hformula : ∀ n, μ.real {ω | bitAfterCopies X G n ω = X ω} = (1 + (1 - 2 * e) ^ n) / 2 := by
    intro n
    -- The event is that the product of the signs of the first `n` flips is `1`.
    let P : Ω → ℝ := fun ω ↦ ∏ i ∈ Finset.range n, bitSign (G i ω)
    have hPm : Measurable P := Finset.measurable_prod _ fun i _ ↦ measurable_sgn.comp (hGm i)
    have hPv : ∀ ω, P ω = 1 ∨ P ω = -1 := by
      intro ω
      change ∏ i ∈ Finset.range n, bitSign (G i ω) = 1 ∨ ∏ i ∈ Finset.range n, bitSign (G i ω) = -1
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ]
        rcases ih (Finset.measurable_prod _ fun i _ ↦ measurable_sgn.comp (hGm i)) with h | h <;>
          rw [h] <;> cases G m ω <;> simp [bitSign]
    have hset : {ω | bitAfterCopies X G n ω = X ω} = {ω | P ω = 1} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        have := hsgn n ω
        rw [h] at this
        have hx : bitSign (X ω) ≠ 0 := by cases X ω <;> simp [bitSign]
        exact (mul_eq_left₀ hx).1 this.symm
      · intro h
        apply bitSign_injective
        rw [hsgn n ω]
        change bitSign (X ω) * P ω = bitSign (X ω)
        rw [h, mul_one]
    have hPset : MeasurableSet {ω | P ω = 1} := hPm (measurableSet_singleton 1)
    have hint : Integrable P μ :=
      Integrable.of_bound hPm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rcases hPv ω with h | h <;> simp [h])
    have hind_n : ∫ ω, P ω ∂μ = (1 - 2 * e) ^ n := by
      have hfin : iIndepFun (fun i : Fin n ↦ G i) μ := hind.precomp Fin.val_injective
      have h := hfin.integral_fun_prod_comp (f := fun _ ↦ bitSign) (fun i ↦ (hGm i).aemeasurable)
        (fun _ ↦ measurable_sgn.aestronglyMeasurable)
      have hP : (fun ω ↦ P ω) = fun ω ↦ ∏ i : Fin n, bitSign (G i ω) := by
        funext ω
        exact (Fin.prod_univ_eq_prod_range (fun i ↦ bitSign (G i ω)) n).symm
      rw [hP, h]
      simp only [integral_sgn (hGm _), he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hset, ← integral_indicator_one hPset]
    have hind' : {ω | P ω = 1}.indicator (1 : Ω → ℝ) = fun ω ↦ (1 + P ω) / 2 := by
      funext ω
      rcases hPv ω with h | h <;> simp [Set.indicator_apply, h]; norm_num
    rw [hind', integral_div, integral_add (integrable_const 1) hint, integral_const,
      probReal_univ, smul_eq_mul, mul_one, hind_n]
  refine ⟨hformula, fun he0 he1 ↦ ?_⟩
  have habs : |1 - 2 * e| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).const_add 1 |>.div_const 2
  simp only [add_zero] at h
  exact h.congr fun n ↦ (hformula n).symm

/-! ### Blocks of copies -/

-- For an odd number of copies, the majority of the copies of `b` is `b` corrected by the
-- majority of the flips.
private theorem copyMajority_eq_xor {k : ℕ} (hk : Odd k) (b : Bool) (e : Fin k → ZMod 2) :
    copyMajority b e = xor b (copyMajority false e) := by
  cases b
  · simp
  · simp only [copyMajority, majority, Bool.true_xor]
    have h1 : (Finset.univ.filter fun i ↦ (if e i = 0 then true else !true) = true) =
        Finset.univ.filter fun i ↦ e i = 0 := by
      ext i
      by_cases h : e i = 0 <;> simp [h]
    have h2 : (Finset.univ.filter fun i ↦ (if e i = 0 then false else !false) = true) =
        Finset.univ.filter fun i ↦ ¬e i = 0 := by
      ext i
      by_cases h : e i = 0 <;> simp [h]
    rw [h1, h2]
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin k ↦ e i = 0)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    obtain ⟨m, rfl⟩ := hk
    have hm : (2 * m + 1) / 2 = m := by omega
    rw [hm]
    by_cases h : m < (Finset.univ.filter fun i ↦ e i = 0).card
    · have h' : ¬m < (Finset.univ.filter fun i ↦ ¬e i = 0).card := by omega
      simp [h, h']
    · have h' : m < (Finset.univ.filter fun i ↦ ¬e i = 0).card := by omega
      simp [h, h']

omit [MeasurableSpace Ω] in
-- The chain of block majorities is a chain of copies whose flips are the majorities of the
-- flips of the blocks.
private theorem bitAfterBlocks_eq {k : ℕ} (hk : Odd k) (X : Ω → Bool)
    (F : ℕ → Ω → (Fin k → ZMod 2)) (n : ℕ) :
    bitAfterBlocks X F n = bitAfterCopies X (fun n ω ↦ copyMajority false (F n ω)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext ω
    simp only [bitAfterBlocks, bitAfterCopies, ← ih]
    exact copyMajority_eq_xor hk _ _

-- The majority of a block of flips is wrong with the probability of the majority error.
private theorem measureReal_copyMajority {k : ℕ} (hk : Odd k) {F : Ω → (Fin k → ZMod 2)}
    (hF : Measurable F) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hlaw : μ.map F = bscMeasure k ε hε0 hε1) :
    μ.real {ω | copyMajority false (F ω) = true} = binomTail k ((k + 1) / 2) ε := by
  have hS : MeasurableSet
      {e : Fin k → ZMod 2 | majority (fun i ↦ if e i = 0 then false else !false) ≠ false} :=
    (Set.toFinite _).measurableSet
  have h := Cslib.CodingTheory.repetition_majority_error hk false ε hε0 hε1
  have hset : {ω | copyMajority false (F ω) = true} =
      F ⁻¹' {e | majority (fun i ↦ if e i = 0 then false else !false) ≠ false} := by
    ext ω
    simp [copyMajority]
  rw [hset, ← map_measureReal_apply hF hS, hlaw, h]

/-- **For $k$ odd and independent blocks of $k$ independent flips of probability
$\varepsilon \in [0, 1]$, the bit after $n$ blocks equals $X$ with probability
$(1 + (1 - 2e_k)^n)/2$, at least $1 - n e_k$, where
$e_k = \sum_{j=(k+1)/2}^{k} \binom{k}{j} \varepsilon^j (1 - \varepsilon)^{k-j}$ is the probability
that a majority of $k$ copies is wrong.** Let $(\Omega, P)$ be a probability space, $k$ an odd
number, $0 \le \varepsilon \le 1$, $X$ any bit on $\Omega$, and $F_0, F_1, \dots$ independent
measurable words of $k$ elements of the field with two elements, each made of $k$ independent flips
equal to $1$ with probability $\varepsilon$. Let
$e_k = \sum_{j=(k+1)/2}^{k} \binom{k}{j} \varepsilon^j (1 - \varepsilon)^{k-j}$. Then, for every
$n$:

1. the bit after $n$ blocks equals $X$ with probability $(1 + (1 - 2e_k)^n)/2$;
2. this probability is at least $1 - n e_k$.

Source: derived here, except that item 1 is, through the block majorities, which are independent and
equal to $1$ with probability $e_k$, the case of equal biases $1/2 - e_k$ of the piling-up lemma, as
stated in the library; the library cites Matsui's piling-up lemma (EUROCRYPT 1993 / CRYPTO 1994)
(not read; unverified); and that for $n = 1$ item 1 is the error of majority decoding: D. J. C.
MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University Press (2003)
(not read; unverified). Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024, §17.2, p. 345, uses majority voting for binary repetition and
expresses its bit error as a binomial upper tail in the worked channel with crossover 0.11 (not
read; unverified). <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> The odd-length
formula at every crossover is not stated there. For $n = 1$, $k = 3$ and $\varepsilon \le 1/2$ it is
also the case of three equal crossover probabilities of the error of taking a majority of three
copies: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024, §14.2, pp. 280–282, describes likelihood-ratio decisions (not read; unverified).
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem measureReal_bitAfterBlocks_eq [IsProbabilityMeasure μ] {k : ℕ} (hk : Odd k) (X : Ω → Bool)
    {F : ℕ → Ω → (Fin k → ZMod 2)} (hFm : ∀ n, Measurable (F n)) (hind : iIndepFun F μ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hlaw : ∀ n, μ.map (F n) = bscMeasure k ε hε0 hε1)
    (n : ℕ) :
    μ.real {ω | bitAfterBlocks X F n ω = X ω} =
        (1 + (1 - 2 * binomTail k ((k + 1) / 2) ε) ^ n) / 2 ∧
      1 - n * binomTail k ((k + 1) / 2) ε ≤ μ.real {ω | bitAfterBlocks X F n ω = X ω} := by
  set G : ℕ → Ω → Bool := fun n ω ↦ copyMajority false (F n ω) with hG
  have hcm : Measurable (copyMajority (k := k) false) := measurable_of_countable _
  have hGm : ∀ n, Measurable (G n) := fun n ↦ hcm.comp (hFm n)
  have hGind : iIndepFun G μ := hind.comp (fun _ ↦ copyMajority false) (fun _ ↦ hcm)
  have he : ∀ n, μ.real {ω | G n ω = true} = binomTail k ((k + 1) / 2) ε := fun n ↦
    measureReal_copyMajority hk (hFm n) hε0 hε1 (hlaw n)
  have hset : {ω | bitAfterBlocks X F n ω = X ω} = {ω | bitAfterCopies X G n ω = X ω} := by
    rw [bitAfterBlocks_eq hk X F n]
  have hP := (measureReal_bitAfterCopies_eq X hGm hGind he).1 n
  rw [hset, hP]
  refine ⟨rfl, ?_⟩
  -- Bernoulli's inequality.
  set e := binomTail k ((k + 1) / 2) ε
  have he0 : 0 ≤ e := (he 0) ▸ measureReal_nonneg
  have he1 : e ≤ 1 := (he 0) ▸ measureReal_le_one
  have hb := one_add_mul_le_pow (a := -2 * e) (by linarith) n
  have : (1 : ℝ) + -2 * e = 1 - 2 * e := by ring
  rw [this] at hb
  linarith

/-- **For $k$ odd and $0 \le \varepsilon \le 1/2$, the probability
$e_k = \sum_{j=(k+1)/2}^{k} \binom{k}{j} \varepsilon^j (1 - \varepsilon)^{k-j}$ that a majority of
$k$ copies is wrong is at most $\exp(-2k(1/2 - \varepsilon)^2)$.** Let $k$ be an odd number and
$0 \le \varepsilon \le 1/2$. Then $e_k \le \exp(-2k(1/2 - \varepsilon)^2)$.

Source: derived here, except that, for $\varepsilon < 1/2$, it is the case of $k$ independent
copies, each right with probability $1 - \varepsilon = 1/2 + (1/2 - \varepsilon)$, of the bound
$\exp(-2\gamma^2 k)$ on a failed majority of $k$ independent trials each right with probability at
least $1/2 + \gamma$, $\gamma > 0$: Valiant and Wootters, *CS265/CME309: Randomized Algorithms and
Probabilistic Analysis*, Lecture 1, §2, Lemma 2.2 (not read; unverified); and that it follows from
Hoeffding's inequality for averages with the $k$ flip indicators in $[0, 1]$ and
$t = 1/2 - \varepsilon$: F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section
1.2.1, Proposition 1.2 (stated for $Z_i \in [0, 1]$) and the first bullet after Corollary 1.1 (the
range $[a, b]$) (not read; unverified); W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963), Theorem 2
(not read; unverified). -/
theorem binomTail_le_exp {k : ℕ} (hk : Odd k) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    binomTail k ((k + 1) / 2) ε ≤ Real.exp (-2 * k * (1 / 2 - ε) ^ 2) := by
  have hε1 : ε ≤ 1 := by linarith
  obtain ⟨m, hm⟩ := hk
  set p : unitInterval := ⟨ε, Set.mem_Icc.mpr ⟨hε0, hε1⟩⟩
  set ν := bscMeasure k ε hε0 hε1 with hν
  have hνpi : ν = Measure.pi fun _ : Fin k ↦ bernoulliMeasure (1 : ZMod 2) 0 p := rfl
  have : IsProbabilityMeasure ν := by rw [hνpi]; infer_instance
  -- The flip indicators.
  let f : ZMod 2 → ℝ := fun z ↦ if z = 0 then 0 else 1
  let Z : Fin k → (Fin k → ZMod 2) → ℝ := fun i e ↦ f (e i)
  have hfm : Measurable f := measurable_of_countable _
  have hZind : iIndepFun Z ν := by
    rw [hνpi]
    exact iIndepFun_pi (X := fun _ ↦ f) fun _ ↦ hfm.aemeasurable
  have hZm : ∀ i, AEMeasurable (Z i) ν := fun i ↦ (hfm.comp (measurable_pi_apply i)).aemeasurable
  have hZ01 : ∀ i, ∀ᵐ e ∂ν, Z i e ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ ae_of_all _ fun e ↦ by
    simp only [Z, f]
    split_ifs <;> norm_num
  -- Each flip indicator has mean `ε`.
  have hmean : ∀ i, ν[Z i] = ε := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin k ↦ bernoulliMeasure (1 : ZMod 2) 0 p) i
    have hf : f = {z : ZMod 2 | z ≠ 0}.indicator 1 := by
      funext z
      by_cases h : z = 0 <;> simp [f, h]
    have hmeas : MeasurableSet {z : ZMod 2 | z ≠ 0} := (Set.toFinite _).measurableSet
    change ∫ e, f (e i) ∂ν = ε
    rw [hνpi, ← integral_map (measurable_pi_apply i).aemeasurable hfm.aestronglyMeasurable,
      hmp.map_eq, hf, integral_indicator_one hmeas,
      bernoulliMeasure_real_apply_of_mem_of_notMem p hmeas (by decide) (by simp)]
  have hk0 : (0 : ℝ) < k := by rw [hm]; positivity
  have hH := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le hZind hZm hZ01
    (t := 1 / 2 - ε) (by linarith)
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sub_zero, one_pow, div_one] at hH
  rw [← Cslib.CodingTheory.repetition_majority_error ⟨m, hm⟩ false ε hε0 hε1]
  refine le_trans (measureReal_mono ?_ (measure_ne_top ν _)) (le_of_le_of_eq hH (by ring_nf))
  -- A wrong majority means that more than half of the flips are `1`.
  intro e he
  simp only [Set.mem_ofPred_eq, ne_eq, Bool.not_eq_false, majority, decide_eq_true_eq] at he ⊢
  set c := (Finset.univ.filter fun i ↦ (if e i = 0 then false else !false) = true).card with hcd
  have hcount : ∑ i, Z i e = (c : ℝ) := by
    rw [hcd, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : e i = 0 <;> simp [Z, f, h]
  rw [hcount]
  have hm2 : k / 2 = m := by omega
  rw [hm2] at he
  have hc : (k : ℝ) + 1 ≤ 2 * c := by
    have : k + 1 ≤ 2 * c := by omega
    exact_mod_cast this
  rw [show 1 / (k : ℝ) * (k * ε) = ε by field_simp]
  have : (1 : ℝ) / 2 ≤ 1 / k * c := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hk0]
    linarith
  linarith

/-- **For $k$ odd, independent blocks of $k$ independent flips of probability
$0 \le \varepsilon < 1/2$, $\delta > 0$, $n \ge 1$ and
$k \ge \log(n/\delta)/(2(1/2 - \varepsilon)^2)$, the bit after $n$ blocks equals $X$ with
probability at least $1 - \delta$.** Let $(\Omega, P)$ be a probability space, $k$ an odd number,
$0 \le \varepsilon < 1/2$, $X$ any bit on $\Omega$, and $F_0, F_1, \dots$ independent measurable
words of $k$ elements of the field with two elements, each made of $k$ independent flips equal to
$1$ with probability $\varepsilon$. The bit after $0$ blocks is $X$, and the bit after $m + 1$
blocks is the majority of the $k$ copies of the bit after $m$ blocks, the $i$-th changed when the
$i$-th element of $F_m$ is $1$. Let $\delta > 0$ and $n \ge 1$ with
$\log(n/\delta)/(2(1/2 - \varepsilon)^2) \le k$. Then the bit after $n$ blocks equals $X$ with
probability at least $1 - \delta$.

Source: derived here. -/
theorem measureReal_bitAfterBlocks_ge [IsProbabilityMeasure μ] {k n : ℕ} (hk : Odd k) (X : Ω → Bool)
    {F : ℕ → Ω → (Fin k → ZMod 2)} (hFm : ∀ n, Measurable (F n)) (hind : iIndepFun F μ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hlaw : ∀ n, μ.map (F n) = bscMeasure k ε hε0 hε1)
    (hε : ε < 1 / 2) {δ : ℝ} (hδ : 0 < δ) (hn : 0 < n)
    (hkn : Real.log (n / δ) / (2 * (1 / 2 - ε) ^ 2) ≤ k) :
    1 - δ ≤ μ.real {ω | bitAfterBlocks X F n ω = X ω} := by
  have h1 := (measureReal_bitAfterBlocks_eq hk X hFm hind hε0 hε1 hlaw n).2
  have h2 := binomTail_le_exp hk hε0 hε.le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 < 2 * (1 / 2 - ε) ^ 2 := by nlinarith
  have hlog : Real.log (n / δ) ≤ 2 * k * (1 / 2 - ε) ^ 2 := by
    rw [div_le_iff₀ ht] at hkn
    linarith
  have hexp : Real.exp (-2 * k * (1 / 2 - ε) ^ 2) ≤ δ / n := by
    calc Real.exp (-2 * k * (1 / 2 - ε) ^ 2) ≤ Real.exp (-Real.log (n / δ)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = δ / n := by
          rw [Real.exp_neg, Real.exp_log (div_pos hn' hδ), inv_div]
  have : n * binomTail k ((k + 1) / 2) ε ≤ δ := by
    calc n * binomTail k ((k + 1) / 2) ε ≤ n * (δ / n) :=
          mul_le_mul_of_nonneg_left (h2.trans hexp) hn'.le
      _ = δ := by field_simp
  linarith

end Cslib.CodingTheory.RememberingByRewriting
