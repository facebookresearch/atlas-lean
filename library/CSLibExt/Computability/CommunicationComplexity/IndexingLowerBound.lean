/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CommunicationComplexity.OneWay
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.InformationTheory.Hamming

/-!
# One-way lower bound for Indexing

In the Indexing problem Alice holds `x : Fin n → Bool`, Bob holds an index `i : Fin n`, and the
answer is `x i`. Alice sends Bob a single message, after which Bob answers.

## Main results

* `oneWayDepth_indexing_lower_bound`: for `0 ≤ ε ≤ 1/2`, a one-way deterministic protocol that
  errs on at most `ε n 2 ^ n` of the `n 2 ^ n` input pairs has a root-to-leaf path with at least
  `(1 - H₂(ε)) n` nodes where Alice speaks, where `H₂` is the binary entropy in bits.
* `le_oneWayRandComplexity_indexing`: for every `n` and `0 ≤ ε ≤ 1/2`, the worst-case public-coin
  one-way randomized communication complexity of Indexing is at least `(1 - H₂(ε)) n`.
* `oneWayRandComplexity_indexing_lower_bound`: the same bound for `n ≥ 1` and `0 ≤ ε < 1/2`,
  stated with a hypothesis `1 ≤ n` that the proof does not use.

## Implementation notes

The proof is derived here and uses no entropy of random variables. A one-way protocol whose
Alice phase has depth `c` lets Bob's answers depend on Alice's input only through one of at most
`2 ^ c` words `z : Fin n → Bool`. Writing `d(x)` for the number of indices on which the protocol
errs at `x`, this gives `∑ x, r ^ d(x) ≤ 2 ^ c (1 + r) ^ n` for every `r ≥ 0`, since
`∑ x, r ^ hammingDist z x = (1 + r) ^ n` for each word `z`. For `ε > 0`, Jensen's inequality for
the exponential bounds the left side below by `2 ^ n r ^ (ε n)` when `0 < r ≤ 1`, and taking
`r = ε / (1 - ε)` gives `c ≥ (1 - H₂(ε)) n`; for `ε = 0`, taking `r = 0` gives `2 ^ n ≤ 2 ^ c`.
For a randomized protocol, averaging its error over the uniform input pair yields a protocol of
its support with at most `ε n 2 ^ n` errors. The infimum defining the randomized complexity is
attained because the protocol in which Alice sends all of `x` is feasible.
-/

public section

namespace Cslib.IndexingRandomizedLowerBoundWanted

open Cslib.OneWayCommunicationComplexityWanted MathlibExt.Computability.CommunicationComplexity
open Convexity Finset

/-- A Bob-only protocol answers the same for every input of Alice. -/
private theorem eval_eq_of_isBobOnly {X Y : Type*} {p : Protocol X Y} (hp : IsBobOnly p)
    (x x' : X) (y : Y) : p.eval x y = p.eval x' y := by
  induction p with
  | output b => rfl
  | alice f p₀ p₁ _ _ => exact absurd hp (by simp [IsBobOnly])
  | bob g p₀ p₁ ih₀ ih₁ =>
    obtain ⟨h₀, h₁⟩ := hp
    simp only [Protocol.eval, ih₀ h₀, ih₁ h₁]

/-- A one-way protocol whose Alice phase has depth `c` gives Bob at most `2 ^ c` behaviours. -/
private theorem exists_finset_eval_mem {X Y : Type*} {p : Protocol X Y} (hp : IsOneWay p) :
    ∃ s : Finset (Y → Bool), s.card ≤ 2 ^ oneWayDepth p ∧ ∀ x, p.eval x ∈ s := by
  classical
  induction p with
  | output b =>
    exact ⟨{fun _ => b}, by simp [oneWayDepth], fun x => mem_singleton.2 rfl⟩
  | alice f p₀ p₁ ih₀ ih₁ =>
    obtain ⟨h₀, h₁⟩ := hp
    obtain ⟨s₀, hs₀, hm₀⟩ := ih₀ h₀
    obtain ⟨s₁, hs₁, hm₁⟩ := ih₁ h₁
    refine ⟨s₀ ∪ s₁, ?_, fun x => ?_⟩
    · have ha := Nat.pow_le_pow_right two_pos (le_max_left (oneWayDepth p₀) (oneWayDepth p₁))
      have hb := Nat.pow_le_pow_right two_pos (le_max_right (oneWayDepth p₀) (oneWayDepth p₁))
      have hc := card_union_le s₀ s₁
      simp only [oneWayDepth, pow_succ]
      omega
    · by_cases hf : f x
      · have he : (Protocol.alice f p₀ p₁).eval x = p₁.eval x := by
          funext y
          simp [Protocol.eval, hf]
        rw [he]
        exact mem_union_right _ (hm₁ x)
      · have he : (Protocol.alice f p₀ p₁).eval x = p₀.eval x := by
          funext y
          simp [Protocol.eval, hf]
        rw [he]
        exact mem_union_left _ (hm₀ x)
  | bob g p₀ p₁ _ _ =>
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
    · exact ⟨∅, by simp, fun x => (IsEmpty.false x).elim⟩
    · refine ⟨{(Protocol.bob g p₀ p₁).eval x₀}, by simpa using Nat.one_le_two_pow,
        fun x => mem_singleton.2 ?_⟩
      funext y
      exact eval_eq_of_isBobOnly (p := Protocol.bob g p₀ p₁) hp x x₀ y

/-- Summing `r ^ hammingDist z x` over all words `x` gives `(1 + r) ^ n`. -/
private theorem sum_pow_hammingDist {n : ℕ} (z : Fin n → Bool) (r : ℝ) :
    ∑ x : Fin n → Bool, r ^ hammingDist z x = (1 + r) ^ n := by
  set F : Fin n → Bool → ℝ := fun i b => if z i = b then 1 else r with hF
  have hx (x : Fin n → Bool) : r ^ hammingDist z x = ∏ i, F i (x i) := by
    rw [hammingDist, ← prod_const, prod_filter]
    exact prod_congr rfl fun i _ => by by_cases h : z i = x i <;> simp [hF, h]
  have hi (i : Fin n) : ∑ b, F i b = 1 + r := by
    rw [Fintype.sum_bool]
    cases h : z i <;> simp [hF, h, add_comm]
  rw [sum_congr rfl fun x _ => hx x, ← Fintype.prod_sum, prod_congr rfl fun i _ => hi i]
  simp

/-- The errors of a protocol for Indexing, counted over all input pairs, are the Hamming
distances between Alice's word and Bob's answers. -/
private theorem card_filter_eval_ne {n : ℕ} (p : Protocol (Fin n → Bool) (Fin n)) :
    (univ.filter fun xi : (Fin n → Bool) × Fin n => p.eval xi.1 xi.2 ≠ xi.1 xi.2).card =
      ∑ x, hammingDist (p.eval x) x := by
  rw [card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => by rw [hammingDist, card_filter]

/-- Weighted count of the words `x` by `r` to the number of errors at `x`. -/
private theorem sum_pow_hammingDist_eval_le {n : ℕ} {p : Protocol (Fin n → Bool) (Fin n)}
    {s : Finset (Fin n → Bool)} (hmem : ∀ x, p.eval x ∈ s) {r : ℝ} (hr : 0 ≤ r) :
    ∑ x : Fin n → Bool, r ^ hammingDist (p.eval x) x ≤ s.card * (1 + r) ^ n := by
  calc ∑ x : Fin n → Bool, r ^ hammingDist (p.eval x) x
      ≤ ∑ x : Fin n → Bool, ∑ z ∈ s, r ^ hammingDist z x :=
        sum_le_sum fun x _ =>
          single_le_sum (f := fun z => r ^ hammingDist z x) (fun z _ => pow_nonneg hr _) (hmem x)
    _ = ∑ z ∈ s, (1 + r) ^ n := by
        rw [sum_comm]
        exact sum_congr rfl fun z _ => sum_pow_hammingDist z r
    _ = s.card * (1 + r) ^ n := by rw [sum_const, nsmul_eq_mul]

/-- **Distributional one-way lower bound for Indexing.** Let $n$ be a natural number and let
$0 \le \varepsilon \le 1/2$. Let $p$ be a one-way deterministic protocol in which Alice holds
$x \in \{0,1\}^n$ and Bob holds an index $i \in \{0, \dots, n-1\}$: a protocol tree in which no
node where Alice announces a bit lies below a node where Bob announces one. If the output of $p$
differs from $x_i$ on at most $\varepsilon n 2^n$ of the $n 2^n$ input pairs $(x, i)$, then some
path from the root of $p$ to a leaf passes through at least $(1 - H_2(\varepsilon)) n$ nodes
where Alice announces a bit. Here
$H_2(\varepsilon) = -\varepsilon \log_2 \varepsilon - (1 - \varepsilon) \log_2 (1 - \varepsilon)$
is the binary entropy in bits, with $0 \log_2 0 = 0$.

Source: derived here. -/
theorem oneWayDepth_indexing_lower_bound (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    {p : Protocol (Fin n → Bool) (Fin n)} (hp : IsOneWay p)
    (herr : ((univ.filter fun xi : (Fin n → Bool) × Fin n =>
      p.eval xi.1 xi.2 ≠ xi.1 xi.2).card : ℝ) ≤ ε * n * 2 ^ n) :
    (1 - Real.binEntropy ε / Real.log 2) * n ≤ oneWayDepth p := by
  obtain ⟨s, hs, hmem⟩ := exists_finset_eval_mem hp
  set c := oneWayDepth p
  have hs' : (s.card : ℝ) ≤ 2 ^ c := by exact_mod_cast hs
  have hsoft (r : ℝ) (hr : 0 ≤ r) :
      ∑ x : Fin n → Bool, r ^ hammingDist (p.eval x) x ≤ 2 ^ c * (1 + r) ^ n :=
    (sum_pow_hammingDist_eval_le hmem hr).trans
      (mul_le_mul_of_nonneg_right hs' (pow_nonneg (by linarith) _))
  have hsum : ∑ x : Fin n → Bool, (hammingDist (p.eval x) x : ℝ) ≤ ε * n * 2 ^ n := by
    rw [card_filter_eval_ne, Nat.cast_sum] at herr
    exact herr
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcardX : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
  suffices key : (n : ℝ) * (Real.log 2 - Real.binEntropy ε) ≤ c * Real.log 2 by
    have heq : (1 - Real.binEntropy ε / Real.log 2) * n =
        n * (Real.log 2 - Real.binEntropy ε) / Real.log 2 := by
      field_simp
    rw [heq, div_le_iff₀ hlog2]
    exact key
  rcases hε0.eq_or_lt with rfl | hε
  · -- Without errors, Bob's behaviour determines Alice's word.
    have hd (x : Fin n → Bool) : hammingDist (p.eval x) x = 0 := by
      have h0 : ∑ x : Fin n → Bool, (hammingDist (p.eval x) x : ℝ) = 0 :=
        le_antisymm (by simpa using hsum) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      exact_mod_cast (sum_eq_zero_iff_of_nonneg fun _ _ => Nat.cast_nonneg _).1 h0 x
        (mem_univ x)
    have h0 := hsoft 0 le_rfl
    simp only [hd, pow_zero, sum_const, card_univ, nsmul_eq_mul, mul_one, add_zero, one_pow,
      hcardX] at h0
    have hnc : n ≤ c := (pow_le_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 h0
    have hnc' : (n : ℝ) ≤ c := by exact_mod_cast hnc
    simp only [Real.binEntropy_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right hnc' hlog2.le
  · -- With errors, weight the words by `r ^ d(x)` for `r = ε / (1 - ε)`.
    have h1ε : 0 < 1 - ε := by linarith
    set r := ε / (1 - ε) with hr_def
    have hr0 : 0 < r := div_pos hε h1ε
    have hr1 : r ≤ 1 := (div_le_one h1ε).2 (by linarith)
    have hlogr : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
    have hN : (0 : ℝ) < 2 ^ n := by positivity
    -- Jensen's inequality for the exponential.
    have hjensen : Real.exp (ε * n * Real.log r) * 2 ^ n ≤ 2 ^ c * (1 + r) ^ n := by
      have hJ := convexOn_exp.map_sum_le (t := (univ : Finset (Fin n → Bool)))
        (w := fun _ => (1 : ℝ) / 2 ^ n) (p := fun x => (hammingDist (p.eval x) x : ℝ) * Real.log r)
        (fun _ _ => by positivity) (by simp [hN.ne']) (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul] at hJ
      have hexp (x : Fin n → Bool) : Real.exp ((hammingDist (p.eval x) x : ℝ) * Real.log r) =
          r ^ hammingDist (p.eval x) x := by
        rw [Real.exp_nat_mul, Real.exp_log hr0]
      have hlower : ε * n * Real.log r ≤
          ∑ x : Fin n → Bool, 1 / 2 ^ n * ((hammingDist (p.eval x) x : ℝ) * Real.log r) := by
        rw [← mul_sum, ← sum_mul]
        have : (1 : ℝ) / 2 ^ n * ∑ x : Fin n → Bool, (hammingDist (p.eval x) x : ℝ) ≤ ε * n := by
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hN]
          exact hsum
        linarith [mul_le_mul_of_nonpos_right this hlogr]
      have hupper : ∑ x : Fin n → Bool, 1 / 2 ^ n * Real.exp ((hammingDist (p.eval x) x : ℝ) *
          Real.log r) ≤ 1 / 2 ^ n * (2 ^ c * (1 + r) ^ n) := by
        rw [← mul_sum]
        simp only [hexp]
        exact mul_le_mul_of_nonneg_left (hsoft r hr0.le) (by positivity)
      have h := (Real.exp_le_exp.2 hlower).trans (hJ.trans hupper)
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hN] at h
      exact h
    -- Take logarithms.
    have hlog := Real.log_le_log (by positivity) hjensen
    rw [Real.log_mul (Real.exp_pos _).ne' hN.ne', Real.log_exp, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    have hlogr' : Real.log r = Real.log ε - Real.log (1 - ε) := Real.log_div hε.ne' h1ε.ne'
    have h1r : 1 + r = (1 - ε)⁻¹ := by
      rw [hr_def]
      field_simp
      ring
    have hlog1r : Real.log (1 + r) = -Real.log (1 - ε) := by rw [h1r, Real.log_inv]
    have hH : Real.binEntropy ε = -(ε * Real.log ε) - (1 - ε) * Real.log (1 - ε) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
      ring
    rw [hlogr', hlog1r] at hlog
    rw [hH]
    linarith

/-- Bits announced one at a time keep a protocol one-way. -/
private theorem isOneWay_aliceSends {X Y : Type*} (b : ℕ) (v : X → Fin b → Bool)
    (k : (Fin b → Bool) → Protocol X Y) (hk : ∀ m, IsOneWay (k m)) :
    IsOneWay (Protocol.aliceSends b v k) := by
  induction b with
  | zero => exact hk _
  | succ b ih => exact ⟨ih _ _ fun _ => hk _, ih _ _ fun _ => hk _⟩

/-- Alice may send all of `x`, after which Bob reads the bit at his index: this one-way
protocol never errs. -/
private theorem exists_isOneWayRandomized_isAccurateOn_index (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ P : RandomizedProtocol (Fin n → Bool) (Fin n), IsOneWayRandomized P ∧
      IsAccurateOn P (fun (x : Fin n → Bool) (i : Fin n) => x i) Set.univ ε := by
  let p : Protocol (Fin n → Bool) (Fin n) := Protocol.aliceSends n (fun x => x) fun m =>
    Protocol.bob (fun i => m i) (.output false) (.output true)
  have hp : IsOneWay p := isOneWay_aliceSends n _ _ fun _ => ⟨trivial, trivial⟩
  have heval (x : Fin n → Bool) (i : Fin n) : p.eval x i = x i := by
    simp only [p, Protocol.eval_aliceSends]
    cases h : x i <;> simp [Protocol.eval, h]
  refine ⟨StdSimplex.single p, fun q hq => ?_, fun x i _ => ?_⟩
  · rw [StdSimplex.support_weights_eq_singleton.2 rfl, mem_singleton] at hq
    exact hq ▸ hp
  · simp [RandomizedProtocol.error, errorIndicator, heval, hε]

/-- Averaging over the uniform input pair: some protocol in the support of a randomized
protocol errs on at most an `ε` fraction of the input pairs. -/
private theorem exists_mem_support_sum_errorIndicator_le {X Y : Type*} [Fintype X] [Fintype Y]
    {P : RandomizedProtocol X Y} {f : X → Y → Bool} {ε : ℝ}
    (h : ∀ x y, P.error f x y ≤ ε) :
    ∃ p ∈ P.weights.support,
      ∑ x, ∑ y, errorIndicator p f x y ≤ ε * (Fintype.card X * Fintype.card Y) := by
  have hswap : ∑ p ∈ P.weights.support, P.weights p * ∑ x, ∑ y, errorIndicator p f x y =
      ∑ x, ∑ y, P.error f x y := by
    simp only [RandomizedProtocol.error, Finsupp.sum, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm
  have htot : ∑ p ∈ P.weights.support, P.weights p = 1 := P.total
  have hle : ∑ p ∈ P.weights.support, P.weights p * ∑ x, ∑ y, errorIndicator p f x y ≤
      ∑ p ∈ P.weights.support, P.weights p * (ε * (Fintype.card X * Fintype.card Y)) := by
    rw [hswap, ← sum_mul, htot, one_mul]
    calc ∑ x, ∑ y, P.error f x y ≤ ∑ _x : X, ∑ _y : Y, ε :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => h x y
      _ = ε * (Fintype.card X * Fintype.card Y) := by
          simp only [sum_const, card_univ, nsmul_eq_mul]
          ring
  obtain ⟨p, hp, hpE⟩ := exists_le_of_sum_le P.support_weights_nonempty hle
  exact ⟨p, hp, le_of_mul_le_mul_left hpE
    ((P.weights_nonneg p).lt_of_ne (Ne.symm (Finsupp.mem_support_iff.1 hp)))⟩

/-- The error indicators of a protocol for Indexing, summed over all input pairs, count the
pairs on which it errs. -/
private theorem sum_errorIndicator_index {n : ℕ} (p : Protocol (Fin n → Bool) (Fin n)) :
    ∑ x, ∑ i, errorIndicator p (fun (x : Fin n → Bool) (i : Fin n) => x i) x i =
      ((univ.filter fun xi : (Fin n → Bool) × Fin n => p.eval xi.1 xi.2 ≠ xi.1 xi.2).card : ℝ) := by
  rw [card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  by_cases h : p.eval x i = x i <;> simp [errorIndicator, h]

/-- **One-way randomized lower bound for Indexing at every length.** Let $n$ be a natural
number, zero included, and let $0 \le \varepsilon \le 1/2$. Alice holds $x \in \{0,1\}^n$ and Bob
holds an index $i \in \{0, \dots, n-1\}$. A public-coin one-way randomized protocol is a finitely
supported probability distribution over protocol trees in which no node where Alice announces a
bit lies below a node where Bob announces one. Its cost is the largest number of nodes where
Alice announces a bit on a path from the root to a leaf of a tree in its support. Let $R$ be the
least $c$ such that some such protocol of cost at most $c$ answers something other than $x_i$
with probability at most $\varepsilon$ on every input pair $(x, i)$, read as $0$ when no protocol
meets this error bound. Then $R \ge (1 - H_2(\varepsilon)) n$, where
$H_2(\varepsilon) = -\varepsilon \log_2 \varepsilon - (1 - \varepsilon) \log_2 (1 - \varepsilon)$
is the binary entropy in bits, with $0 \log_2 0 = 0$.

Source: derived here. -/
theorem le_oneWayRandComplexity_indexing (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    (1 - Real.binEntropy ε / Real.log 2) * (n : ℝ) ≤
      (oneWayRandComplexity (fun (x : Fin n → Bool) (i : Fin n) => x i) Set.univ ε : ℝ) := by
  obtain ⟨P₀, hP₀, hacc₀⟩ := exists_isOneWayRandomized_isAccurateOn_index n hε0
  obtain ⟨P, hP, hcost, hacc⟩ := Nat.sInf_mem (s := {c | ∃ P : RandomizedProtocol
      (Fin n → Bool) (Fin n), IsOneWayRandomized P ∧ randOneWayCost P ≤ c ∧
        IsAccurateOn P (fun (x : Fin n → Bool) (i : Fin n) => x i) Set.univ ε})
    ⟨_, P₀, hP₀, le_rfl, hacc₀⟩
  obtain ⟨p, hp, hperr⟩ := exists_mem_support_sum_errorIndicator_le fun x i => hacc x i trivial
  have hcount : ((univ.filter fun xi : (Fin n → Bool) × Fin n =>
      p.eval xi.1 xi.2 ≠ xi.1 xi.2).card : ℝ) ≤ ε * n * 2 ^ n := by
    rw [← sum_errorIndicator_index]
    refine hperr.trans (le_of_eq ?_)
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
    ring
  calc (1 - Real.binEntropy ε / Real.log 2) * (n : ℝ) ≤ oneWayDepth p :=
        oneWayDepth_indexing_lower_bound n hε0 hε1 (hP p hp) hcount
    _ ≤ randOneWayCost P := by exact_mod_cast le_sup (f := oneWayDepth) hp
    _ ≤ _ := by exact_mod_cast hcost

-- `hn` is kept from the wanted statement; `le_oneWayRandComplexity_indexing` needs no lower bound
-- on `n`.
set_option linter.unusedVariables false in
/-- **One-way randomized lower bound for Indexing.** For every `n ≥ 1` and
`0 ≤ ε < 1/2`, the total function `INDEXₙ(x, i) = x i`, with
`x : Fin n → Bool` and `i : Fin n`, has worst-case public-coin one-way
communication complexity at least `(1 - H₂(ε)) * n`, measured in Alice's bits.
Here `H₂(ε) = Real.binEntropy ε / Real.log 2` is binary entropy in bits,
with the convention `0 * log 0 = 0`.

Sources: F. Ablayev, "Lower bounds for one-way probabilistic communication complexity
and their application to space complexity", *Theoretical Computer Science*
157(2):139–159, 1996, https://doi.org/10.1016/0304-3975(95)00157-3.
I. Kremer, N. Nisan, and D. Ron, "On randomized one-round communication complexity",
*Computational Complexity* 8(1):21–49, 1999, Theorem 3.2,
https://doi.org/10.1007/s000370050018. -/
@[nolint unusedArguments]
theorem oneWayRandComplexity_indexing_lower_bound
    (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    (1 - Real.binEntropy ε / Real.log 2) * (n : ℝ) ≤
      (oneWayRandComplexity (fun (x : Fin n → Bool) (i : Fin n) => x i) Set.univ ε : ℝ) :=
  le_oneWayRandComplexity_indexing n hε0 hε1.le

end Cslib.IndexingRandomizedLowerBoundWanted
