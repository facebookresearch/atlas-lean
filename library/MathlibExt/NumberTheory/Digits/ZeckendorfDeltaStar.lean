/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.Digits.ZeckendorfReversal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionExistsPrefixEqOfLStarNear

/-!
# Fundamental increments for the Zeckendorf ratio

The weights are geometric. To compare their first terms and bound the numerator of the
ratio, we estimate finite reversed words before passing to infinite expansions.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Evaluation of a coefficient function at a real sequence.** For a real sequence $Q$ and a
coefficient function $\varepsilon \colon \mathbb{N} \to \mathbb{N}$, not necessarily finitely
supported, the evaluation $\sum \varepsilon Q$ is the sum of the series
$\sum_{k \ge 0} \varepsilon_k Q_k$, taken to be $0$ when the series is not absolutely summable.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Section 2.1. -/
public noncomputable def zeckendorfRealEval (Q : ℕ → ℝ) (ε : ℕ → ℕ) : ℝ :=
  ∑' k, (ε k : ℝ) * Q k

/-- **Evaluating the zero coefficient function.** For every real sequence $Q$, the evaluation of
the zero coefficient function at $Q$ is $0$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Section 2.1. -/
public theorem zeckendorfRealEval_zero (Q : ℕ → ℝ) : zeckendorfRealEval Q 0 = 0 := by
  simp [zeckendorfRealEval]

/-- **Fundamental sequence of an $L^\ast$-collection.** Let $L$ be a list of natural numbers with
$L^*$-collection $E^*$. A real sequence $(Q_n)_{n \ge 0}$ is a fundamental sequence of $E^*$ if
it is strictly decreasing, $0 < Q_n < 1$ for every $n$, and the map
$\varepsilon \mapsto \sum_k \varepsilon_k Q_k$ is a bijection from $E^*$ onto the open interval
$(0, 1)$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Theorem 6 and Definition 18. -/
public structure IsLStarFundamentalSequence (L : List ℕ) (Q : ℕ → ℝ) : Prop where
  strictAnti : StrictAnti Q
  mem_Ioo : ∀ n, Q n ∈ Set.Ioo (0 : ℝ) 1
  bijOn : Set.BijOn (zeckendorfRealEval Q) (lStarCollection L) (Set.Ioo 0 1)

/-- **Fundamental sequences of $E^*$ are positive.** Let $L$ be a list of natural numbers and let
$Q$ be a fundamental sequence of the collection $E^*$ determined by $L$. Then $Q_n > 0$ for every
$n$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Theorem 6. -/
public theorem IsLStarFundamentalSequence.pos {L : List ℕ} {Q : ℕ → ℝ}
    (h : IsLStarFundamentalSequence L Q) (n : ℕ) : 0 < Q n :=
  (h.mem_Ioo n).1

/-- **The function $\delta_1^\ast$.** Let $L$ and $\tilde L$ be lists of natural numbers and $Q$
and $\tilde Q$ real sequences with first terms $\omega = Q_0$ and $\tilde\omega = \tilde Q_0$
(indices start at $0$), and put $\gamma = \log_{\tilde\omega} \omega$. Let $\tilde E^*$ be the
collection $E^*$ determined by $\tilde L$, let $\overline{\mathrm{rev}}$ be the map determined by
$L$, and write $\sum \varepsilon R = \sum_k \varepsilon_k R_k$ for the evaluation of a coefficient
function $\varepsilon$ at a real sequence $R$. For real $y$: if some $\varepsilon \in \tilde E^*$
satisfies $\sum \varepsilon \tilde Q = y$, then
$\delta_1^*(y) = \sum \overline{\mathrm{rev}}(\varepsilon) Q / y^\gamma$ for a chosen such
$\varepsilon$; otherwise $\delta_1^*(y) = 0$.

In the paper $\delta_1^*$ is used on $[\tilde\omega, 1)$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Definition 23. -/
public noncomputable def zeckendorfDeltaStarOne (L L' : List ℕ) (Q Q' : ℕ → ℝ) (y : ℝ) : ℝ := by
  classical
  exact if h : ∃ ε ∈ lStarCollection L', zeckendorfRealEval Q' ε = y then
    zeckendorfRealEval Q (zeckendorfRevBar L h.choose) / y ^ Real.logb (Q' 0) (Q 0) else 0

/-- **The function $\delta^*$.** Let $L$ and $\tilde L$ be lists and $Q$ and $\tilde Q$ real
sequences, let $\tilde\omega$ be the first term of $\tilde Q$, and let $\delta_1^*$ be the function
$\delta_1^*$ of $L$, $\tilde L$, $Q$, $\tilde Q$. For real $y$: if some natural number $m$
satisfies $\tilde\omega^{m+1} \le y < \tilde\omega^m$, then
$\delta^*(y) = \delta_1^*(y / \tilde\omega^m)$ for a chosen such $m$; otherwise
$\delta^*(y) = 0$.

When $0 < \tilde\omega < 1$, the intervals $[\tilde\omega^{m+1}, \tilde\omega^m)$ partition
$(0, 1)$, so $m$ is unique and $\delta^*$ vanishes outside $(0, 1)$. The printed Definition 23
reduces $y$ by powers of the first term $\omega$ of $Q$; since $\delta_1^*$ lives on
$[\tilde\omega, 1)$, Proposition 2 and Equation (12) evaluate $\delta^*$ on $[\tilde\omega, 1)$ as
$\delta_1^*$, and the proof of Theorem 9 glues
$\delta_1^*(\tilde\omega) = \lim_{x \to 1^-} \delta_1^*(x)$, the reduction is by powers of
$\tilde\omega$ (Notation 1).

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Definition 23. -/
public noncomputable def zeckendorfDeltaStar (L L' : List ℕ) (Q Q' : ℕ → ℝ) (y : ℝ) : ℝ := by
  classical
  exact if h : ∃ m : ℕ, Q' 0 ^ (m + 1) ≤ y ∧ y < Q' 0 ^ m then
    zeckendorfDeltaStarOne L L' Q Q' (y / Q' 0 ^ h.choose) else 0

/-- **$\delta^*$ agrees with $\delta_1^*$ on $[\tilde\omega, 1)$.** Let $L$ and $\tilde L$ be lists
and $Q$ and $\tilde Q$ real sequences such that the first term $\tilde\omega$ of $\tilde Q$
satisfies $0 < \tilde\omega < 1$. Then for every real $y$ with $\tilde\omega \le y < 1$, the
functions $\delta^*$ and $\delta_1^*$ of $L$, $\tilde L$, $Q$, $\tilde Q$ agree at $y$:
$\delta^*(y) = \delta_1^*(y)$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Definition 23. -/
public theorem zeckendorfDeltaStar_of_mem_Ico {L L' : List ℕ} {Q Q' : ℕ → ℝ} (h0 : 0 < Q' 0)
    (h1 : Q' 0 < 1) {y : ℝ} (hy : Q' 0 ≤ y) (hy1 : y < 1) :
    zeckendorfDeltaStar L L' Q Q' y = zeckendorfDeltaStarOne L L' Q Q' y := by
  have h : ∃ m : ℕ, Q' 0 ^ (m + 1) ≤ y ∧ y < Q' 0 ^ m := ⟨0, by simpa using hy, by simpa using hy1⟩
  have hm : h.choose = 0 := by
    by_contra hne
    have h2 := h.choose_spec.2
    have h3 := pow_le_of_le_one h0.le h1.le hne
    linarith
  rw [zeckendorfDeltaStar, dite_eq_left h, hm, pow_zero, div_one]

/-- **The generic exponent.** Let $Q$ and $\tilde Q$ be real sequences with first terms $\omega$
and $\tilde\omega$, and put $\gamma = \log_{\tilde\omega} \omega$. The generic exponent $p$ of $Q$
and $\tilde Q$ is the smallest positive integer $p$ with $\gamma \tilde\omega^{p-1} < \omega^p$,
and $p = 0$ if no positive integer satisfies this inequality.

In the paper, $p$ is the exponent of the generic upper bound of the function $\delta^*$
(Definition 25).

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Definition 25. -/
public noncomputable def zeckendorfGenericExponent (Q Q' : ℕ → ℝ) : ℕ :=
  sInf {p : ℕ | 0 < p ∧ Real.logb (Q' 0) (Q 0) * Q' 0 ^ (p - 1) < Q 0 ^ p}

/-- **The generic exponent satisfies its defining inequality.** Let $Q$ and $\tilde Q$ be real
sequences with first terms $\omega$ and $\tilde\omega$, put $\gamma = \log_{\tilde\omega} \omega$,
and let $p$ be the generic exponent of $Q$ and $\tilde Q$. If some positive integer $q$ satisfies
$\gamma \tilde\omega^{q-1} < \omega^q$, then $p$ is positive and
$\gamma \tilde\omega^{p-1} < \omega^p$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Definition 25. -/
public theorem zeckendorfGenericExponent_spec {Q Q' : ℕ → ℝ}
    (h : ∃ p : ℕ, 0 < p ∧ Real.logb (Q' 0) (Q 0) * Q' 0 ^ (p - 1) < Q 0 ^ p) :
    0 < zeckendorfGenericExponent Q Q' ∧
      Real.logb (Q' 0) (Q 0) * Q' 0 ^ (zeckendorfGenericExponent Q Q' - 1) <
        Q 0 ^ zeckendorfGenericExponent Q Q' :=
  Nat.sInf_mem (s := .ofPred _) h

end

open Finset Filter

variable {L L' : List ℕ} {Q Q' : ℕ → ℝ}

/-- **Geometric form of a fundamental sequence.** If $L$ has length at least two and nonzero
first entry and $Q$ is fundamental for its $L^*$-collection, then $Q_n = Q_0^{n+1}$ for all
zero-based indices $n$. This is the first conclusion of `geometric_of_bijOn_lStarCollection`. -/
public theorem IsLStarFundamentalSequence.eq_pow (h : IsLStarFundamentalSequence L Q)
    (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) (n : ℕ) : Q n = Q 0 ^ (n + 1) :=
  (geometric_of_bijOn_lStarCollection hL he h.strictAnti h.mem_Ioo h.bijOn).1 n

/-- **Series of a maximal block.** For $L$ of length at least two with nonzero first entry and
$Q$ fundamental for its $L^*$-collection, the maximal block starting at $b$ has weighted sum
$Q_0^b$, and every finite prefix has strictly smaller weighted sum. -/
public theorem IsLStarFundamentalSequence.maxBlock (h : IsLStarFundamentalSequence L Q)
    (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) (b : ℕ) :
    HasSum (fun i => (maxLStarBlock L b i : ℝ) * Q i) (Q 0 ^ b) ∧
      ∀ n, ∑ i ∈ range n, (maxLStarBlock L b i : ℝ) * Q i < Q 0 ^ b := by
  have ht := (geometric_of_bijOn_lStarCollection hL he h.strictAnti h.mem_Ioo h.bijOn).2 b
  have hnn (i : ℕ) : 0 ≤ (maxLStarBlock L b i : ℝ) * Q i :=
    mul_nonneg (Nat.cast_nonneg _) (h.pos i).le
  have hs : Summable fun i => (maxLStarBlock L b i : ℝ) * Q i := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at ht
    exact (pow_pos (h.pos 0) b).ne ht
  refine ⟨ht ▸ hs.hasSum, fun n => ?_⟩
  -- The block repeats its nonzero first digit, so it has a positive digit at an index `≥ n`.
  have hn : n ≤ L.length * n := Nat.le_mul_of_pos_left n (by omega)
  have hpos : 0 < (maxLStarBlock L b (b + L.length * n) : ℝ) * Q (b + L.length * n) := by
    refine mul_pos ?_ (h.pos _)
    rw [maxLStarBlock_of_le (Nat.le_add_right b _), Nat.add_sub_cancel_left, Nat.mul_mod_right]
    exact_mod_cast Nat.pos_of_ne_zero he
  rw [← ht]
  refine lt_of_lt_of_le ?_ (hs.sum_le_tsum (range (b + L.length * n + 1)) fun i _ => hnn i)
  exact sum_lt_sum_of_subset (range_mono (by omega)) (mem_range.mpr (Nat.lt_succ_self _))
    (fun hi => by rw [mem_range] at hi; omega) hpos fun i _ _ => hnn i

-- Read a disjoint family from the top down. A gap acts as a one-digit zero block.
private theorem next_reversed_block {ι : Type*} (he : L.getD 0 0 ≠ 0) {S : Finset ι}
    {t : ι → (ℕ →₀ ℕ) × ℕ × ℕ} (hS : ∀ a ∈ S, IsLBlock L (t a).1 (t a).2.1 (t a).2.2)
    (hd : (S : Set ι).PairwiseDisjoint fun a => Set.Ico (t a).2.1 (t a).2.2)
    {x : ℕ → ℕ} {n : ℕ} (hx : ∀ i < n, x i = ∑ a ∈ S, (t a).1 (n - 1 - i))
    {b : ℕ} (hb : b < n) (hf : ∀ a ∈ S, (t a).2.1 < n - b → (t a).2.2 ≤ n - b) :
    ∃ k, b ≤ k ∧ k < n ∧ Set.EqOn x (maxLStarBlock L b) (Set.Ico b k) ∧
      x k ≤ maxLStarBlock L b k ∧ (k + 1 < n → x k < maxLStarBlock L b k) ∧
      ∀ a ∈ S, (t a).2.1 < n - (k + 1) → (t a).2.2 ≤ n - (k + 1) := by
  classical
  by_cases hc : ∃ a ∈ S, n - 1 - b ∈ Set.Ico (t a).2.1 (t a).2.2
  · obtain ⟨a, ha, hlo, hu⟩ := hc
    have hu' : (t a).2.2 = n - b := by have := hf a ha (by omega); omega
    let k := n - 1 - (t a).2.1
    have hbk : b ≤ k := by dsimp [k]; omega
    have hkn : k < n := by dsimp [k]; omega
    have hk : n - 1 - k = (t a).2.1 := by dsimp [k]; omega
    have digit (i : ℕ) (hi : b ≤ i) (hik : i ≤ k) : x i = (t a).1 (n - 1 - i) := by
      rw [hx i (by omega)]
      exact sum_eq_single_of_mem a ha fun c hc hca => (hS c hc).digit_zero fun hj =>
        Set.disjoint_left.mp (hd hc ha hca) hj ⟨by omega, by omega⟩
    have refl (i : ℕ) (hi : b ≤ i) (hin : i < n) :
        periodicTheta L (t a).2.2 (n - 1 - i) = maxLStarBlock L b i := by
      rw [periodicTheta_apply, ite_eq_left (by omega), maxLStarBlock_of_le hi,
        show (t a).2.2 - 1 - (n - 1 - i) = i - b by omega]
    refine ⟨k, hbk, hkn, ?_, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨hbi, hik⟩ := hi
      rw [digit i hbi hik.le, (hS a ha).digit_eq (by omega), refl i hbi (by omega)]
    · rw [digit k hbk le_rfl, ← refl k hbk hkn, hk]
      exact (hS a ha).first_digit_le
    · intro h
      rw [digit k hbk le_rfl, ← refl k hbk hkn, hk]
      exact (hS a ha).first_digit_lt (by omega)
    · intro c hc hlow
      by_contra! hhigh
      have hne : c ≠ a := by rintro rfl; omega
      exact Set.disjoint_left.mp (hd hc ha hne)
        (show (t a).2.1 ∈ Set.Ico (t c).2.1 (t c).2.2 from ⟨by omega, by omega⟩)
        ⟨le_rfl, (hS a ha).2.1⟩
  · push Not at hc
    have hzero : x b = 0 := by
      rw [hx b hb]
      exact sum_eq_zero fun a ha => (hS a ha).digit_zero (hc a ha)
    have hlt : x b < maxLStarBlock L b b := by
      simpa [hzero, maxLStarBlock_of_le (le_refl b)] using Nat.pos_of_ne_zero he
    refine ⟨b, le_rfl, hb, by simp, hlt.le, fun _ => hlt, ?_⟩
    intro a ha hlo
    by_contra! hu
    exact hc a ha ⟨by omega, by omega⟩

/-- **Bound for a reversed integer word.** Let $L$ have length at least two and nonzero first
entry, with fundamental sequence $Q$ for its $L^*$-collection. Reverse an admissible integer
word supported below $n$ into the first $n$ digits of $x$. If $d$ is at least $n$ or the digit
at $d$ differs from the maximal block starting at zero, the weighted sum of those $n$ digits
is at most the weighted sum of the first $d+1$ digits of that maximal block. -/
public theorem sum_reversed_word_le (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hQ : IsLStarFundamentalSequence L Q) {μ : ℕ →₀ ℕ}
    (hμ : μ ∈ periodicZeckendorfCollection L) {n : ℕ} (hz : ∀ j, n ≤ j → μ j = 0)
    {x : ℕ → ℕ} (hx : ∀ i < n, x i = μ (n - 1 - i)) {d : ℕ}
    (hd : d < n → x d ≠ maxLStarBlock L 0 d) :
    ∑ i ∈ range n, (x i : ℝ) * Q i ≤ ∑ i ∈ range (d + 1), (maxLStarBlock L 0 i : ℝ) * Q i := by
  classical
  obtain ⟨blocks, hblock, hpair, hμ⟩ := hμ
  -- Index the blocks by their positions in the list.
  let t (a : Fin blocks.length) := blocks[a.1]
  have hS : ∀ a ∈ (univ : Finset (Fin blocks.length)), IsLBlock L (t a).1 (t a).2.1 (t a).2.2 :=
    fun a _ => hblock _ (List.getElem_mem a.2)
  have hsep (a c : Fin blocks.length) (h : a < c) :
      (t a).2.2 ≤ (t c).2.1 ∨ (t c).2.2 ≤ (t a).2.1 :=
    List.pairwise_iff_getElem.mp hpair a c a.2 c.2 h
  have hdisj : ((univ : Finset (Fin blocks.length)) : Set (Fin blocks.length)).PairwiseDisjoint
      fun a => Set.Ico (t a).2.1 (t a).2.2 := by
    intro a _ c _ hac
    have hor := (lt_or_gt_of_ne hac).elim (hsep a c) fun h => (hsep c a h).symm
    exact Set.disjoint_left.mpr fun j hj hj' => by
      obtain ⟨h1, h2⟩ := hj
      obtain ⟨h3, h4⟩ := hj'
      omega
  have hsum (j : ℕ) : μ j = ∑ a, (t a).1 j := by
    rw [hμ, ← Fin.sum_univ_fun_getElem blocks Prod.fst, Finsupp.finsetSum_apply]
  have free : ∀ a ∈ (univ : Finset (Fin blocks.length)),
      (t a).2.1 < n - 0 → (t a).2.2 ≤ n - 0 := by
    intro a ha hlo
    by_contra! hu
    have hlt : (t a).2.1 < (t a).2.2 - 1 := by omega
    have hle := single_le_sum (f := fun c => (t c).1 ((t a).2.2 - 1))
      (fun _ _ => Nat.zero_le _) ha
    rw [← hsum, hz _ (by omega), (hS a ha).digit_eq hlt, periodicTheta_apply,
      ite_eq_left (by omega), Nat.sub_self, Nat.zero_mod] at hle
    exact he (Nat.eq_zero_of_le_zero hle)
  -- A strict decrease at k pays for the entire remaining suffix, worth at most Q k.
  have step (r b : ℕ) (hr : n - b = r) (hb : b < n)
      (hf : ∀ a ∈ (univ : Finset (Fin blocks.length)), (t a).2.1 < n - b → (t a).2.2 ≤ n - b) :
      ∃ k, b ≤ k ∧ k < n ∧ Set.EqOn x (maxLStarBlock L b) (Set.Ico b k) ∧
        ∑ i ∈ Ico b n, (x i : ℝ) * Q i ≤
          ∑ i ∈ range (k + 1), (maxLStarBlock L b i : ℝ) * Q i := by
    induction r using Nat.strong_induction_on generalizing b with
    | _ r ih =>
      obtain ⟨k, hbk, hkn, heq, hle, hlt, hf'⟩ := next_reversed_block he hS hdisj
        (fun i hi => (hx i hi).trans (hsum _)) hb hf
      refine ⟨k, hbk, hkn, heq, ?_⟩
      have hpre : ∑ i ∈ Ico b k, (x i : ℝ) * Q i ≤
          ∑ i ∈ range k, (maxLStarBlock L b i : ℝ) * Q i := by
        rw [sum_congr (s₂ := Ico b k) (g := fun i => (maxLStarBlock L b i : ℝ) * Q i)
          rfl (fun i hi => by rw [heq (mem_Ico.mp hi)])]
        exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
          fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (hQ.pos i).le
      rw [← sum_Ico_consecutive _ (show b ≤ k + 1 by omega) hkn, sum_Ico_succ_top hbk,
        sum_range_succ]
      rcases eq_or_lt_of_le (show k + 1 ≤ n from hkn) with h | h
      · rw [h, Ico_self, sum_empty, add_zero]
        exact add_le_add hpre (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (hQ.pos k).le)
      · obtain ⟨j, -, -, -, hs⟩ := ih (n - (k + 1)) (by omega) _ rfl h hf'
        have ht := hs.trans_lt ((hQ.maxBlock hL he (k + 1)).2 (j + 1))
        rw [← hQ.eq_pow hL he k] at ht
        have hc : (x k : ℝ) + 1 ≤ maxLStarBlock L b k := by exact_mod_cast hlt h
        linarith [mul_le_mul_of_nonneg_right hc (hQ.pos k).le]
  by_cases hn : 0 < n
  · obtain ⟨k, -, hkn, heq, hs⟩ := step n 0 (Nat.sub_zero _) hn free
    have hkd : k ≤ d := le_of_not_gt fun h => hd (h.trans hkn) (heq ⟨Nat.zero_le _, h⟩)
    rw [Nat.Ico_zero_eq_range] at hs
    exact hs.trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hkd))
      fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (hQ.pos i).le)
  · rw [Nat.eq_zero_of_not_pos hn, range_zero, sum_empty]
    exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hQ.pos i).le

private theorem rev_max (L : List ℕ) (n : ℕ) :
    zeckendorfRev n (maxLStarBlock L 0) = periodicTheta L n := by
  ext j
  simp [zeckendorfRev_apply, periodicTheta_apply, maxLStarBlock_of_le (Nat.zero_le _)]

-- A discrepancy between the two maximal words gives a uniform strict upper bound
-- for the evaluations of all finite prefixes of the smaller word in the larger system.
public theorem first_weight_lt (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q') :
    Q' 0 < Q 0 := by
  have hne : maxLStarBlock L 0 ≠ maxLStarBlock L' 0 := by
    intro heq
    have ht : periodicTheta L = periodicTheta L' := by
      funext n
      rw [← rev_max, ← rev_max, heq]
    apply hp.ssubset.2
    unfold periodicZeckendorfCollection IsLBlock
    rw [ht]
  obtain ⟨d, hd⟩ := Function.ne_iff.mp hne
  by_contra! hle
  obtain ⟨hs, -⟩ := hQ.maxBlock hp.two_le_length hp.head_ne_zero 0
  have H := (hQ'.maxBlock hp.two_le_length' hp.head_ne_zero' 0).2 (d + 1)
  rw [pow_zero] at hs H
  apply H.not_ge
  refine le_of_tendsto hs.tendsto_sum_nat ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hμ := hp.subset (periodicTheta_mem (L := L) hn)
  have hz (j : ℕ) (hj : n ≤ j) : periodicTheta L n j = 0 := by
    rw [periodicTheta_apply, ite_eq_right (not_lt.mpr hj)]
  have hx (i : ℕ) (hi : i < n) : maxLStarBlock L 0 i = periodicTheta L n (n - 1 - i) := by
    rw [← rev_max, zeckendorfRev_apply, ite_eq_left (by omega),
      show n - 1 - (n - 1 - i) = i by omega]
  refine le_trans ?_ (sum_reversed_word_le hp.two_le_length' hp.head_ne_zero' hQ' hμ hz hx
    (fun _ => hd))
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [hQ.eq_pow hp.two_le_length hp.head_ne_zero i,
    hQ'.eq_pow hp.two_le_length' hp.head_ne_zero' i]
  exact pow_le_pow_left₀ (hQ.pos 0).le hle _

-- At sufficiently large lengths the maximal word is a candidate successor bound.
private theorem bar_supported {ε : ℕ → ℕ} (hlt : DescLexLT ε (maxLStarBlock L 0)) :
    ∀ᶠ n in atTop,
      let μ := zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n ε)
      μ ∈ periodicZeckendorfCollection L ∧ ∀ j, n ≤ j → μ j = 0 := by
  classical
  obtain ⟨i, hi, hprev⟩ := hlt
  filter_upwards [eventually_gt_atTop i] with n hn
  have hlt : AscLexLT (zeckendorfRev n ε) (periodicTheta L n) := by
    rw [← rev_max]
    refine ⟨n - 1 - i, ?_, ?_⟩
    · simpa only [zeckendorfRev_apply, ite_eq_left (show n - 1 - i < n by omega),
        show n - 1 - (n - 1 - i) = i by omega] using hi
    · intro j hj
      rw [zeckendorfRev_apply, zeckendorfRev_apply]
      split
      · exact hprev _ (by omega)
      · rfl
  let E := periodicZeckendorfCollection L
  by_cases h : ∃ a b, IsImmediatePredecessor E (zeckendorfRev n ε) b ∧ IsImmediateSuccessor E b a
  · obtain ⟨b, hb, ha⟩ := zeckendorfBar_spec h
    refine ⟨ha.1, fun j hj => ?_⟩
    have hz (k : ℕ) (hk : n ≤ k) : periodicTheta L n k = 0 := by
      rw [periodicTheta_apply, ite_eq_right (not_lt.mpr hk)]
    have hbt : AscLexLT b (periodicTheta L n) := subcollectionLT_eval_eq_eval_bar.asc_iff.mpr
      ((subcollectionLT_eval_eq_eval_bar.asc_iff.mp hb.2.1).trans
        (subcollectionLT_eval_eq_eval_bar.asc_iff.mp hlt))
    rcases ha.2.2 _ (periodicTheta_mem (L := L) (by omega : 0 < n)) hbt with
      heq | ⟨k, hk, heq⟩
    · exact (DFunLike.congr_fun heq j).symm.trans (hz j hj)
    · have hkn : k < n := lt_of_not_ge fun hkn => by rw [hz k hkn] at hk; omega
      exact (heq j (by omega)).trans (hz j hj)
  · dsimp only
    rw [zeckendorfBar, dite_eq_right h]
    exact ⟨⟨[], by simp⟩, fun _ _ => rfl⟩

private theorem eval_revBar_le_one (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hQ : IsLStarFundamentalSequence L Q) (ε : ℕ → ℕ) :
    zeckendorfRealEval Q (zeckendorfRevBar L ε) ≤ 1 := by
  classical
  obtain ⟨hs, hbound⟩ := hQ.maxBlock hL he 0
  rw [pow_zero] at hs hbound
  by_cases hlt : DescLexLT ε (maxLStarBlock L 0)
  · let μ (n : ℕ) := zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n ε)
    have hev (i : ℕ) : ∀ᶠ n in atTop, zeckendorfRevBar L ε i ≤ zeckendorfRev n (μ n) i := by
      rw [zeckendorfRevBar, ite_eq_left hlt]
      split
      · rename_i h
        exact h.choose_spec.mono fun _ eq => eq.ge
      · exact Eventually.of_forall fun _ => Nat.zero_le _
    have hnn (i : ℕ) : 0 ≤ (zeckendorfRevBar L ε i : ℝ) * Q i :=
      mul_nonneg (Nat.cast_nonneg _) (hQ.pos i).le
    have hb (r : ℕ) : ∑ i ∈ range r, (zeckendorfRevBar L ε i : ℝ) * Q i ≤ 1 := by
      have hr' : ∀ᶠ n in atTop, ∀ i ∈ range r, zeckendorfRevBar L ε i ≤ zeckendorfRev n (μ n) i :=
        (eventually_all_finset _).mpr fun i _ => hev i
      obtain ⟨n, ⟨hmem, hz⟩, hr, hrev⟩ :=
        ((bar_supported hlt).and ((eventually_ge_atTop r).and hr')).exists
      have hx (i : ℕ) (hi : i < n) : zeckendorfRev n (μ n) i = μ n (n - 1 - i) := by
        rw [zeckendorfRev_apply, ite_eq_left hi]
      have hs' := sum_reversed_word_le hL he hQ hmem hz hx (d := n) (fun h => (lt_irrefl n h).elim)
      refine le_trans ?_ (hs'.trans (hbound (n + 1)).le)
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hr)
        (f := fun i => (zeckendorfRev n (μ n) i : ℝ) * Q i)
        fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (hQ.pos i).le)
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (by exact_mod_cast hrev i hi)
        (hQ.pos i).le
    exact le_of_tendsto (summable_of_sum_range_le hnn hb).hasSum.tendsto_sum_nat
      (Eventually.of_forall hb)
  · rw [zeckendorfRevBar_of_not_descLexLT L hlt]
    exact hs.tsum_eq.le

-- The defining set is nonempty since the ratio of the two bases is less than one.
private theorem generic_bound (ha : 0 < Q 0) (hb : 0 < Q' 0) (hba : Q' 0 < Q 0) :
    Real.logb (Q' 0) (Q 0) / Q' 0 < (Q 0 / Q' 0) ^ zeckendorfGenericExponent Q Q' := by
  let g := Real.logb (Q' 0) (Q 0)
  have hex : ∃ p : ℕ, 0 < p ∧ g * Q' 0 ^ (p - 1) < Q 0 ^ p := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb.le ha.le)
      ((div_lt_one ha).mpr hba)).const_mul g
    rw [mul_zero] at ht
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds ha)).exists
    refine ⟨n + 1, Nat.succ_pos _, ?_⟩
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos ha n)] at hn
    simpa only [Nat.add_sub_cancel, pow_succ', g] using hn
  obtain ⟨hp, h⟩ := zeckendorfGenericExponent_spec (Q := Q) (Q' := Q') hex
  rw [div_pow, div_lt_div_iff₀ hb (pow_pos hb _)]
  conv_lhs => rhs; rw [← Nat.sub_add_cancel hp, pow_succ]
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right h hb

private theorem ratio_increment {x y a b g : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hb : 0 < b) (hg : 0 < g) (hg' : g < 1) (h : g * (b / x) < a) :
    y / x ^ g < (y + a) / (x + b) ^ g := by
  have hs : 0 ≤ b / x := div_nonneg hb.le hx.le
  have hpow := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ b / x) hg.le hg'.le
  have hyb : y * (1 + b / x) ^ g < y + a := by
    refine (mul_le_mul_of_nonneg_left hpow hy).trans_lt ?_
    rw [mul_add, mul_one]
    exact add_lt_add_right ((mul_le_of_le_one_left (mul_nonneg hg.le hs) hy').trans_lt h) y
  rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos (add_pos hx hb) _),
    show x + b = (1 + b / x) * x by field_simp,
    Real.mul_rpow (by positivity) hx.le, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hyb (Real.rpow_pos_of_pos hx _)

/-- **Monotonicity of the ratio under steep increments.** Let $L$ and $\tilde L$ form a periodic
Zeckendorf pair, let $Q$ be a fundamental sequence of the collection $E^*$ determined by $L$, and
let $\tilde Q$ be a fundamental sequence of the collection $\tilde E^*$ determined by $\tilde L$.
Put $\omega = Q_0$, $\tilde\omega = \tilde Q_0$ and $\gamma = \log_{\tilde\omega} \omega$, and let
$p$ be the generic exponent of $Q, \tilde Q$. Let $\varepsilon \in \tilde E^*$ with
$x = \sum_k \varepsilon_k \tilde Q_k \ge \tilde\omega$, and put
$y = \sum_k \overline{\mathrm{rev}}(\varepsilon)_k Q_k$, with $\overline{\mathrm{rev}}$ taken
with respect to $L$. If $\Delta x > 0$, $\Delta y > 0$ and
$(\omega / \tilde\omega)^p \le \Delta y / \Delta x$, then
$y / x^\gamma < (y + \Delta y) / (x + \Delta x)^\gamma$.

The hypothesis $x \ge \tilde\omega$ follows the reading of Lemma 17. As printed (for all
$\varepsilon \in \tilde E^*$) the lemma fails for $L = (1, 0)$, $\tilde L = (1, 1)$, $\varepsilon$
the coefficient function with a single $1$ at index $3$ ($x = 1/16$, $y = \omega^4$,
$y / x^\gamma = 1$), $\Delta x = 10^{-8}$ and $\Delta y = (\omega / \tilde\omega)^2 \Delta x$: the
right side is $0.99999999364\ldots$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Lemma 18 (`integers-2025-A25-lem-18`). -/
public theorem div_rpow_lt_add_div_add_rpow_of_genericBound {L L' : List ℕ}
    (hp : IsPeriodicZeckendorfPair L L') {Q Q' : ℕ → ℝ} (hQ : IsLStarFundamentalSequence L Q)
    (hQ' : IsLStarFundamentalSequence L' Q') {ε : ℕ → ℕ} (hε : ε ∈ lStarCollection L')
    (hx : Q' 0 ≤ zeckendorfRealEval Q' ε) {Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy)
    (hΔ : (Q 0 / Q' 0) ^ zeckendorfGenericExponent Q Q' ≤ Δy / Δx) :
    zeckendorfRealEval Q (zeckendorfRevBar L ε) /
        zeckendorfRealEval Q' ε ^ Real.logb (Q' 0) (Q 0) <
      (zeckendorfRealEval Q (zeckendorfRevBar L ε) + Δy) /
        (zeckendorfRealEval Q' ε + Δx) ^ Real.logb (Q' 0) (Q 0) := by
  obtain ⟨ha, ha'⟩ := hQ.mem_Ioo 0
  obtain ⟨hb, hb'⟩ := hQ'.mem_Ioo 0
  have hx0 := (hQ'.bijOn.mapsTo hε).1
  have hba := first_weight_lt hp hQ hQ'
  have hg := Real.logb_pos_of_base_lt_one hb hb' ha ha'
  have hg' : Real.logb (Q' 0) (Q 0) < 1 := by
    rw [Real.logb, div_lt_iff_of_neg (Real.log_neg hb hb'), one_mul]
    exact Real.log_lt_log hb hba
  refine ratio_increment hx0 (tsum_nonneg fun i => mul_nonneg (Nat.cast_nonneg _) (hQ.pos i).le)
    (eval_revBar_le_one hp.two_le_length hp.head_ne_zero hQ ε) hΔx hg hg' ?_
  rw [← mul_div_assoc, div_lt_iff₀ hx0, ← lt_div_iff₀ hΔx, mul_div_right_comm]
  exact ((div_lt_iff₀ hb).mp ((generic_bound ha hb hba).trans_le hΔ)).trans_le
    (mul_le_mul_of_nonneg_left hx (div_pos hΔy hΔx).le)

/-- **Monotonicity of the ratio under fundamental increments (Corollary 3).** Let $L$ and
$\tilde L$ form a periodic Zeckendorf pair, let $Q$ be a fundamental sequence of the collection
$E^*$ determined by $L$, and let $\tilde Q$ be a fundamental sequence of the collection
$\tilde E^*$ determined by $\tilde L$; indices start at $0$. Put $\omega = Q_0$,
$\tilde\omega = \tilde Q_0$ and $\gamma = \log_{\tilde\omega} \omega$, let $p$ be the generic
exponent of $Q$ and $\tilde Q$, let $\delta^*$ be the function $\delta^*$ of $L$, $\tilde L$, $Q$,
$\tilde Q$, and let $\overline{\mathrm{rev}}$ be the map determined by $L$. Let
$\varepsilon \in \tilde E^*$ with $x = \sum_k \varepsilon_k \tilde Q_k \ge \tilde\omega$, put
$y = \sum_k \overline{\mathrm{rev}}(\varepsilon)_k Q_k$, and let $m$ be a natural number with
$p \le m + 1$. Then $\delta^*(x) = y / x^\gamma$ and
$y / x^\gamma < (y + Q_m) / (x + \tilde Q_m)^\gamma$.

The hypothesis $x \ge \tilde\omega$ follows the reading of Lemma 17; in the paper's one-based
indexing $Q_m$ is $Q_n$ with $n = m + 1 \ge p$. As printed (for all $\varepsilon \in \tilde E^*$)
the corollary fails for $L = (1, 0)$, $\tilde L = (1, 1)$, $n = p = 2$ and
$\varepsilon = \beta^{11} + \beta^{13}$ (single ones in the paper's entries $11$ and $13$), for
which $\overline{\mathrm{rev}}(\varepsilon) = \varepsilon$: the left side $1.18363\ldots$ exceeds
the right side $1.01645\ldots$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Corollary 3 (`integers-2025-A25-cor-3`). -/
public theorem zeckendorfDeltaStar_lt_add_fundamental {L L' : List ℕ}
    (hp : IsPeriodicZeckendorfPair L L') {Q Q' : ℕ → ℝ} (hQ : IsLStarFundamentalSequence L Q)
    (hQ' : IsLStarFundamentalSequence L' Q') {ε : ℕ → ℕ} (hε : ε ∈ lStarCollection L')
    (hx : Q' 0 ≤ zeckendorfRealEval Q' ε) {m : ℕ} (hm : zeckendorfGenericExponent Q Q' ≤ m + 1) :
    zeckendorfDeltaStar L L' Q Q' (zeckendorfRealEval Q' ε) =
        zeckendorfRealEval Q (zeckendorfRevBar L ε) /
          zeckendorfRealEval Q' ε ^ Real.logb (Q' 0) (Q 0) ∧
      zeckendorfRealEval Q (zeckendorfRevBar L ε) /
          zeckendorfRealEval Q' ε ^ Real.logb (Q' 0) (Q 0) <
        (zeckendorfRealEval Q (zeckendorfRevBar L ε) + Q m) /
          (zeckendorfRealEval Q' ε + Q' m) ^ Real.logb (Q' 0) (Q 0) := by
  obtain ⟨hb, hb'⟩ := hQ'.mem_Ioo 0
  have hx1 := (hQ'.bijOn.mapsTo hε).2
  constructor
  · have h : ∃ η ∈ lStarCollection L', zeckendorfRealEval Q' η = zeckendorfRealEval Q' ε :=
      ⟨ε, hε, rfl⟩
    rw [zeckendorfDeltaStar_of_mem_Ico hb hb' hx hx1, zeckendorfDeltaStarOne, dite_eq_left h,
      hQ'.bijOn.injOn h.choose_spec.1 hε h.choose_spec.2]
  · refine div_rpow_lt_add_div_add_rpow_of_genericBound hp hQ hQ' hε hx (hQ'.pos m) (hQ.pos m) ?_
    rw [hQ.eq_pow hp.two_le_length hp.head_ne_zero m,
      hQ'.eq_pow hp.two_le_length' hp.head_ne_zero' m, ← div_pow]
    exact pow_le_pow_right₀ ((one_lt_div hb).mpr (first_weight_lt hp hQ hQ')).le hm

private theorem rev_blocks {L : List ℕ} {x : ℕ → ℕ}
    (h : ∀ b, ∃ k, b ≤ k ∧ x k < maxLStarBlock L b k ∧
      ∀ i, b ≤ i → i < k → x i = maxLStarBlock L b i) (m b : ℕ) :
    ∃ blocks : List ((ℕ →₀ ℕ) × ℕ × ℕ),
      (∀ t ∈ blocks, IsLBlock L t.1 t.2.1 t.2.2 ∧ t.2.2 ≤ m) ∧
      blocks.Pairwise (fun a c => a.2.2 ≤ c.2.1 ∨ c.2.2 ≤ a.2.1) ∧
      zeckendorfRev m (fun i => x (b + i)) = (blocks.map Prod.fst).sum := by
  induction m using Nat.strong_induction_on generalizing b with
  | ind m ih =>
    by_cases hm : m = 0
    · exact ⟨[], by simp [hm, zeckendorfRev]⟩
    obtain ⟨k, hbk, hk, hp⟩ := h b
    have he (j : ℕ) (hj : j < m) (hj' : b + (m - 1 - j) < k) :
        x (b + (m - 1 - j)) = periodicTheta L m j := by
      rw [hp _ (by omega) hj', maxLStarBlock_of_le (by omega), Nat.add_sub_cancel_left,
        periodicTheta_apply, ite_eq_left hj]
    by_cases hkm : b + m ≤ k
    · refine ⟨[(periodicTheta L m, 0, m)], ?_, by simp, ?_⟩
      · simp only [List.mem_singleton, forall_eq]
        exact ⟨⟨by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩, le_rfl⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        ext j
        rw [zeckendorfRev_apply]
        split
        · exact he j ‹j < m› (by omega)
        · rw [periodicTheta_apply, ite_eq_right ‹¬j < m›]
    -- Reflect the first complete block and recurse on the shorter prefix after it.
    let a := b + m - 1 - k
    have ha : a < m := by dsimp [a]; omega
    let μ := zeckendorfRev m (fun i => x (b + i))
    let z := μ.filter (a ≤ ·)
    have hz : IsLBlock L z a m := by
      refine ⟨by omega, ha, Or.inr ⟨?_, ?_, ?_⟩⟩
      · ext j
        simp only [z, μ, Finsupp.filter_apply, zeckendorfRev_apply]
        by_cases haj : a < j
        · rw [ite_eq_left haj, ite_eq_left haj, ite_eq_left haj.le]
          split
          · exact he j ‹j < m› (by dsimp [a] at haj; omega)
          · rw [periodicTheta_apply, ite_eq_right ‹¬j < m›]
        · simp [haj]
      · rw [maxLStarBlock_of_le hbk] at hk
        simp only [z, μ, Finsupp.filter_apply, le_refl, ite_true, zeckendorfRev_apply,
          periodicTheta_apply, ha, show m - 1 - a = k - b by dsimp [a]; omega,
          Nat.add_sub_of_le hbk]
        exact hk
      · ext j
        simp only [z, Finsupp.filter_apply, Finsupp.zero_apply]
        split_ifs <;> first | rfl | omega
    obtain ⟨ts, ht, hd, hs⟩ := ih a ha (k + 1)
    refine ⟨(z, a, m) :: ts, ?_, List.pairwise_cons.mpr ⟨fun t hmem =>
      Or.inr (ht t hmem).2, hd⟩, ?_⟩
    · intro t hmem
      rcases List.mem_cons.mp hmem with rfl | ht'
      · exact ⟨hz, le_rfl⟩
      · exact ⟨(ht t ht').1, (ht t ht').2.trans ha.le⟩
    · rw [List.map_cons, List.sum_cons, ← hs]
      ext j
      simp only [z, μ, Finsupp.add_apply, Finsupp.filter_apply, zeckendorfRev_apply]
      by_cases hj : j < a
      · simp [hj, hj.trans ha, not_le.mpr hj,
          show k + 1 + (a - 1 - j) = b + (m - 1 - j) by dsimp [a] at *; omega]
      · simp [hj, le_of_not_gt hj]

/-- If the first digit is positive and every tail first differs from its maximal block by a
smaller digit, the reversal-and-bar map fixes the sequence. -/
public theorem zeckendorfRevBar_eq_of_forall_tail {L : List ℕ} {x : ℕ → ℕ} (hx : 0 < x 0)
    (h : ∀ b, ∃ k, b ≤ k ∧ x k < maxLStarBlock L b k ∧
      ∀ i, b ≤ i → i < k → x i = maxLStarBlock L b i) : zeckendorfRevBar L x = x := by
  classical
  obtain ⟨k, _, hk, hp⟩ := h 0
  have hlt : DescLexLT x (maxLStarBlock L 0) := ⟨k, hk, fun i hi => hp i (Nat.zero_le _) hi⟩
  rw [zeckendorfRevBar, ite_eq_left hlt]
  funext i
  have hev : ∀ᶠ n in Filter.atTop,
      zeckendorfRev n (zeckendorfBar (periodicZeckendorfCollection L) (zeckendorfRev n x)) i =
        x i := by
    filter_upwards [Filter.eventually_gt_atTop i] with n hn
    obtain ⟨ts, ht, hd, hs⟩ := rev_blocks h n 0
    have hm : zeckendorfRev n x ∈ periodicZeckendorfCollection L :=
      ⟨ts, fun t hmem => (ht t hmem).1, hd, by simpa using hs⟩
    have hne : zeckendorfRev n x ≠ 0 := by
      intro heq
      have := DFunLike.congr_fun heq (n - 1)
      simp [zeckendorfRev_apply, show n - 1 < n by omega, hx.ne'] at this
    rw [zeckendorfBar_eq_of_mem_periodic hm hne,
      zeckendorfRev_apply, ite_eq_left hn, zeckendorfRev_apply, ite_eq_left (by omega),
      show n - 1 - (n - 1 - i) = i by omega]
  split
  · rename_i hex
    obtain ⟨n, h₁, h₂⟩ := (hex.choose_spec.and hev).exists
    exact h₁.symm.trans h₂
  · rename_i hnot
    exact (hnot ⟨x i, hev⟩).elim

end MetaMathlibExt
