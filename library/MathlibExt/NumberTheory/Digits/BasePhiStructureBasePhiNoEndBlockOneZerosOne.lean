/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.BasePhiRepresentations
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.LinearCombination

/-!
# No base phi expansion has end block `1 0^{2m} 1`

We prove `basePhi_no_end_block_one_zeros_one`: for $m \ge 2$, no base phi expansion $S$ of a
natural number $N$ has the digits $1\,0^{2m}\,1$ at the positions $2m+1, \dots, 0$.

The proof uses the conjugate $\psi = 1 - \varphi$ of the golden ratio $\varphi$. For every natural
number $n$ the number $\varphi^n + \psi^n$ is an integer, so replacing $\varphi^i$ by $-\psi^i$ at
every position $i \ge 0$ of $S$ changes its value $N$ by an integer. Suppose $S$ has the block.
The positions of $S$ that are at least $0$ are $0$, $2m+1$ and a set $Q$ of positions at least
$2m+3$, and the negative positions of $S$ are at most $-2$. Hence the modified value equals
$t - 1$, where $t = v + \varphi^{-(2m+1)} - \sum_{i \in Q} \psi^i$ and $v$ is the value of the
negative part. Bergman bounds give $0 \le v < \varphi^{-1}$ and
$\lvert \sum_{i \in Q} \psi^i \rvert < \varphi^{-(2m+2)}$. Since
$\varphi^{-(2m+1)} + \varphi^{-(2m+2)} = \varphi^{-2m} \le \varphi^{-2} = 1 - \varphi^{-1}$
(this step only needs $m \ge 1$), we get $0 < t < 1$, which is impossible for the integer $t$.

## References

* F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24 (2024), Article A24
  (arXiv:2305.08349), Lemma 6.
-/

open scoped goldenRatio

namespace MetaMathlibExt

open BasePhiRepresentations

/-- A digit block of zeros followed by a one: the zeros are absent positions and the final one is
an occupied position. -/
private lemma hasDigitBlock_replicate_zero_one {S : Finset ℤ} (n : ℕ) (k : ℤ)
    (h : HasDigitBlock S k (List.replicate n 0 ++ [1])) :
    (∀ j : ℕ, j < n → k - j ∉ S) ∧ k - n ∈ S := by
  induction n generalizing k with
  | zero => simpa [HasDigitBlock] using h
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, hasDigitBlock_cons] at h
    obtain ⟨h₀, h₁⟩ := h
    obtain ⟨ih₁, ih₂⟩ := ih (k - 1) h₁
    refine ⟨fun j hj => ?_, by rwa [show k - 1 - n = k - ((n + 1 : ℕ) : ℤ) by push_cast; ring]
      at ih₂⟩
    rcases j with _ | j
    · simpa using h₀
    · have := ih₁ j (by omega)
      rwa [show k - 1 - j = k - ((j + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-- The sum $\varphi^n + \psi^n$ is an integer. -/
private lemma exists_goldenRatio_pow_add_goldenConj_pow (n : ℕ) :
    ∃ z : ℤ, φ ^ n + ψ ^ n = z := by
  cases n with
  | zero => exact ⟨2, by norm_num⟩
  | succ n =>
    refine ⟨Nat.fib (n + 1) + 2 * Nat.fib n, ?_⟩
    rw [← Real.goldenRatio_mul_fib_succ_add_fib, ← Real.goldenConj_mul_fib_succ_add_fib]
    push_cast
    linear_combination (Nat.fib (n + 1) : ℝ) * Real.goldenRatio_add_goldenConj

/-- Over a Bergman support whose positions are at least `a`, the sum of the powers of the golden
conjugate has absolute value less than $\varphi^{1 - a}$. -/
private lemma abs_sum_goldenConj_zpow_lt {Q : Finset ℤ} (hQ : IsBergmanExpansion Q) {a : ℤ}
    (ha : ∀ i ∈ Q, a ≤ i) : |∑ i ∈ Q, ψ ^ i| < φ ^ (1 - a) := by
  have hneg : IsBergmanExpansion (Q.image (- ·)) := by
    intro i hi hj
    simp only [Finset.mem_image] at hi hj
    obtain ⟨x, hx, rfl⟩ := hi
    obtain ⟨y, hy, hxy⟩ := hj
    exact hQ y hy (by rwa [show y + 1 = x by omega])
  have hlt := bergman_value_lt hneg (k := 1 - a) (by
    intro i hi
    simp only [Finset.mem_image] at hi
    obtain ⟨x, hx, rfl⟩ := hi
    have := ha x hx
    omega)
  rw [basePhiValue, Finset.sum_image (fun x _ y _ h => neg_injective h)] at hlt
  calc |∑ i ∈ Q, ψ ^ i| ≤ ∑ i ∈ Q, |ψ ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Q, φ ^ (-i) := Finset.sum_congr rfl fun i _ => by
      rw [abs_zpow, abs_of_neg Real.goldenConj_neg, ← Real.inv_goldenRatio, zpow_neg, inv_zpow]
    _ < _ := hlt

/-- **For $m \ge 2$, no base phi expansion has end block $1\,0^{2m}\,1$.** Let $m \ge 2$, let $N$
be a natural number and let $S$ be a base phi expansion of $N$, given as the set of positions of
its digits $1$. Then the digits $d_{2m+1} d_{2m} \cdots d_1 d_0$ at positions $2m+1, \dots, 0$ are
not $1\,0^{2m}\,1$: it is not the case that $2m+1 \in S$, $0 \in S$ and no $i$ with
$1 \le i \le 2m$ lies in $S$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Lemma 6 (`integers-2024-A24-lem-6`). -/
public theorem basePhi_no_end_block_one_zeros_one (m : ℕ) (hm : 2 ≤ m) (N : ℕ)
    (S : Finset ℤ) (hS : IsBasePhiExpansion N S) :
    ¬ HasDigitBlock S (2 * m + 1) (1 :: List.replicate (2 * m) 0 ++ [1]) := by
  intro h
  rw [List.cons_append, hasDigitBlock_cons] at h
  obtain ⟨htop, hrest⟩ := h
  have hk : (2 * m + 1 : ℤ) ∈ S := htop.mpr rfl
  obtain ⟨hgap, h0⟩ := hasDigitBlock_replicate_zero_one (2 * m) _ hrest
  replace h0 : (0 : ℤ) ∈ S := by
    convert h0 using 1
    push_cast
    ring
  have hgap' : ∀ i : ℤ, 1 ≤ i → i ≤ 2 * m → i ∉ S := by
    intro i h₁ h₂
    have := hgap (2 * m - i).toNat (by omega)
    rwa [show (2 * m + 1 - 1 - ((2 * m - i).toNat : ℕ) : ℤ) = i by omega] at this
  have hneg₁ : (-1 : ℤ) ∉ S := fun h => hS.1 (-1) h (by simpa using h0)
  have hk₁ : (2 * m + 1 + 1 : ℤ) ∉ S := hS.1 _ hk
  -- Replace `φ ^ i` by `-ψ ^ i` at the nonnegative positions; this changes the value by an integer.
  let r : ℤ → ℝ := fun i => if i < 0 then φ ^ i else -ψ ^ i
  have hint : ∀ i : ℤ, ∃ z : ℤ, φ ^ i - r i = z := by
    intro i
    by_cases hi : i < 0
    · exact ⟨0, by simp [r, hi]⟩
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, by omega⟩
      obtain ⟨z, hz⟩ := exists_goldenRatio_pow_add_goldenConj_pow n
      refine ⟨z, ?_⟩
      simp only [r, hi, ite_false, zpow_natCast]
      linarith
  choose l hl using hint
  have hsum : ∑ i ∈ S, r i = N - ∑ i ∈ S, l i := by
    have : basePhiValue S - ∑ i ∈ S, r i = ((∑ i ∈ S, l i : ℤ) : ℝ) := by
      rw [basePhiValue, ← Finset.sum_sub_distrib]
      push_cast
      exact Finset.sum_congr rfl fun i _ => hl i
    rw [hS.2] at this
    push_cast at this ⊢
    linarith
  -- Split the modified value into the negative part, the positions `0` and `2m+1`, and the rest.
  let R := S.filter (· < 0)
  let Q := S.filter (fun i : ℤ => 2 * (m : ℤ) + 1 < i)
  have hnonneg : S.filter (fun i => ¬ i < 0) = insert 0 (insert (2 * m + 1 : ℤ) Q) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Q]
    constructor
    · rintro ⟨hi, hi'⟩
      by_cases h1 : i = 0
      · exact Or.inl h1
      by_cases h2 : i = 2 * m + 1
      · exact Or.inr (Or.inl h2)
      refine Or.inr (Or.inr ⟨hi, ?_⟩)
      by_contra h3
      exact hgap' i (by omega) (by omega) hi
    · rintro (rfl | rfl | ⟨hi, hi'⟩)
      · exact ⟨h0, by omega⟩
      · exact ⟨hk, by omega⟩
      · exact ⟨hi, by omega⟩
  have hQ : ∀ i ∈ Q, 2 * m + 3 ≤ i := by
    intro i hi
    obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
    have : i ≠ 2 * (m : ℤ) + 1 + 1 := fun he => hk₁ (he ▸ hi)
    omega
  have hQB : IsBergmanExpansion Q := fun i hi hj =>
    hS.1 i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
  have hRB : IsBergmanExpansion R := fun i hi hj =>
    hS.1 i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
  have h0Q : (0 : ℤ) ∉ insert (2 * m + 1 : ℤ) Q := by
    simp only [Finset.mem_insert, Finset.mem_filter, Q, not_or]
    omega
  have hkQ : (2 * m + 1 : ℤ) ∉ Q := by
    simp [Q]
  have hsplit : ∑ i ∈ S, r i =
      basePhiValue R - 1 + φ ^ (-(2 * m + 1 : ℤ)) - ∑ i ∈ Q, ψ ^ i := by
    rw [← Finset.sum_filter_add_sum_filter_not S (· < 0), hnonneg, Finset.sum_insert h0Q,
      Finset.sum_insert hkQ, basePhiValue]
    have h₁ : ∑ i ∈ S.filter (· < 0), r i = ∑ i ∈ R, φ ^ i :=
      Finset.sum_congr rfl fun i hi => by simp [r, (Finset.mem_filter.mp hi).2]
    have h₂ : ∑ i ∈ Q, r i = -∑ i ∈ Q, ψ ^ i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := hQ i hi
      simp only [r, show ¬ i < 0 by omega, ite_false]
    have hψ : ψ = -φ⁻¹ := by rw [Real.inv_goldenRatio, neg_neg]
    have h₃ : ψ ^ (2 * m + 1 : ℤ) = -φ ^ (-(2 * m + 1 : ℤ)) := by
      rw [hψ, Odd.neg_zpow ⟨m, rfl⟩, inv_zpow']
    rw [h₁, h₂]
    simp only [r, lt_irrefl, ite_false, show ¬ (2 * m + 1 : ℤ) < 0 by omega, zpow_zero, h₃]
    ring
  -- Bounds on the three pieces.
  have hRlt : basePhiValue R < φ ^ (-1 : ℤ) := bergman_value_lt hRB fun i hi => by
    obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
    have : i ≠ -1 := fun he => hneg₁ (he ▸ hi)
    omega
  have hR0 : 0 ≤ basePhiValue R :=
    Finset.sum_nonneg fun i _ => (zpow_pos Real.goldenRatio_pos i).le
  have hQlt := abs_sum_goldenConj_zpow_lt hQB hQ
  rw [show 1 - (2 * m + 3 : ℤ) = -(2 * m + 1 : ℤ) - 1 by ring] at hQlt
  have hstep := pow_add_prev (-(2 * m + 1 : ℤ))
  rw [show -(2 * m + 1 : ℤ) + 1 = -(2 * m : ℤ) by ring] at hstep
  have hlt₁ : φ ^ (-(2 * m + 1 : ℤ) - 1) < φ ^ (-(2 * m + 1 : ℤ)) :=
    zpow_lt_zpow_right₀ Real.one_lt_goldenRatio (by omega)
  have hle₂ : φ ^ (-(2 * m : ℤ)) ≤ φ ^ (-1 - 1 : ℤ) :=
    zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by omega)
  have hone := pow_add_prev (-1 : ℤ)
  rw [show (-1 : ℤ) + 1 = 0 by norm_num, zpow_zero] at hone
  have habs := abs_lt.mp hQlt
  set z : ℤ := N - ∑ i ∈ S, l i + 1
  have hz : (z : ℝ) = basePhiValue R + φ ^ (-(2 * m + 1 : ℤ)) - ∑ i ∈ Q, ψ ^ i := by
    simp only [z]
    push_cast at hsum ⊢
    linarith
  have hz₀ : (0 : ℝ) < z := by rw [hz]; linarith
  have hz₁ : (z : ℝ) < 1 := by rw [hz]; linarith
  have h₀ : 0 < z := by exact_mod_cast hz₀
  have h₁ : z < 1 := by exact_mod_cast hz₁
  omega

end MetaMathlibExt
