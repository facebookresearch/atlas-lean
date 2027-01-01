/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.BasePhiRepresentations
public import MathlibExt.NumberTheory.LucasSequence
import MathlibExt.NumberTheory.Digits.BasePhiLucasPowers
import MathlibExt.NumberTheory.Digits.BergmanLucasEvenAdd

/-!
# Border words and codes of Lucas numbers

For `n ≥ 1` we determine the negative parts of the base phi expansions of the Lucas numbers
`L_{2n}`, `L_{2n+1}`, of `L_{2n+1} + 1` and of `L_{2n+2} - 1`, together with the Fibonacci codes
of these negative parts (`basePhi_lucas_border_codes`).

The proof writes down an explicit Bergman support for each of the first three numbers and
identifies it with the given expansion by uniqueness of Bergman expansions
(`IsBasePhiExpansion.iff_eq_of_bergman_value`):

* `L_{2n}` has the support `{2n, -2n}`;
* `L_{2n+1}` has the support `{2j : -n ≤ j ≤ n}`, since `L_{2n+1} = 1 + ∑_{j=1}^n L_{2j}`;
* `L_{2n+1} + 1` has the support `{2n + 1} ∪ {1 - 2j : 1 ≤ j ≤ n} ∪ {-2n - 2}`, since
  `φ ^ (2n+1) = L_{2n+1} + φ ^ (-(2n+1))` and the negative powers telescope to `1`.

For `L_{2n+2} - 1` the negative part is that of `L_{2n+2}` by the trident splitting
`basePhi_trident_splitting`. The codes are then sums of Fibonacci numbers of even, respectively
odd, index.

## References

* F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24 (2024), Article A24
  (arXiv:2305.08349), Lemma 10.
-/

open scoped goldenRatio

namespace MetaMathlibExt

namespace basePhi_lucas_border_codes

open BasePhiRepresentations (pow_add_prev)

-- The positions `2m` and `-2m` give a base phi expansion of `L_{2m}`.
private theorem pair_expansion (m : ℕ) (hm : 1 ≤ m) :
    IsBasePhiExpansion (lucasNumber (2 * m)) {2 * (m : ℤ), -(2 * (m : ℤ))} := by
  refine ⟨?_, ?_⟩
  · apply isBergmanExpansion_iff.mpr
    intro i hi hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    omega
  · rw [basePhiValue_eq_sum, Finset.sum_insert (by simp; omega), Finset.sum_singleton,
      BasePhiLucasPowers.pair_value]

-- The positions `2m`, `0` and `-2m` give a base phi expansion of `L_{2m} + 1`.
private theorem pair_zero_expansion (m : ℕ) (hm : 1 ≤ m) :
    IsBasePhiExpansion (lucasNumber (2 * m) + 1) {2 * (m : ℤ), 0, -(2 * (m : ℤ))} := by
  refine ⟨?_, ?_⟩
  · apply isBergmanExpansion_iff.mpr
    intro i hi hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    omega
  · rw [basePhiValue_eq_sum, Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton, zpow_zero, Nat.cast_add,
      Nat.cast_one, ← BasePhiLucasPowers.pair_value]
    ring

-- `φ ^ (2n+1) - φ ^ (-(2n+1)) = L_{2n+1}`, from the even case and `L_{2n+2} = L_{2n+1} + L_{2n}`.
private theorem odd_value (n : ℕ) :
    φ ^ (2 * (n : ℤ) + 1) - φ ^ (-(2 * (n : ℤ) + 1)) = (lucasNumber (2 * n + 1) : ℝ) := by
  have h₁ := BasePhiLucasPowers.pair_value n
  have h₂ := BasePhiLucasPowers.pair_value (n + 1)
  have h₃ := pow_add_prev (2 * (n : ℤ) + 1)
  have h₄ := pow_add_prev (-(2 * (n : ℤ) + 1))
  have hL : lucasNumber (2 * (n + 1)) = lucasNumber (2 * n + 1) + lucasNumber (2 * n) := rfl
  have e₁ : φ ^ (2 * ((n + 1 : ℕ) : ℤ)) = φ ^ (2 * (n : ℤ) + 1 + 1) := by
    congr 1
  have e₂ : φ ^ (-(2 * ((n + 1 : ℕ) : ℤ))) = φ ^ (-(2 * (n : ℤ) + 1) - 1) := by
    congr 1
  rw [e₁, e₂, hL, Nat.cast_add] at h₂
  rw [show 2 * (n : ℤ) + 1 - 1 = 2 * (n : ℤ) by ring] at h₃
  rw [show -(2 * (n : ℤ) + 1) + 1 = -(2 * (n : ℤ)) by ring] at h₄
  linarith

-- `1 + ∑_{i < n} L_{2i+2} = L_{2n+1}`.
private theorem sum_lucas_even (n : ℕ) :
    ∑ i ∈ Finset.range n, lucasNumber (2 * i + 2) + 1 = lucasNumber (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hL : lucasNumber (2 * (n + 1) + 1) = lucasNumber (2 * n + 2) + lucasNumber (2 * n + 1) :=
      rfl
    rw [Finset.sum_range_succ, hL]
    omega

-- The negative powers `φ ^ (-1), φ ^ (-3), …, φ ^ (-(2n-1))` and `φ ^ (-2n)` sum to one.
private theorem sum_odd_neg (n : ℕ) :
    ∑ i ∈ Finset.range n, φ ^ (-(2 * (i : ℤ) + 1)) + φ ^ (-(2 * (n : ℤ))) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := pow_add_prev (-(2 * (n : ℤ) + 1))
    rw [show -(2 * (n : ℤ) + 1) - 1 = -(2 * ((n + 1 : ℕ) : ℤ)) by push_cast; ring,
      show -(2 * (n : ℤ) + 1) + 1 = -(2 * (n : ℤ)) by ring] at h
    linarith

-- `1 + ∑_{k ≤ m} F_{2k} = F_{2m+1}`.
private theorem sum_fib_even (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), Nat.fib (2 * k) + 1 = Nat.fib (2 * m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, Nat.fib_add_two,
      show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.fib_add_one (by omega)]
    rw [show 2 * m + 1 - 1 = 2 * m by omega] at *
    omega

-- `1 + ∑_{k < n} F_{2k+3} = F_{2n+2}`.
private theorem sum_fib_odd (n : ℕ) :
    ∑ k ∈ Finset.range n, Nat.fib (2 * k + 3) + 1 = Nat.fib (2 * n + 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hf := Nat.fib_add_two (n := 2 * n + 2)
    rw [show 2 * n + 2 + 1 = 2 * n + 3 by ring] at hf
    rw [Finset.sum_range_succ, show 2 * (n + 1) + 2 = 2 * n + 2 + 2 by ring, hf]
    omega

end basePhi_lucas_border_codes

open basePhi_lucas_border_codes in
/-- **Base phi expansion of a Lucas number of odd index.** For every natural number $n$, the set
$\{2j : -n \le j \le n\}$ of the even positions from $-2n$ to $2n$ is a base phi expansion (a set
of positions of the digits $1$) of the Lucas number $L_{2n+1}$; that is,
$L_{2n+1} = \sum_{j=-n}^{n} \varphi^{2j}$, where $\varphi$ is the golden ratio. -/
public theorem isBasePhiExpansion_lucasNumber_two_mul_add_one (n : ℕ) :
    IsBasePhiExpansion (lucasNumber (2 * n + 1))
      (insert 0 ((Finset.range n).image (fun i : ℕ => 2 * (i : ℤ) + 2) ∪
        (Finset.range n).image (fun i : ℕ => -(2 * (i : ℤ) + 2)))) := by
  refine ⟨?_, ?_⟩
  · apply isBergmanExpansion_iff.mpr
    intro i hi hj
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hi hj
    rcases hi with rfl | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;>
      rcases hj with h | ⟨b, -, h⟩ | ⟨b, -, h⟩ <;> omega
  · have h0 : (0 : ℤ) ∉ (Finset.range n).image (fun i : ℕ => 2 * (i : ℤ) + 2) ∪
        (Finset.range n).image (fun i : ℕ => -(2 * (i : ℤ) + 2)) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or, not_exists,
        not_and]
      exact ⟨fun a _ => by omega, fun a _ => by omega⟩
    have hdisj : Disjoint ((Finset.range n).image (fun i : ℕ => 2 * (i : ℤ) + 2))
        ((Finset.range n).image (fun i : ℕ => -(2 * (i : ℤ) + 2))) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_range]
      rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
      omega
    rw [basePhiValue_eq_sum, Finset.sum_insert h0, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => by omega),
      Finset.sum_image (fun a _ b _ h => by omega), ← Finset.sum_add_distrib,
      ← sum_lucas_even, Nat.cast_add, Nat.cast_sum, Nat.cast_one, zpow_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show 2 * i + 2 = 2 * (i + 1) by ring, ← BasePhiLucasPowers.pair_value (i + 1)]
    push_cast
    ring_nf

open basePhi_lucas_border_codes in
/-- **Base phi expansion of a Lucas number of odd index plus one.** For every natural number $n$,
the set $\{2n + 1\} \cup \{-1, -3, \dots, -(2n - 1)\} \cup \{-2n - 2\}$ is a base phi expansion (a
set of positions of the digits $1$) of $L_{2n+1} + 1$, where $L_k$ is the $k$-th Lucas number;
that is, $L_{2n+1} + 1 = \varphi^{2n+1} + \sum_{j=1}^{n} \varphi^{1-2j} + \varphi^{-2n-2}$, where
$\varphi$ is the golden ratio. -/
public theorem isBasePhiExpansion_lucasNumber_two_mul_add_one_add_one (n : ℕ) :
    IsBasePhiExpansion (lucasNumber (2 * n + 1) + 1)
      (insert (2 * (n : ℤ) + 1) (insert (-(2 * (n : ℤ) + 2))
        ((Finset.range n).image (fun i : ℕ => -(2 * (i : ℤ) + 1))))) := by
  refine ⟨?_, ?_⟩
  · apply isBergmanExpansion_iff.mpr
    intro i hi hj
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hi hj
    rcases hi with rfl | rfl | ⟨a, ha, rfl⟩ <;>
      rcases hj with h | h | ⟨b, hb, h⟩ <;> omega
  · have h₁ : -(2 * (n : ℤ) + 2) ∉ (Finset.range n).image (fun i : ℕ => -(2 * (i : ℤ) + 1)) := by
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
      exact fun a _ => by omega
    have h₂ : 2 * (n : ℤ) + 1 ∉ insert (-(2 * (n : ℤ) + 2))
        ((Finset.range n).image (fun i : ℕ => -(2 * (i : ℤ) + 1))) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists,
        not_and]
      exact ⟨by omega, fun a _ => by omega⟩
    have h₃ := BasePhiRepresentations.pow_add_prev (-(2 * (n : ℤ) + 1))
    rw [show -(2 * (n : ℤ) + 1) - 1 = -(2 * (n : ℤ) + 2) by ring,
      show -(2 * (n : ℤ) + 1) + 1 = -(2 * (n : ℤ)) by ring] at h₃
    rw [basePhiValue_eq_sum, Finset.sum_insert h₂, Finset.sum_insert h₁,
      Finset.sum_image (fun a _ b _ h => by omega), Nat.cast_add, Nat.cast_one,
      ← odd_value]
    linarith [sum_odd_neg n]

open basePhi_lucas_border_codes in
/-- **Border words and codes of Lucas numbers.** Let $n \ge 1$, and write $F_k$ for the Fibonacci
numbers and $L_k$ for the Lucas numbers. Let $S_1, S_2, S_3, S_4$ be base phi expansions (sets
of positions of the digits $1$) of $L_{2n}$, $L_{2n+1}$, $L_{2n+1} + 1$ and $L_{2n+2} - 1$
respectively, and let $S_k^-$ be the set of negative positions in $S_k$. Then
$S_1^- = \{-2n\}$, $S_2^- = \{-2j : 1 \le j \le n\}$,
$S_3^- = \{-2n-2\} \cup \{1 - 2j : 1 \le j \le n\}$ and $S_4^- = \{-2n-2\}$; that is, the
negative parts $\beta^-$ of these numbers are the words $0^{2n-2}01$, $(01)^n$, $(10)^n 01$ and
$0^{2n}01$. Moreover $\sum_{i \in S_1^-} F_{i+2n} = 0$,
$\sum_{i \in S_2^-} F_{i+2n} = F_{2n-1} - 1$, $\sum_{i \in S_3^-} F_{i+2n+2} = F_{2n+2} - 1$
and $\sum_{i \in S_4^-} F_{i+2n+2} = 0$.

In the paper's notation, with $\gamma^-(N)$ the word $\beta^-(N)$ with its final $01$ removed,
this says $\gamma^-(L_{2n}) = 0^{2n-2}$, $\gamma^-(L_{2n+1}) = (01)^{n-1}$,
$\gamma^-(L_{2n+1}+1) = (10)^n$ and $\gamma^-(L_{2n+2}-1) = 0^{2n}$, and that the codes $C(N)$
of the words $\gamma^-(N)$, which equal $\sum_{i \in \beta^-(N)} F_{i+2j}$ when $\beta^-(N)$
has length $2j$, are $C(L_{2n}) = 0$, $C(L_{2n+1}) = F_{2n-1} - 1$,
$C(L_{2n+1}+1) = F_{2n+2} - 1$ and $C(L_{2n+2}-1) = 0$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Lemma 10 (`integers-2024-A24-lem-10`). -/
public theorem basePhi_lucas_border_codes (n : ℕ) (hn : 1 ≤ n) (S₁ S₂ S₃ S₄ : Finset ℤ)
    (h₁ : IsBasePhiExpansion (lucasNumber (2 * n)) S₁)
    (h₂ : IsBasePhiExpansion (lucasNumber (2 * n + 1)) S₂)
    (h₃ : IsBasePhiExpansion (lucasNumber (2 * n + 1) + 1) S₃)
    (h₄ : IsBasePhiExpansion (lucasNumber (2 * n + 2) - 1) S₄) :
    S₁.filter (· < 0) = {-(2 * n : ℤ)} ∧
    S₂.filter (· < 0) = (Finset.Icc 1 n).image (fun j : ℕ => -(2 * j : ℤ)) ∧
    S₃.filter (· < 0) =
      insert (-(2 * n + 2 : ℤ)) ((Finset.Icc 1 n).image (fun j : ℕ => 1 - (2 * j : ℤ))) ∧
    S₄.filter (· < 0) = {-(2 * n + 2 : ℤ)} ∧
    ∑ i ∈ S₁.filter (· < 0), Nat.fib (i + 2 * n).toNat = 0 ∧
    ∑ i ∈ S₂.filter (· < 0), Nat.fib (i + 2 * n).toNat = Nat.fib (2 * n - 1) - 1 ∧
    ∑ i ∈ S₃.filter (· < 0), Nat.fib (i + 2 * n + 2).toNat = Nat.fib (2 * n + 2) - 1 ∧
    ∑ i ∈ S₄.filter (· < 0), Nat.fib (i + 2 * n + 2).toNat = 0 := by
  have hS₁ := (IsBasePhiExpansion.iff_eq_of_bergman_value (pair_expansion n hn).1
    (pair_expansion n hn).2).mp h₁
  have e₂ := isBasePhiExpansion_lucasNumber_two_mul_add_one n
  have hS₂ := (IsBasePhiExpansion.iff_eq_of_bergman_value e₂.1 e₂.2).mp h₂
  have e₃ := isBasePhiExpansion_lucasNumber_two_mul_add_one_add_one n
  have hS₃ := (IsBasePhiExpansion.iff_eq_of_bergman_value e₃.1 e₃.2).mp h₃
  have h₄' : IsBasePhiExpansion (lucasNumber (2 * (n + 1)) - 1) S₄ := h₄
  have hS₄ := (basePhi_trident_splitting (n + 1) (by omega) S₄ _ _ h₄'
    (pair_expansion (n + 1) (by omega)) (pair_zero_expansion (n + 1) (by omega))).1
  have f₁ : S₁.filter (· < 0) = {-(2 * n : ℤ)} := by
    subst hS₁
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    omega
  have f₂ : S₂.filter (· < 0) = (Finset.Icc 1 n).image (fun j : ℕ => -(2 * j : ℤ)) := by
    subst hS₂
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, hlt⟩
      · omega
      · omega
      · exact ⟨a + 1, by omega, by push_cast; ring⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Or.inr (Or.inr ⟨j - 1, by omega, by omega⟩), by omega⟩
  have f₃ : S₃.filter (· < 0) =
      insert (-(2 * n + 2 : ℤ)) ((Finset.Icc 1 n).image (fun j : ℕ => 1 - (2 * j : ℤ))) := by
    subst hS₃
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
      Finset.mem_Icc]
    constructor
    · rintro ⟨rfl | rfl | ⟨a, ha, rfl⟩, hlt⟩
      · omega
      · exact Or.inl rfl
      · exact Or.inr ⟨a + 1, by omega, by push_cast; ring⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨Or.inr (Or.inl rfl), by omega⟩
      · exact ⟨Or.inr (Or.inr ⟨j - 1, by omega, by omega⟩), by omega⟩
  have f₄ : S₄.filter (· < 0) = {-(2 * n + 2 : ℤ)} := by
    rw [hS₄]
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    push_cast
    omega
  refine ⟨f₁, f₂, f₃, f₄, ?_, ?_, ?_, ?_⟩
  · simp [f₁]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [f₂, Finset.sum_image (fun a _ b _ h => by omega),
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega, ← sum_fib_even m, Nat.add_sub_cancel]
    refine Finset.sum_nbij' (fun j => m + 1 - j) (fun k => m + 1 - k) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      congr 1
      omega
  · have hnot : -(2 * (n : ℤ) + 2) ∉ (Finset.Icc 1 n).image (fun j : ℕ => 1 - (2 * j : ℤ)) := by
      simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
      exact fun a _ => by omega
    rw [f₃, Finset.sum_insert hnot, Finset.sum_image (fun a _ b _ h => by omega),
      ← sum_fib_odd n, Nat.add_sub_cancel,
      show (-(2 * (n : ℤ) + 2) + 2 * n + 2).toNat = 0 by omega, Nat.fib_zero, zero_add]
    refine Finset.sum_nbij' (fun j => n - j) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      congr 1
      omega
  · simp [f₄]

end MetaMathlibExt
