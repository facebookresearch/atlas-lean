/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.BasePhiRepresentations
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.Digits.BasePhiConjugate
import MathlibExt.NumberTheory.Digits.BasePhiLucasPowers
import MathlibExt.NumberTheory.Digits.BasePhiRepresentationsBergmanLowestPositionLucasInterval
import MathlibExt.NumberTheory.Digits.BergmanLucasEvenAdd

/-!
# Recursive structure of base phi expansions on Lucas intervals

We prove `basePhi_recursive_structure_lucas_intervals`: for `n ≥ 1`, the base phi expansion of
`M + L_{2n}` for `M ∈ Λ_{2n-1}`, of `M + L_{2n+1}` for `M ∈ Λ_{2n-2}`, `Λ_{2n-1}` or `Λ_{2n}`,
and of `M + L_{2n+2}` for `M ∈ Λ_{2n-1}` or `Λ_{2n}` is obtained from the base phi expansion of
`M` by removing digits where required and adding a few digits at its two ends.

The cases `M + L_{2n+2}` follow from the Bergman expansion of `L_{2n+2} + k` for
`k ≤ L_{2n+1}`. In the other cases the lowest digit of the expansion of `M` is located by the
Lucas interval of `M`, and comparing `M` with powers of the golden ratio bounds its digits from
above (and locates its highest digit when `M ∈ Λ_{2n-1}` or `M ∈ Λ_{2n}`). For `M ∈ Λ_{2n-1}`,
whose lowest digit is at position `-2n`, the conjugate sum of the expansion excludes a digit at
position `2 - 2n`. The stated set is then a Bergman expansion whose value is `M` plus the Lucas
number, so it is the expansion of the sum by uniqueness.

## References

* F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24 (2024), Article A24
  (arXiv:2305.08349), Theorem 3.
-/

open scoped goldenRatio

namespace MetaMathlibExt

namespace basePhi_recursive_structure_lucas_intervals

private lemma lucasNumber_pos (k : ℕ) : 0 < lucasNumber k := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih1 ih2 =>
    rw [show lucasNumber (k + 2) = lucasNumber (k + 1) + lucasNumber k from rfl]
    omega

private lemma inv_eq : φ⁻¹ = φ - 1 := by
  rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
  ring

private lemma pow_add_one (e : ℤ) : φ ^ (e + 1) = φ ^ e * φ :=
  zpow_add_one₀ Real.goldenRatio_ne_zero e

private lemma pow_sub_one (e : ℤ) : φ ^ (e - 1) = φ ^ e * (φ - 1) := by
  rw [zpow_sub_one₀ Real.goldenRatio_ne_zero, inv_eq]

private lemma pow_add_two (e : ℤ) : φ ^ (e + 2) = φ ^ e * (φ + 1) := by
  rw [show e + 2 = e + 1 + 1 by ring, pow_add_one, pow_add_one]
  linear_combination φ ^ e * Real.goldenRatio_sq

private lemma pow_sub_two (e : ℤ) : φ ^ (e - 2) = φ ^ e * (2 - φ) := by
  rw [show e - 2 = e - 1 - 1 by ring, pow_sub_one, pow_sub_one]
  linear_combination φ ^ e * Real.goldenRatio_sq

private lemma succ_notMem {T : Finset ℤ} (hT : IsBergmanExpansion T) {i j : ℤ} (hi : i ∈ T)
    (h : j = i + 1) : j ∉ T :=
  h ▸ hT i hi

private lemma pred_notMem {T : Finset ℤ} (hT : IsBergmanExpansion T) {i j : ℤ} (hj : j ∈ T)
    (h : j = i + 1) : i ∉ T :=
  fun hi => hT i hi (h ▸ hj)

-- Every position of an expansion of value below `φ ^ a` is below `a`.
private lemma lt_of_value_lt {T : Finset ℤ} {x : ℝ} (hv : basePhiValue T = x) {a : ℤ}
    (h : x < φ ^ a) : ∀ i ∈ T, i < a := fun _ hi =>
  (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mp
    ((BasePhiRepresentations.value_pow_le_of_mem hi).trans_lt (hv.trans_lt h))

-- The highest digit of a Bergman expansion with value in `(φ ^ a, φ ^ (a + 1))` is at `a`.
private lemma top_eq {T : Finset ℤ} (hT : IsBergmanExpansion T) {x : ℝ}
    (hv : basePhiValue T = x) {a : ℤ} (hlo : φ ^ a < x) (hhi : x < φ ^ (a + 1)) :
    a ∈ T ∧ ∀ i ∈ T, i ≤ a := by
  have hle : ∀ i ∈ T, i ≤ a := fun i hi => by
    have := lt_of_value_lt hv hhi i hi
    omega
  refine ⟨?_, hle⟩
  by_contra ha
  have := BasePhiRepresentations.bergman_value_lt hT (k := a)
    fun i hi => lt_of_le_of_ne (hle i hi) fun h => ha (h ▸ hi)
  linarith

-- A nonempty expansion whose least elements are all at `-c` has its lowest digit at `-c`.
private lemma least_eq {T : Finset ℤ} {M : ℕ} (hv : basePhiValue T = M) (hM : 1 ≤ M) {c : ℤ}
    (h : ∀ R, IsLeast (T : Set ℤ) R → -R = c) : -c ∈ T ∧ ∀ i ∈ T, -c ≤ i := by
  have hne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [basePhiValue_empty] at hv
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  rw [← h _ (T.isLeast_min' hne), neg_neg]
  exact ⟨T.min'_mem hne, fun i hi => T.min'_le i hi⟩

-- A Bergman expansion of `M` with lowest digit at an even position `m` and a digit at `m + 2`
-- has `φ ^ (-m) < M`, by its conjugate sum.
private lemma pow_lt_of_mem_add_two {T : Finset ℤ} (hT : IsBergmanExpansion T) {M : ℕ}
    (hv : basePhiValue T = M) {m : ℤ} (hme : Even m) (hm : m ∈ T) (hmin : ∀ i ∈ T, m ≤ i)
    (h2 : m + 2 ∈ T) : φ ^ (-m) < M := by
  have hU : IsBergmanExpansion (T.erase m) := fun i hi hj =>
    hT i (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj)
  have h2U : m + 2 ∈ T.erase m := Finset.mem_erase.mpr ⟨by omega, h2⟩
  have hUmin : ∀ i ∈ T.erase m, m + 2 ≤ i := by
    intro i hi
    obtain ⟨hne, hiT⟩ := Finset.mem_erase.mp hi
    have h1 := hmin i hiT
    have h3 : i ≠ m + 1 := by
      rintro rfl
      exact hT m hm hiT
    omega
  have hgt := BasePhiConjugate.conj_factor_gt hU h2U hUmin
  have hsum := BasePhiConjugate.conj_sum_eq hv
  rw [← Finset.add_sum_erase T _ hm] at hsum
  have hfac : ∑ i ∈ T.erase m, ψ ^ i =
      ψ ^ (m + 2) * ∑ i ∈ T.erase m, ψ ^ (i - (m + 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← zpow_add₀ Real.goldenConj_ne_zero]
    congr 1
    ring
  have he1 : ψ ^ m = φ ^ (-m) := BasePhiConjugate.even_pow_eq hme
  have he2 : ψ ^ (m + 2) = φ ^ (-(m + 2)) := BasePhiConjugate.even_pow_eq
    (by obtain ⟨r, hr⟩ := hme; exact ⟨r + 1, by omega⟩)
  have hpos : 0 < ψ ^ (m + 2) * ∑ i ∈ T.erase m, ψ ^ (i - (m + 2)) := by
    rw [he2]
    exact mul_pos (zpow_pos Real.goldenRatio_pos _) (by linarith [Real.goldenConj_neg])
  linarith

end basePhi_recursive_structure_lucas_intervals

open basePhi_recursive_structure_lucas_intervals in
/-- **Recursive structure of base phi expansions on Lucas intervals.** Let $n \ge 1$, let $L_k$ be
the Lucas numbers, and for $j \ge 0$ let $\Lambda_{2j}$ be the set of natural numbers in
$[L_{2j}, L_{2j+1}]$ and $\Lambda_{2j+1}$ the set of natural numbers in
$[L_{2j+1} + 1, L_{2j+2} - 1]$. Let $T$ be a base phi expansion of a natural number $M$ and $S$ a
base phi expansion of a natural number $N$, both given as sets of positions of digits $1$. Then:
(A)(a) if $M \in \Lambda_{2n-1}$ and $N = M + L_{2n}$, then $2n-1 \in T$, $2n-2 \notin T$,
$1-2n \notin T$, $-2n \in T$ and $S = (T \setminus \{2n-1, -2n\}) \cup \{2n+1, 1-2n, -2n-2\}$;
(A)(b) if $M \in \Lambda_{2n-2}$ and $N = M + L_{2n+1}$, then $3-2n \notin T$, $2-2n \in T$ and
$S = (T \setminus \{2-2n\}) \cup \{2n+1, 1-2n, -2n-2\}$;
(A)(c) if $M \in \Lambda_{2n-1}$ and $N = M + L_{2n+1}$, then $2n-1 \in T$, $1-2n \notin T$,
$-2n \in T$ and $S = (T \setminus \{-2n\}) \cup \{2n+1, -2n-2\}$;
(B)(a) if $M \in \Lambda_{2n}$ and $N = M + L_{2n+1}$, then $2n \in T$, $2n-1 \notin T$,
$1-2n \notin T$, $-2n \in T$ and $S = (T \setminus \{2n, -2n\}) \cup \{2n+2, -2n-2\}$;
(B)(b) if $M \in \Lambda_{2n-1}$ and $N = M + L_{2n+2}$, then $S = T \cup \{2n+2, -2n-2\}$;
(B)(c) if $M \in \Lambda_{2n}$ and $N = M + L_{2n+2}$, then $S = T \cup \{2n+2, -2n-2\}$.

In the paper's word notation, where $\beta(M)$ is the expansion of $M$ written as a word of digits
(with $\cdot$ between positions $0$ and $-1$) and $(10)^{-1}$, $(01)^{-1}$ cancel a leading $10$
and a trailing $01$, (A)(a) is
$\beta(M + L_{2n}) = 1000\,(10)^{-1}\,\beta(M)\,(01)^{-1}\,1001$ and (B)(b) is
$\beta(M + L_{2n+2}) = 100\,\beta(M)\,01$; the digit conditions on $T$ make the cancellations
$(10)^{-1}$ and $(01)^{-1}$ valid. In (B)(c) the source writes $\beta(N - L_{2n+1})$ for
$N \in \Lambda_{2n} + L_{2n+2}$; the shift $L_{2n+2}$ is used here, since as printed $n = 1$ and
$N = 10$ give $10\,\beta(6)\,01 = 101010 \cdot 000101$, which is not $\beta(10) = 10100 \cdot 0101$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Theorem 3 (`integers-2024-A24-thm-3`). -/
public theorem basePhi_recursive_structure_lucas_intervals (n : ℕ) (hn : 1 ≤ n)
    (M : ℕ) (T S : Finset ℤ) (hT : IsBasePhiExpansion M T) :
    (M ∈ Finset.Icc (lucasNumber (2 * n - 1) + 1) (lucasNumber (2 * n) - 1) →
      IsBasePhiExpansion (M + lucasNumber (2 * n)) S →
        (2 * n - 1 : ℤ) ∈ T ∧ (2 * n - 2 : ℤ) ∉ T ∧ (1 - 2 * n : ℤ) ∉ T ∧ -(2 * n : ℤ) ∈ T ∧
          S = insert (2 * n + 1 : ℤ) (insert (1 - 2 * n : ℤ) (insert (-2 * n - 2 : ℤ)
            ((T.erase (2 * n - 1 : ℤ)).erase (-(2 * n : ℤ)))))) ∧
    (M ∈ Finset.Icc (lucasNumber (2 * n - 2)) (lucasNumber (2 * n - 1)) →
      IsBasePhiExpansion (M + lucasNumber (2 * n + 1)) S →
        (3 - 2 * n : ℤ) ∉ T ∧ (2 - 2 * n : ℤ) ∈ T ∧
          S = insert (2 * n + 1 : ℤ) (insert (1 - 2 * n : ℤ) (insert (-2 * n - 2 : ℤ)
            (T.erase (2 - 2 * n : ℤ))))) ∧
    (M ∈ Finset.Icc (lucasNumber (2 * n - 1) + 1) (lucasNumber (2 * n) - 1) →
      IsBasePhiExpansion (M + lucasNumber (2 * n + 1)) S →
        (2 * n - 1 : ℤ) ∈ T ∧ (1 - 2 * n : ℤ) ∉ T ∧ -(2 * n : ℤ) ∈ T ∧
          S = insert (2 * n + 1 : ℤ) (insert (-2 * n - 2 : ℤ) (T.erase (-(2 * n : ℤ))))) ∧
    (M ∈ Finset.Icc (lucasNumber (2 * n)) (lucasNumber (2 * n + 1)) →
      IsBasePhiExpansion (M + lucasNumber (2 * n + 1)) S →
        (2 * n : ℤ) ∈ T ∧ (2 * n - 1 : ℤ) ∉ T ∧ (1 - 2 * n : ℤ) ∉ T ∧ -(2 * n : ℤ) ∈ T ∧
          S = insert (2 * n + 2 : ℤ) (insert (-2 * n - 2 : ℤ)
            ((T.erase (2 * n : ℤ)).erase (-(2 * n : ℤ))))) ∧
    (M ∈ Finset.Icc (lucasNumber (2 * n - 1) + 1) (lucasNumber (2 * n) - 1) →
      IsBasePhiExpansion (M + lucasNumber (2 * n + 2)) S →
        S = insert (2 * n + 2 : ℤ) (insert (-2 * n - 2 : ℤ) T)) ∧
    (M ∈ Finset.Icc (lucasNumber (2 * n)) (lucasNumber (2 * n + 1)) →
      IsBasePhiExpansion (M + lucasNumber (2 * n + 2)) S →
        S = insert (2 * n + 2 : ℤ) (insert (-2 * n - 2 : ℤ) T)) := by
  obtain ⟨hB, hv⟩ := hT
  have hnZ : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hrec (k : ℕ) : lucasNumber (k + 2) = lucasNumber (k + 1) + lucasNumber k := rfl
  -- Golden-ratio powers at the positions involved, in terms of `φ ^ (±2n)`.
  have hA1 := pow_add_one (2 * (n : ℤ))
  have hAm1 := pow_sub_one (2 * (n : ℤ))
  have hA2 := pow_add_two (2 * (n : ℤ))
  have hB1 : φ ^ (1 - 2 * (n : ℤ)) = φ ^ (-(2 * (n : ℤ))) * φ := by
    rw [← pow_add_one]
    ring_nf
  have hB2 : φ ^ (2 - 2 * (n : ℤ)) = φ ^ (-(2 * (n : ℤ))) * (φ + 1) := by
    rw [← pow_add_two]
    ring_nf
  have hBm2 : φ ^ (-2 * (n : ℤ) - 2) = φ ^ (-(2 * (n : ℤ))) * (2 - φ) := by
    rw [← pow_sub_two]
    ring_nf
  -- The Lucas numbers `L_{2n}` and `L_{2n+1}` as real numbers.
  have hL0 := BasePhiLucasPowers.pair_value n
  have hL1 : φ ^ (2 * (n : ℤ)) * φ + φ ^ (-(2 * (n : ℤ))) * (1 - φ) =
      (lucasNumber (2 * n + 1) : ℝ) := by
    have h := BasePhiLucasPowers.pair_value (n + 1)
    have hr : (lucasNumber (2 * n + 2) : ℝ) = lucasNumber (2 * n + 1) + lucasNumber (2 * n) := by
      exact_mod_cast hrec (2 * n)
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, hr] at h
    rw [show 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 by push_cast; ring,
      show -(2 * (n : ℤ) + 2) = -(2 * (n : ℤ)) - 2 by ring, pow_add_two, pow_sub_two] at h
    linear_combination h - hL0
  -- The digits of `T` at its two ends when `M ∈ Λ_{2n-1}`.
  have hodd : M ∈ Finset.Icc (lucasNumber (2 * n - 1) + 1) (lucasNumber (2 * n) - 1) →
      (2 * n - 1 : ℤ) ∈ T ∧ (∀ i ∈ T, i ≤ 2 * n - 1) ∧ -(2 * n : ℤ) ∈ T ∧
        (∀ i ∈ T, -(2 * n : ℤ) ≤ i) ∧ (2 - 2 * n : ℤ) ∉ T := by
    intro hM
    obtain ⟨hM1, hM2⟩ := Finset.mem_Icc.mp hM
    have hpos := lucasNumber_pos (2 * n)
    have hMr1 : (lucasNumber (2 * n - 1) : ℝ) + 1 ≤ M := by exact_mod_cast hM1
    have hMr2 : (M : ℝ) + 1 ≤ lucasNumber (2 * n) := by exact_mod_cast (by omega : M + 1 ≤ _)
    have hlo : φ ^ (2 * (n : ℤ) - 1) < M := by
      have h := BasePhiLucasPowers.lucas_odd_add_one_gt (n - 1)
      rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega,
        show ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 by omega] at h
      linarith
    have hhi : (M : ℝ) < φ ^ (2 * (n : ℤ)) := by
      have h := BasePhiLucasPowers.lucas_even_sub_one_lt (n - 1)
      rw [show 2 * (n - 1) + 2 = 2 * n by omega,
        show ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) by push_cast; ring] at h
      linarith
    obtain ⟨htop, hle⟩ := top_eq hB hv hlo (by rwa [sub_add_cancel])
    obtain ⟨hbot, hge⟩ := least_eq hv (by omega) (c := 2 * (n : ℤ)) fun R hR => by
      have := (bergman_lowest_position_lucasInterval M (n - 1) hB hv hR).2 (by
        rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega, show 2 * (n - 1) + 2 = 2 * n by omega]
        exact Set.mem_Icc.mpr ⟨hM1, hM2⟩)
      omega
    refine ⟨htop, hle, hbot, hge, fun h2 => ?_⟩
    have := pow_lt_of_mem_add_two hB hv (m := -(2 * (n : ℤ))) ⟨-(n : ℤ), by ring⟩ hbot hge
      (by rwa [show -(2 * (n : ℤ)) + 2 = 2 - 2 * n by ring])
    rw [neg_neg] at this
    linarith
  rw [basePhiValue_eq_sum] at hv
  refine ⟨fun hM hS => ?_, fun hM hS => ?_, fun hM hS => ?_, fun hM hS => ?_, fun hM hS => ?_,
    fun hM hS => ?_⟩
  · -- (A)(a)
    obtain ⟨htop, hle, hbot, hge, h2⟩ := hodd hM
    have h1 : (1 - 2 * n : ℤ) ∉ T := succ_notMem hB hbot (by ring)
    have h3 : (2 * n - 2 : ℤ) ∉ T := pred_notMem hB htop (by ring)
    have hE : ∀ i, i ≠ -(2 * n : ℤ) → i ≠ 2 * n - 1 → i ∈ T →
        3 - 2 * (n : ℤ) ≤ i ∧ i ≤ 2 * n - 3 := by
      intro i hi1 hi2 hiT
      have := hle i hiT
      have := hge i hiT
      have : i ≠ 1 - 2 * n := fun h => h1 (h ▸ hiT)
      have : i ≠ 2 * n - 2 := fun h => h3 (h ▸ hiT)
      have : i ≠ 2 - 2 * n := fun h => h2 (h ▸ hiT)
      omega
    refine ⟨htop, h3, h1, hbot, (IsBasePhiExpansion.iff_eq_of_bergman_value ?_ ?_).mp hS⟩
    · intro i hi hj
      simp only [Finset.mem_insert, Finset.mem_erase] at hi hj
      rcases hi with hi | hi | hi | ⟨hi1, hi2, hiT⟩ <;>
        rcases hj with hj | hj | hj | ⟨hj1, hj2, hjT⟩
      all_goals first
        | omega
        | exact hB i hiT hjT
        | (have := hE i hi1 hi2 hiT; omega)
        | (have := hE (i + 1) hj1 hj2 hjT; omega)
    · have e1 := Finset.add_sum_erase T (fun i => φ ^ i) htop
      have e2 := Finset.add_sum_erase (T.erase (2 * n - 1 : ℤ)) (fun i => φ ^ i)
        (Finset.mem_erase.mpr ⟨by omega, hbot⟩)
      rw [basePhiValue_eq_sum, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert]
      · push_cast
        rw [hA1, hB1, hBm2]
        rw [hAm1] at e1
        linear_combination e1 + e2 + hv + hL0
      all_goals
        intro h
        simp only [Finset.mem_insert, Finset.mem_erase] at h
        first
          | (rcases h with h | h | ⟨h1, h2, h⟩ <;> first | omega | (have := hE _ h1 h2 h; omega))
          | (rcases h with h | ⟨h1, h2, h⟩ <;> first | omega | (have := hE _ h1 h2 h; omega))
          | (obtain ⟨h1, h2, h⟩ := h; have := hE _ h1 h2 h; omega)
  · -- (A)(b)
    obtain ⟨hM1, hM2⟩ := Finset.mem_Icc.mp hM
    have hpos := lucasNumber_pos (2 * n - 2)
    obtain ⟨hbot, hge⟩ := least_eq hv (by omega) (c := 2 * (n : ℤ) - 2) fun R hR => by
      have := (bergman_lowest_position_lucasInterval M (n - 1) hB hv hR).1 (by
        rw [show 2 * (n - 1) = 2 * n - 2 by omega, show 2 * n - 2 + 1 = 2 * n - 1 by omega]
        exact Set.mem_Icc.mpr ⟨hM1, hM2⟩)
      omega
    have hbot' : (2 - 2 * n : ℤ) ∈ T := by rwa [show (2 - 2 * (n : ℤ)) = -(2 * n - 2) by ring]
    have hlt : (M : ℝ) < φ ^ (2 * (n : ℤ) - 1) := by
      have h := BasePhiLucasPowers.lucas_odd_lt (n - 1)
      rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega,
        show ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 by omega] at h
      have : (M : ℝ) ≤ lucasNumber (2 * n - 1) := by exact_mod_cast hM2
      linarith
    have hle := lt_of_value_lt hv hlt
    have h3 : (3 - 2 * n : ℤ) ∉ T := succ_notMem hB hbot' (by ring)
    have hE : ∀ i, i ≠ (2 - 2 * n : ℤ) → i ∈ T → 4 - 2 * (n : ℤ) ≤ i ∧ i ≤ 2 * n - 2 := by
      intro i hi1 hiT
      have := hle i hiT
      have := hge i hiT
      have : i ≠ 3 - 2 * n := fun h => h3 (h ▸ hiT)
      omega
    refine ⟨h3, hbot', (IsBasePhiExpansion.iff_eq_of_bergman_value ?_ ?_).mp hS⟩
    · intro i hi hj
      simp only [Finset.mem_insert, Finset.mem_erase] at hi hj
      rcases hi with hi | hi | hi | ⟨hi1, hiT⟩ <;>
        rcases hj with hj | hj | hj | ⟨hj1, hjT⟩
      all_goals first
        | omega
        | exact hB i hiT hjT
        | (have := hE i hi1 hiT; omega)
        | (have := hE (i + 1) hj1 hjT; omega)
    · have e1 := Finset.add_sum_erase T (fun i => φ ^ i) hbot'
      rw [basePhiValue_eq_sum, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert]
      · push_cast
        rw [hA1, hB1, hBm2]
        rw [hB2] at e1
        linear_combination e1 + hv + hL1
      all_goals
        intro h
        simp only [Finset.mem_insert, Finset.mem_erase] at h
        first
          | (rcases h with h | h | ⟨h1, h⟩ <;> first | omega | (have := hE _ h1 h; omega))
          | (rcases h with h | ⟨h1, h⟩ <;> first | omega | (have := hE _ h1 h; omega))
          | (obtain ⟨h1, h⟩ := h; have := hE _ h1 h; omega)
  · -- (A)(c)
    obtain ⟨htop, hle, hbot, hge, h2⟩ := hodd hM
    have h1 : (1 - 2 * n : ℤ) ∉ T := succ_notMem hB hbot (by ring)
    have hE : ∀ i, i ≠ -(2 * n : ℤ) → i ∈ T → 3 - 2 * (n : ℤ) ≤ i ∧ i ≤ 2 * n - 1 := by
      intro i hi1 hiT
      have := hle i hiT
      have := hge i hiT
      have : i ≠ 1 - 2 * n := fun h => h1 (h ▸ hiT)
      have : i ≠ 2 - 2 * n := fun h => h2 (h ▸ hiT)
      omega
    refine ⟨htop, h1, hbot, (IsBasePhiExpansion.iff_eq_of_bergman_value ?_ ?_).mp hS⟩
    · intro i hi hj
      simp only [Finset.mem_insert, Finset.mem_erase] at hi hj
      rcases hi with hi | hi | ⟨hi1, hiT⟩ <;> rcases hj with hj | hj | ⟨hj1, hjT⟩
      all_goals first
        | omega
        | exact hB i hiT hjT
        | (have := hE i hi1 hiT; omega)
        | (have := hE (i + 1) hj1 hjT; omega)
    · have e1 := Finset.add_sum_erase T (fun i => φ ^ i) hbot
      rw [basePhiValue_eq_sum, Finset.sum_insert, Finset.sum_insert]
      · push_cast
        rw [hA1, hBm2]
        linear_combination e1 + hv + hL1
      · intro h
        obtain ⟨h1, h⟩ := Finset.mem_erase.mp h
        have := hE _ h1 h
        omega
      · intro h
        simp only [Finset.mem_insert, Finset.mem_erase] at h
        rcases h with h | ⟨h1, h⟩
        · omega
        · have := hE _ h1 h
          omega
  · -- (B)(a)
    obtain ⟨hM1, hM2⟩ := Finset.mem_Icc.mp hM
    have hpos := lucasNumber_pos (2 * n)
    have hlo : φ ^ (2 * (n : ℤ)) < M := by
      have h := BasePhiLucasPowers.lucas_even_gt n
      rw [show ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) by push_cast; ring] at h
      have : (lucasNumber (2 * n) : ℝ) ≤ M := by exact_mod_cast hM1
      linarith
    have hhi : (M : ℝ) < φ ^ (2 * (n : ℤ) + 1) := by
      have h := BasePhiLucasPowers.lucas_odd_lt n
      rw [show ((2 * n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 by push_cast; ring] at h
      have : (M : ℝ) ≤ lucasNumber (2 * n + 1) := by exact_mod_cast hM2
      linarith
    obtain ⟨htop, hle⟩ := top_eq hB hv hlo hhi
    obtain ⟨hbot, hge⟩ := least_eq hv (by omega) (c := 2 * (n : ℤ)) fun R hR => by
      have := (bergman_lowest_position_lucasInterval M n hB hv hR).1 (Set.mem_Icc.mpr ⟨hM1, hM2⟩)
      omega
    have h1 : (1 - 2 * n : ℤ) ∉ T := succ_notMem hB hbot (by ring)
    have h3 : (2 * n - 1 : ℤ) ∉ T := pred_notMem hB htop (by ring)
    have hE : ∀ i, i ≠ -(2 * n : ℤ) → i ≠ 2 * n → i ∈ T →
        2 - 2 * (n : ℤ) ≤ i ∧ i ≤ 2 * n - 2 := by
      intro i hi1 hi2 hiT
      have := hle i hiT
      have := hge i hiT
      have : i ≠ 1 - 2 * n := fun h => h1 (h ▸ hiT)
      have : i ≠ 2 * n - 1 := fun h => h3 (h ▸ hiT)
      omega
    refine ⟨htop, h3, h1, hbot, (IsBasePhiExpansion.iff_eq_of_bergman_value ?_ ?_).mp hS⟩
    · intro i hi hj
      simp only [Finset.mem_insert, Finset.mem_erase] at hi hj
      rcases hi with hi | hi | ⟨hi1, hi2, hiT⟩ <;> rcases hj with hj | hj | ⟨hj1, hj2, hjT⟩
      all_goals first
        | omega
        | exact hB i hiT hjT
        | (have := hE i hi1 hi2 hiT; omega)
        | (have := hE (i + 1) hj1 hj2 hjT; omega)
    · have e1 := Finset.add_sum_erase T (fun i => φ ^ i) htop
      have e2 := Finset.add_sum_erase (T.erase (2 * n : ℤ)) (fun i => φ ^ i)
        (Finset.mem_erase.mpr ⟨by omega, hbot⟩)
      rw [basePhiValue_eq_sum, Finset.sum_insert, Finset.sum_insert]
      · push_cast
        rw [hA2, hBm2]
        linear_combination e1 + e2 + hv + hL1
      · intro h
        simp only [Finset.mem_erase] at h
        obtain ⟨h1, h2, h⟩ := h
        have := hE _ h1 h2 h
        omega
      · intro h
        simp only [Finset.mem_insert, Finset.mem_erase] at h
        rcases h with h | ⟨h1, h2, h⟩
        · omega
        · have := hE _ h1 h2 h
          omega
  · -- (B)(b)
    obtain ⟨-, hM2⟩ := Finset.mem_Icc.mp hM
    have h := hrec (2 * n - 1)
    rw [show 2 * n - 1 + 2 = 2 * n + 1 by omega, show 2 * n - 1 + 1 = 2 * n by omega] at h
    have := (bergman_lucas_even_add (n + 1) M (by omega)
      (by rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; omega) hB hv hS.1
      (by rw [hS.2, show 2 * (n + 1) = 2 * n + 2 by ring]; congr 1; omega)).2.2
    rw [this, show 2 * ((n + 1 : ℕ) : ℤ) = 2 * n + 2 by push_cast; ring,
      show -(2 * (n : ℤ) + 2) = -2 * n - 2 by ring]
  · -- (B)(c)
    obtain ⟨-, hM2⟩ := Finset.mem_Icc.mp hM
    have := (bergman_lucas_even_add (n + 1) M (by omega)
      (by rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; exact hM2) hB hv hS.1
      (by rw [hS.2, show 2 * (n + 1) = 2 * n + 2 by ring]; congr 1; omega)).2.2
    rw [this, show 2 * ((n + 1 : ℕ) : ℤ) = 2 * n + 2 by push_cast; ring,
      show -(2 * (n : ℤ) + 2) = -2 * n - 2 by ring]

end MetaMathlibExt
