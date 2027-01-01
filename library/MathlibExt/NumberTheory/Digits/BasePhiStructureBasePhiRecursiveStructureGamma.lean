/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.BasePhiRepresentations
public import MathlibExt.NumberTheory.LucasSequence
import MathlibExt.NumberTheory.Digits.BasePhiRepresentationsBergmanLowestPositionLucasInterval
import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiRecursiveStructureLucasIntervals

/-!
# Recursive structure of the negative parts of base phi expansions

The base phi expansion of a natural number `N` is its expansion `N = ∑ dᵢ φ ^ i` with digits `0`
and `1` and no two adjacent digits `1`, given as the finite set of positions of its digits `1`.
`basePhi_recursive_structure_gamma` describes the negative part `{i ∈ S : i < 0}` of the
expansion `S` of a number `M + L_k` in a Lucas interval through the negative part of the
expansion of `M`: the paper's recursive structure theorem for the words `γ⁻(N)`.

## References

* F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24 (2024), Article A24
  (arXiv:2305.08349), Theorem 10.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Recursive structure of the negative parts of base phi expansions.** Let $n \ge 1$, let $L_k$
be the Lucas numbers, and for $j \ge 0$ let $\Lambda_{2j}$ be the set of natural numbers in
$[L_{2j}, L_{2j+1}]$ and $\Lambda_{2j+1}$ the set of natural numbers in
$[L_{2j+1} + 1, L_{2j+2} - 1]$. Let $T$ be a base phi expansion of a natural number $M$ and $S$ a
base phi expansion of a natural number $N$, both given as sets of positions of digits $1$. Write
$S^- = \{i \in S : i < 0\}$ and, for an integer $a$, $T_a = \{i \in T : a \le i < 0\}$. Then:
(A)(a) if $M \in \Lambda_{2n-1}$ and $N = M + L_{2n}$, then $S^- = T_{2-2n} \cup \{1-2n, -2n-2\}$;
(A)(b) if $M \in \Lambda_{2n-2}$ and $N = M + L_{2n+1}$, then $S^- = T_{4-2n} \cup \{1-2n, -2n-2\}$;
(A)(c) if $M \in \Lambda_{2n-1}$ and $N = M + L_{2n+1}$, then $S^- = T_{2-2n} \cup \{-2n-2\}$;
(B)(a) if $M \in \Lambda_{2n}$ and $N = M + L_{2n+1}$, then $S^- = T_{2-2n} \cup \{-2n-2\}$;
(B)(b) if $M \in \Lambda_{2n-1}$ and $N = M + L_{2n+2}$, then $S^- = T_{2-2n} \cup \{-2n, -2n-2\}$;
(B)(c) if $M \in \Lambda_{2n}$ and $N = M + L_{2n+2}$, then $S^- = T_{2-2n} \cup \{-2n, -2n-2\}$.

These are the paper's identities for the words $\gamma^-(N)$, the negative part of the expansion of
$N$ with its final digits $01$ removed; for example (A)(a) is
$\gamma^-(M + L_{2n}) = \gamma^-(M)\,10$. In (B)(c) the source writes $\gamma^-(N - L_{2n+1})$ for
$N \in \Lambda_{2n} + L_{2n+2}$; the shift $L_{2n+2}$ is used here, since as printed $n = 1$ and
$N = 10$ give $\gamma^-(6)\,01 = 0001$ while $\gamma^-(10) = 01$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Theorem 10 (`integers-2024-A24-thm-10`). -/
public theorem basePhi_recursive_structure_gamma (n : ℕ) (hn : 1 ≤ n)
    (M : ℕ) (T S : Finset ℤ) (hT : IsBasePhiExpansion M T) :
    (M ∈ Finset.Icc (lucasNumber (2 * n - 1) + 1) (lucasNumber (2 * n) - 1) →
      IsBasePhiExpansion (M + lucasNumber (2 * n)) S →
        S.filter (· < 0) = insert (1 - 2 * n : ℤ) (insert (-2 * n - 2 : ℤ)
          (T.filter (fun i => (2 - 2 * n : ℤ) ≤ i ∧ i < 0)))) ∧
    (M ∈ Finset.Icc (lucasNumber (2 * n - 2)) (lucasNumber (2 * n - 1)) →
      IsBasePhiExpansion (M + lucasNumber (2 * n + 1)) S →
        S.filter (· < 0) = insert (1 - 2 * n : ℤ) (insert (-2 * n - 2 : ℤ)
          (T.filter (fun i => (4 - 2 * n : ℤ) ≤ i ∧ i < 0)))) ∧
    (M ∈ Finset.Icc (lucasNumber (2 * n - 1) + 1) (lucasNumber (2 * n) - 1) →
      IsBasePhiExpansion (M + lucasNumber (2 * n + 1)) S →
        S.filter (· < 0) = insert (-2 * n - 2 : ℤ) (T.filter (fun i => (2 - 2 * n : ℤ) ≤ i ∧ i < 0))) ∧
    (M ∈ Finset.Icc (lucasNumber (2 * n)) (lucasNumber (2 * n + 1)) →
      IsBasePhiExpansion (M + lucasNumber (2 * n + 1)) S →
        S.filter (· < 0) = insert (-2 * n - 2 : ℤ) (T.filter (fun i => (2 - 2 * n : ℤ) ≤ i ∧ i < 0))) ∧
    (M ∈ Finset.Icc (lucasNumber (2 * n - 1) + 1) (lucasNumber (2 * n) - 1) →
      IsBasePhiExpansion (M + lucasNumber (2 * n + 2)) S →
        S.filter (· < 0) = insert (-(2 * n : ℤ)) (insert (-2 * n - 2 : ℤ)
          (T.filter (fun i => (2 - 2 * n : ℤ) ≤ i ∧ i < 0)))) ∧
    (M ∈ Finset.Icc (lucasNumber (2 * n)) (lucasNumber (2 * n + 1)) →
      IsBasePhiExpansion (M + lucasNumber (2 * n + 2)) S →
        S.filter (· < 0) = insert (-(2 * n : ℤ)) (insert (-2 * n - 2 : ℤ)
          (T.filter (fun i => (2 - 2 * n : ℤ) ≤ i ∧ i < 0)))) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have e2 : 2 * (k + 1) - 2 = 2 * k := by omega
  have e3 : 2 * (k + 1) = 2 * k + 2 := by omega
  -- An expansion of a positive number is nonempty.
  have hne : 1 ≤ M → T.Nonempty := by
    intro hM
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have h := hT.2
    rw [basePhiValue_empty] at h
    have : (M : ℝ) = 0 := h.symm
    have : M = 0 := by exact_mod_cast this
    omega
  -- The lowest digit of `T` on the Lucas intervals, by `bergman_lowest_position_lucasInterval`,
  -- which places the lowest digit of the expansion of `M` at `-2j` on `[L_{2j}, L_{2j+1}]` and at
  -- `-2j - 2` on `[L_{2j+1} + 1, L_{2j+2} - 1]`.
  have low : ∀ (j : ℕ) (r : ℤ), T.Nonempty →
      ((lucasNumber (2 * j) ≤ M ∧ M ≤ lucasNumber (2 * j + 1)) ∧ r = 2 * j) ∨
        ((lucasNumber (2 * j + 1) + 1 ≤ M ∧ M ≤ lucasNumber (2 * j + 2) - 1) ∧ r = 2 * j + 2) →
      -r ∈ T ∧ ∀ i ∈ T, -r ≤ i := by
    intro j r h hM
    have hR := Finset.isLeast_min' T h
    have key := bergman_lowest_position_lucasInterval M j hT.1 hT.2 hR
    have hr : -T.min' h = r := by
      rcases hM with ⟨hM, rfl⟩ | ⟨hM, rfl⟩
      · exact key.1 hM
      · exact key.2 hM
    refine ⟨?_, fun i hi => ?_⟩
    · rw [← hr, neg_neg]
      exact Finset.min'_mem T h
    · rw [← hr, neg_neg]
      exact Finset.min'_le T i hi
  -- The paper presents this theorem as a translation of its recursive structure theorem (its
  -- Theorem 3) to the words `γ⁻(N)`, and gives it no separate proof. Here it is derived from
  -- `basePhi_recursive_structure_lucas_intervals`, the Lean statement of that theorem, which gives
  -- the whole expansion of `M + L_k` from that of `M`.
  have R := basePhi_recursive_structure_lucas_intervals (k + 1) hn M T S hT
  -- With the lowest digit known, cutting the expansion of `M + L_k` at position `0` gives the
  -- stated sets.
  refine ⟨fun hM hS => ?_, fun hM hS => ?_, fun hM hS => ?_, fun hM hS => ?_, fun hM hS => ?_,
    fun hM hS => ?_⟩
  · obtain ⟨h1, h2, h3, h4, rfl⟩ := R.1 hM hS
    rw [Finset.mem_Icc, e1, e3] at hM
    obtain ⟨-, hlow⟩ := low k (2 * k + 2) ⟨_, h4⟩ (Or.inr ⟨hM, rfl⟩)
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    by_cases hi : i ∈ T
    · have a1 := hlow i hi
      have a2 : i ≠ 1 - 2 * ((k + 1 : ℕ) : ℤ) := fun h => h3 (h ▸ hi)
      simp only [hi, and_true, true_and]
      push_cast at a1 a2 ⊢
      omega
    · simp only [hi, and_false, false_and, or_false]
      push_cast
      omega
  · obtain ⟨h3, h4, rfl⟩ := R.2.1 hM hS
    rw [Finset.mem_Icc, e2, e1] at hM
    obtain ⟨-, hlow⟩ := low k (2 * k) ⟨_, h4⟩ (Or.inl ⟨hM, rfl⟩)
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    by_cases hi : i ∈ T
    · have a1 := hlow i hi
      have a2 : i ≠ 3 - 2 * ((k + 1 : ℕ) : ℤ) := fun h => h3 (h ▸ hi)
      simp only [hi, and_true, true_and]
      push_cast at a1 a2 ⊢
      omega
    · simp only [hi, and_false, false_and, or_false]
      push_cast
      omega
  · obtain ⟨h1, h3, h4, rfl⟩ := R.2.2.1 hM hS
    rw [Finset.mem_Icc, e1, e3] at hM
    obtain ⟨-, hlow⟩ := low k (2 * k + 2) ⟨_, h4⟩ (Or.inr ⟨hM, rfl⟩)
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    by_cases hi : i ∈ T
    · have a1 := hlow i hi
      have a2 : i ≠ 1 - 2 * ((k + 1 : ℕ) : ℤ) := fun h => h3 (h ▸ hi)
      simp only [hi, and_true, true_and]
      push_cast at a1 a2 ⊢
      omega
    · simp only [hi, and_false, false_and, or_false]
      push_cast
      omega
  · obtain ⟨h1, h2, h3, h4, rfl⟩ := R.2.2.2.1 hM hS
    rw [Finset.mem_Icc] at hM
    obtain ⟨-, hlow⟩ := low (k + 1) (2 * ((k + 1 : ℕ) : ℤ)) ⟨_, h4⟩ (Or.inl ⟨hM, rfl⟩)
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    by_cases hi : i ∈ T
    · have a1 := hlow i hi
      have a2 : i ≠ 1 - 2 * ((k + 1 : ℕ) : ℤ) := fun h => h3 (h ▸ hi)
      simp only [hi, and_true, true_and]
      push_cast at a1 a2 ⊢
      omega
    · simp only [hi, and_false, false_and, or_false]
      push_cast
      omega
  · have hS' := R.2.2.2.2.1 hM hS
    subst hS'
    rw [Finset.mem_Icc, e1, e3] at hM
    obtain ⟨hmem, hlow⟩ := low k (2 * k + 2) (hne (by omega)) (Or.inr ⟨hM, rfl⟩)
    have hnext : -(2 * k + 2 : ℤ) + 1 ∉ T := hT.1 _ hmem
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert]
    by_cases hi : i ∈ T
    · have a1 := hlow i hi
      have a2 : i ≠ -(2 * k + 2 : ℤ) + 1 := fun h => hnext (h ▸ hi)
      simp only [hi, or_true, true_and]
      push_cast at a1 a2 ⊢
      omega
    · have a2 : i ≠ -(2 * k + 2 : ℤ) := fun h => hi (h ▸ hmem)
      simp only [hi, false_and, or_false]
      push_cast at a2 ⊢
      omega
  · have hS' := R.2.2.2.2.2 hM hS
    subst hS'
    rw [Finset.mem_Icc] at hM
    have hpos : 1 ≤ lucasNumber (2 * (k + 1)) := by
      rw [e3, show 2 * k + 2 = (2 * k + 1) + 1 by omega, lucasNumber_add_one_eq_fib_add_fib]
      have := Nat.fib_pos.mpr (show 0 < 2 * k + 1 + 2 by omega)
      omega
    obtain ⟨hmem, hlow⟩ := low (k + 1) (2 * ((k + 1 : ℕ) : ℤ)) (hne (by omega))
      (Or.inl ⟨hM, rfl⟩)
    have hnext : -(2 * ((k + 1 : ℕ) : ℤ)) + 1 ∉ T := hT.1 _ hmem
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert]
    by_cases hi : i ∈ T
    · have a1 := hlow i hi
      have a2 : i ≠ -(2 * ((k + 1 : ℕ) : ℤ)) + 1 := fun h => hnext (h ▸ hi)
      simp only [hi, or_true, true_and]
      push_cast at a1 a2 ⊢
      omega
    · have a2 : i ≠ -(2 * ((k + 1 : ℕ) : ℤ)) := fun h => hi (h ▸ hmem)
      simp only [hi, false_and, or_false]
      push_cast at a2 ⊢
      omega

end

end MetaMathlibExt
