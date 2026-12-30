/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic

/-!
# Splicing cyclic words at a common ordered block

Cut the first word where its next letters match the prefix of the second word. The
starting positions of the new word split into two intervals. On each interval even the
ordered windows, not just their underlying sets, are inherited from the corresponding word.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Splicing cyclic words.** Let $u$ and $v$ be words of lengths $p$ and $q$,
read with indices modulo their respective lengths. Let $k$ be a natural number with
$k-1 \le \min(p,q)$, using truncated subtraction. If the $k-1$ letters beginning at
$r$ in $u$ agree in order with the first $k-1$ letters of $v$, there is a cyclic word
of length $p+q$ whose ordered windows of length $k$ are exactly those of $u$ starting
in cyclic order at $r$, followed by those of $v$ starting in order at $0$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: splicing cycles into a
spanning walk)][glockJoosKuhnOsthus2020]. -/
public theorem splice_windows {α : Type*} (u v : ℕ → α) (p q k r : ℕ)
    (hkp : k - 1 ≤ p) (hkq : k - 1 ≤ q)
    (hmatch : ∀ j < k - 1, u ((r + j) % p) = v j) :
    ∃ z : ℕ → α,
      (∀ i < p, ∀ j < k, z ((i + j) % (p + q)) = u ((r + i + j) % p)) ∧
      (∀ i < q, ∀ j < k, z ((p + i + j) % (p + q)) = v ((i + j) % q)) := by
  let z := fun t ↦ if t < p then u ((r + t) % p) else v (t - p)
  refine ⟨z, ?_, ?_⟩
  · intro i hi j hj
    rw [Nat.mod_eq_of_lt (show i + j < p + q by omega)]
    by_cases h : i + j < p
    · simp [z, h, Nat.add_assoc]
    · have hd : i + j - p < k - 1 := by omega
      have he : r + i + j = (r + (i + j - p)) + p := by omega
      simp only [z, h, ↓reduceIte, he, Nat.add_mod_right, hmatch _ hd]
  · intro i hi j hj
    by_cases h : i + j < q
    · rw [Nat.mod_eq_of_lt (show p + i + j < p + q by omega), Nat.mod_eq_of_lt h]
      simp [z, show ¬p + (i + j) < p by omega, Nat.add_assoc]
    · let d := i + j - q
      have hd : d < k - 1 := by dsimp [d]; omega
      have hp' : d < p := by omega
      have hq' : d < q := by omega
      rw [show p + i + j = d + (p + q) by dsimp [d]; omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : d < p + q), show i + j = d + q by dsimp [d]; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hq']
      simp [z, hp', hmatch _ hd]

end MathlibExt.Combinatorics.UniversalCycles
