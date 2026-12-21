/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.AlternationTrading
import Mathlib.Tactic.NormNum

/-!
# Tests: alternation-trading proofs

A refutation for $c = 6/5$, by R0 and two slowdowns, whose last exponent $c^2$ is below the first
exponent $2$; the same pattern for $c = 3/2$ is a derivation but no refutation. A slowdown reads
the superscript $b_k$ in front of the innermost block, R1 applies to the innermost $\forall$ block
of a line with two blocks and its dual to the $\exists$ block of a line with one, R0 needs $x > 0$,
a line with no quantifier strictly inside a derivation is rejected, and no rule leads from a line
with no quantifier to another.
-/

@[expose] public section

namespace Cslib.Complexity.AlternationTrading.Tests

set_option autoImplicit false

open Cslib.Complexity.AlternationTrading

/-- The line ${}^{1}\mathrm{DTS}(n^t)$, with no block. -/
def noBlock (t : ℝ) (ht : 0 ≤ t) : Line where
  blocks := []
  time := t
  blocks_nonneg := by simp
  time_nonneg := ht

/-- The line ${}^{1}(\exists n^1)^1\, \mathrm{DTS}(n^t)$, with one block. -/
def oneBlock (t : ℝ) (ht : 0 ≤ t) : Line where
  blocks := [(1, 1)]
  time := t
  blocks_nonneg := by norm_num
  time_nonneg := ht

/-- The line ${}^{1}(\exists n^1)^{b} (\forall n^0)^1\, \mathrm{DTS}(n^1)$, with two blocks. -/
def twoBlocks (b : ℝ) (hb : 0 ≤ b) : Line where
  blocks := [(1, b), (0, 1)]
  time := 1
  blocks_nonneg := by simp [hb]
  time_nonneg := zero_le_one

/-- R0 with $x = 1$: ${}^{1}\mathrm{DTS}(n^2) \subseteq
{}^{1}(\exists n^1)^1 (\forall n^0)^1\, \mathrm{DTS}(n^1)$, for every $c$. -/
theorem step_initialSpeedup (c : ℝ) :
    Step c (noBlock 2 zero_le_two) (twoBlocks 1 zero_le_one) :=
  .initialSpeedup 1 one_pos (by norm_num [noBlock]) rfl (by simp [twoBlocks])
    (by norm_num [noBlock, twoBlocks])

/-- R2 on the innermost $\forall$ block: the new final exponent is
$\max\{c \cdot 1, c \cdot 0, c \cdot 1, c \cdot 1\} = c$ for $c > 0$. -/
theorem step_slowdown_two {c : ℝ} (hc : 0 < c) :
    Step c (twoBlocks 1 zero_le_one) (oneBlock c hc.le) :=
  .slowdown [(1, 1)] 0 1 rfl rfl (by simp [oneBlock, twoBlocks, hc.le])

/-- The dual of R2 on the one $\exists$ block, with the leading superscript $b_1 = 1$: the new
final exponent is $\max\{c \cdot 1, c \cdot 1, c \cdot 1, c \cdot c\} = c^2$ for $c \ge 1$. -/
theorem step_slowdown_one {c : ℝ} (hc : 1 ≤ c) :
    Step c (oneBlock c (zero_le_one.trans hc))
      (noBlock (c * c) (mul_nonneg (zero_le_one.trans hc) (zero_le_one.trans hc))) :=
  .slowdown [] 1 1 rfl rfl (by
    have h : c ≤ c * c := le_mul_of_one_le_right (zero_le_one.trans hc) hc
    simp only [noBlock, oneBlock, List.map_nil, List.getLastD_nil, mul_one, max_eq_right h])

/-- For $c = 6/5$, R0 and two slowdowns refute: the last line is
${}^{1}\mathrm{DTS}(n^{36/25})$ and $36/25 < 2$. -/
example : IsRefutation (6 / 5)
    [noBlock 2 zero_le_two, twoBlocks 1 zero_le_one, oneBlock (6 / 5) (by norm_num),
      noBlock (6 / 5 * (6 / 5)) (by norm_num)] := by
  refine ⟨⟨?_, ?_⟩, noBlock 2 zero_le_two, noBlock (6 / 5 * (6 / 5)) (by norm_num), rfl, rfl,
    rfl, rfl, by norm_num [noBlock]⟩
  · simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
    exact ⟨step_initialSpeedup _, step_slowdown_two (by norm_num),
      step_slowdown_one (by norm_num)⟩
  · simp [twoBlocks, oneBlock]

/-- For $c = 3/2$ the same pattern is a derivation, ending in ${}^{1}\mathrm{DTS}(n^{9/4})$, but
no refutation, since $9/4 \ge 2$. -/
example : IsDerivation (3 / 2)
      [noBlock 2 zero_le_two, twoBlocks 1 zero_le_one, oneBlock (3 / 2) (by norm_num),
        noBlock (3 / 2 * (3 / 2)) (by norm_num)] ∧
    ¬ IsRefutation (3 / 2)
      [noBlock 2 zero_le_two, twoBlocks 1 zero_le_one, oneBlock (3 / 2) (by norm_num),
        noBlock (3 / 2 * (3 / 2)) (by norm_num)] := by
  have hD : IsDerivation (3 / 2)
      [noBlock 2 zero_le_two, twoBlocks 1 zero_le_one, oneBlock (3 / 2) (by norm_num),
        noBlock (3 / 2 * (3 / 2)) (by norm_num)] := by
    refine ⟨?_, ?_⟩
    · simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
      exact ⟨step_initialSpeedup _, step_slowdown_two (by norm_num),
        step_slowdown_one (by norm_num)⟩
    · simp [twoBlocks, oneBlock]
  refine ⟨hD, ?_⟩
  rintro ⟨-, L, L', hL, hL', -, -, hlt⟩
  simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
    List.getLast?_singleton] at hL hL'
  subst hL hL'
  norm_num [noBlock] at hlt

/-- A slowdown reads the superscript $b_k$ in front of the innermost block: from
${}^{1}(\exists n^1)^{3} (\forall n^0)^1\, \mathrm{DTS}(n^1)$, R2 for $c = 6/5$ gives the final
exponent $\max\{3c, 0, c, c\} = 18/5$, not the $6/5$ that leaving out $b_k = 3$ would give. -/
example : Step (6 / 5) (twoBlocks 3 (by norm_num))
      ⟨[(1, 3)], 18 / 5, by norm_num, by norm_num⟩ ∧
    ¬ Step (6 / 5) (twoBlocks 3 (by norm_num)) ⟨[(1, 3)], 6 / 5, by norm_num, by norm_num⟩ := by
  refine ⟨.slowdown [(1, 3)] 0 1 rfl rfl (by norm_num [twoBlocks]), ?_⟩
  rintro (⟨x, -, -, hL, -, -⟩ | ⟨P, a, b, x, -, -, hL, hL', -⟩ | ⟨P, a, b, hL, hL', ht⟩)
  · simp [twoBlocks] at hL
  · have h := congrArg List.length hL
    have h' := congrArg List.length hL'
    simp only [twoBlocks, List.length_cons, List.length_nil, List.length_append] at h h'
    omega
  · simp only at hL'
    subst hL'
    simp only [twoBlocks, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq,
      and_true, true_and] at hL
    obtain ⟨rfl, rfl⟩ := hL
    norm_num [twoBlocks] at ht

/-- The dual of R1 on the one $\exists$ block, with $x = 1$:
${}^{1}(\exists n^1)^1\, \mathrm{DTS}(n^{6/5}) \subseteq
{}^{1}(\exists n^1)^1 (\forall n^0)^1\, \mathrm{DTS}(n^{1/5})$. -/
example (c : ℝ) : Step c (oneBlock (6 / 5) (by norm_num))
    ⟨[(1, 1), (0, 1)], 1 / 5, by norm_num, by norm_num⟩ :=
  .speedup [] 1 1 1 one_pos (by norm_num [oneBlock]) rfl (by simp) (by norm_num [oneBlock])

/-- R1 on the innermost $\forall$ block of a line with two blocks, with $x = 1/2$:
${}^{1}(\exists n^1)^1 (\forall n^0)^1\, \mathrm{DTS}(n^1) \subseteq
{}^{1}(\exists n^1)^1 (\forall n^{1/2})^1 (\exists n^0)^1\, \mathrm{DTS}(n^{1/2})$. -/
example (c : ℝ) : Step c (twoBlocks 1 zero_le_one)
    ⟨[(1, 1), (1 / 2, 1), (0, 1)], 1 / 2, by norm_num, by norm_num⟩ :=
  .speedup [(1, 1)] 0 1 (1 / 2) (by norm_num) (by norm_num [twoBlocks]) rfl (by norm_num)
    (by norm_num [twoBlocks])

/-- R0 needs $x > 0$: the would-be step with $x = 0$, from ${}^{1}\mathrm{DTS}(n^2)$ to
${}^{1}(\exists n^0)^1 (\forall n^0)^1\, \mathrm{DTS}(n^2)$, is no step. -/
example (c : ℝ) : ¬ Step c (noBlock 2 zero_le_two)
    ⟨[(0, 1), (0, 1)], 2, by norm_num, by norm_num⟩ := by
  rintro (⟨x, hx, -, -, hL', -⟩ | ⟨P, a, b, x, -, -, hL, -, -⟩ | ⟨P, a, b, hL, -, -⟩)
  · simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hL'
    exact hx.ne hL'.1
  · simp [noBlock] at hL
  · simp [noBlock] at hL

/-- A line with no quantifier strictly inside breaks a derivation: R0 may restart from the last
line of the refutation for $c = 6/5$, but the resulting list is no derivation. -/
example : ¬ IsDerivation (6 / 5)
    [noBlock 2 zero_le_two, twoBlocks 1 zero_le_one, oneBlock (6 / 5) (by norm_num),
      noBlock (6 / 5 * (6 / 5)) (by norm_num),
      ⟨[(1, 1), (0, 1)], 6 / 5 * (6 / 5) - 1, by norm_num, by norm_num⟩] := by
  rintro ⟨-, h⟩
  exact h (noBlock (6 / 5 * (6 / 5)) (by norm_num)) (by simp) rfl

/-- No rule leads from a line with no quantifier to another one: R0 adds two blocks, and R1 and
R2 need a block. -/
example (c : ℝ) (L L' : Line) (hL : L.blocks = []) (hL' : L'.blocks = []) : ¬ Step c L L' := by
  rintro (⟨x, -, -, -, h, -⟩ | ⟨P, a, b, x, -, -, h, -, -⟩ | ⟨P, a, b, h, -, -⟩)
  · simp [hL'] at h
  · simp [hL] at h
  · simp [hL] at h

/-- A line with $k$ blocks has $k$ alternations: R0 gives a line with two. -/
example : (twoBlocks 1 zero_le_one).alternations = 2 := rfl

/-- The empty list and a one-line list are derivations, and a one-line list is no refutation,
since its first and last lines coincide. -/
example (c : ℝ) : IsDerivation c [] ∧ IsDerivation c [noBlock 2 zero_le_two] ∧
    ¬ IsRefutation c [noBlock 2 zero_le_two] := by
  refine ⟨⟨.nil, by simp⟩, ⟨.singleton _, by simp⟩, ?_⟩
  rintro ⟨-, L, L', hL, hL', -, -, hlt⟩
  simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hL hL'
  subst hL hL'
  exact lt_irrefl _ hlt

end Cslib.Complexity.AlternationTrading.Tests
