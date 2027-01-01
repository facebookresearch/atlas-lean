/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiShortEndBlocks

/-!
# Tests for the short end blocks of base phi expansions

The general form `MetaMathlibExt.basePhi_short_end_blocks_iff` also covers `N = 0`, which the
page's statement excludes: the empty expansion of `0` has the digits `0, 0, 0` at positions
`1, 0, -1`, and `0` is the term of `V₀(1, 2, 0)` at `n = 0`, but no term of `V₀(1, 2, 1)`.
The end blocks ending in `0` need `N ≥ 1`: `0` has the digit `0` at position `0` but is not a
term of `V(-1, 3, 0)`. Two examples apply the page's statements at concrete numbers `N ≥ 1`.
-/

namespace MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiShortEndBlocks

open MetaMathlibExt

open scoped goldenRatio

/-- The integer part of the golden ratio is $1$. -/
private theorem floor_goldenRatio : ⌊φ⌋ = 1 := by
  rw [Int.floor_eq_iff]
  exact ⟨by exact_mod_cast Real.one_lt_goldenRatio.le, by
    have := Real.goldenRatio_lt_two
    push_cast
    linarith⟩

/-- Every term $\lfloor n\varphi \rfloor + 2n + 1$ of $V_0(1, 2, 1)$ is positive. -/
private theorem generalizedBeatty_one_two_one_pos (n : ℕ) : 0 < generalizedBeatty 1 2 1 n := by
  have : (0 : ℤ) ≤ ⌊(n : ℝ) * φ⌋ := Int.floor_nonneg.mpr (by positivity)
  simp only [generalizedBeatty]
  omega

/-- No base phi expansion of $0$ has the digit $1$ at position $0$, by the general form at
$N = 0$. -/
example : 0 ∉ basePhiOccurrences 0 [1] := by
  rw [(basePhi_short_end_blocks_iff 0).1]
  rintro ⟨n, hn⟩
  have := generalizedBeatty_one_two_one_pos n
  push_cast at hn
  omega

/-- The expansion of $0$ has the digits $0, 0, 0$ at positions $1, 0, -1$, by the general form at
$N = 0$: $0$ is the term of $V_0(1, 2, 0)$ at $n = 0$. -/
example : 0 ∈ basePhiOccurrences 1 [0, 0, 0] :=
  (basePhi_short_end_blocks_iff 0).2.2.1.mpr ⟨0, by simp [generalizedBeatty]⟩

/-- At $N = 0$ the end block $0$ occurs, through the empty expansion, but $0$ is not a term of
$V(-1, 3, 0)$: the hypothesis $N \ge 1$ of the end blocks ending in $0$ is needed. -/
example : 0 ∈ basePhiOccurrences 0 [0] ∧ (0 : ℤ) ∉ beattySet (-1) 3 0 := by
  refine ⟨⟨∅, isBasePhiExpansion_zero, by simp [HasDigitBlock]⟩, ?_⟩
  rintro ⟨n, hn, h⟩
  have h1 : ⌊(n : ℝ) * φ⌋ ≤ 2 * n := by
    rw [Int.floor_le_iff]
    push_cast
    nlinarith [Real.goldenRatio_lt_two]
  simp only [generalizedBeatty] at h
  omega

/-- The expansion $10 \cdot 01$ of $2$, with digits $1$ at positions $1$ and $-2$, has the digits
$1, 0$ at positions $1, 0$; so $2 \in V(1, 2, -1)$, by the short end blocks at $N = 2$. -/
example : (2 : ℤ) ∈ beattySet 1 2 (-1) := by
  have h := (basePhi_short_end_blocks 2 (by norm_num)).2.1.mp
    ⟨{1, -2}, ⟨isBergmanExpansion_one_neg_two, by rw [basePhiValue_one_neg_two]; norm_num⟩,
      by simp [HasDigitBlock]⟩
  simpa using h

/-- $3 = 3 \lfloor \varphi \rfloor + 1 - 1$ is the first term of $V(3, 1, -1)$; so, by the end
blocks ending in $0$ at $N = 3$, an expansion of $3$ (it is $100 \cdot 01$) has the digits
$1, 0, 0$ at positions $2, 1, 0$. -/
example : 3 ∈ basePhiOccurrences 2 [1, 0, 0] :=
  (basePhi_short_end_blocks_zero 3 (by norm_num)).2.2.2.2.2.1.mpr
    ⟨1, le_rfl, by norm_num [generalizedBeatty, floor_goldenRatio]⟩

/-- Bergman's theorem at $N = 7$: the number $7$ has a base phi expansion. -/
example : ∃ S, IsBasePhiExpansion 7 S := exists_isBasePhiExpansion 7

/-- The expansion $\{0\}$ of $1$ has the digit $1$ at position $0$, so its window coordinate
$t = a\varphi - b$ exceeds $1$. -/
example : ∃ a b c : ℤ, (1 : ℤ) = a + b + c ∧ 1 < a * φ - b := by
  obtain ⟨a, b, c, -, -, h, -, -, -, -, d0, -⟩ := BasePhiWindow.window isBasePhiExpansion_one
  exact ⟨a, b, c, by exact_mod_cast h, d0 (by simp)⟩

/-- For the expansion $\{0\}$ of $1$ and its window triple $(1, 0, 0)$, the coordinate
$t = 1 \cdot \varphi - 0$ is $\varphi$ times the conjugate $\psi^0 = 1$ of the positive part. -/
example : ((1 : ℤ) : ℝ) * φ - ((0 : ℤ) : ℝ) =
    φ * ∑ i ∈ ({0} : Finset ℤ).filter (fun i => 0 ≤ i), ψ ^ i := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  exact BasePhiWindow.coord_eq_mul_sum isBasePhiExpansion_one (a := 1) (b := 0) (c := 0)
    (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (fun _ => by push_cast; norm_num)

/-- A triple in the window with sum $2$ is $(0, 1, 1)$: the window triple of the expansion
$\{1, -2\}$ of $2$, whose positive part is $\varphi = 0 + 1 \cdot \varphi$. -/
example {a b c : ℤ} (h : a + b + c = 0 + 1 + 1) (h1 : -φ < a * φ - b) (h2 : a * φ - b < φ + 1)
    (h3 : 0 ≤ c * φ - b) (h4 : c * φ - b < φ) (h5 : 1 < a * φ - b → c * φ - b < 1) :
    a = 0 ∧ b = 1 ∧ c = 1 := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  exact BasePhiWindow.window_unique h h1 h2 h3 h4 h5 (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; intro h; linarith)

/-- In the Bergman set $\{-2, 0, 2\}$, the sum $\psi^0 + \psi^2$ over the elements $i \ge 0$ lies
in $(\varphi - 1, \varphi)$, since $0$ is an element. -/
example : φ - 1 < ∑ i ∈ ({-2, 0, 2} : Finset ℤ).filter (fun i => 0 ≤ i), ψ ^ (i - 0) ∧
    ∑ i ∈ ({-2, 0, 2} : Finset ℤ).filter (fun i => 0 ≤ i), ψ ^ (i - 0) < φ :=
  (BasePhiConjugate.sum_zpow_sub_bounds (S := {-2, 0, 2}) (by simp [IsBergmanExpansion]) 0).1
    (by simp)

end MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiShortEndBlocks
