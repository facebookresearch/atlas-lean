/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WythoffTerminalOnePPositions

namespace MetaMathlibExt.WythoffTerminalOnePPositionsTest

-- The reversed first mex pair is stable.
example (q : ℕ × ℕ) (hm : wythoffTerminalMove 1 (4, 2) q) :
    q ∉ wythoffTerminalPSet 1 :=
  wythoffTerminal_one_pPositions.1 _ _
    (Or.inr ⟨0, Or.inr (by simp [wythoffMexA_zero, wythoffMexB_zero])⟩) hm

-- The first nonterminal position on the main diagonal is absorbed by the terminal set.
example : ∃ q, wythoffTerminalMove 1 (1, 1) q ∧ q ∈ wythoffTerminalPSet 1 := by
  apply wythoffTerminal_one_pPositions.2
  rintro (ht | ⟨n, h | h⟩)
  · exact (by decide : ¬ (1 + 1 ≤ (1 : ℕ))) ht
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rw [wythoffMexB] at h₂
    omega
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rw [wythoffMexB] at h₁
    omega

-- The smaller pile is `a₁`, but the larger pile is below `b₁`.
-- This position can move diagonally to `(a₀, b₀)` rather than along a row to its partner.
example : ∃ q, wythoffTerminalMove 1 (3, 5) q ∧ q ∈ wythoffTerminalPSet 1 := by
  apply wythoffTerminal_one_pPositions.2
  rintro (ht | ⟨n, h | h⟩)
  · exact (by decide : ¬ (3 + 5 ≤ (1 : ℕ))) ht
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rw [wythoffMexB] at h₂
    have hn : n = 0 := by omega
    rw [hn, wythoffMexA_zero] at h₁
    omega
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rw [wythoffMexB] at h₁
    omega

-- In the preceding case the matching gap is realized by the first mex pair.
example : wythoffTerminalMove 1 (3, 5) (2, 4) ∧ (2, 4) ∈ wythoffTerminalPSet 1 :=
  ⟨⟨by decide, Or.inr (Or.inr ⟨1, by decide⟩)⟩,
    Or.inr ⟨0, Or.inl (by simp [wythoffMexA_zero, wythoffMexB_zero])⟩⟩

-- At every positive level the reversed first mex pair is stable, not just at level one.
example (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (q : ℕ × ℕ)
    (hm : wythoffTerminalMove ℓ (2 * ℓ + 2, ℓ + 1) q) : q ∉ wythoffTerminalPSet ℓ :=
  (wythoffTerminal_pPositions ℓ hℓ).1 _ _
    (Or.inr ⟨0, Or.inr (by rw [wythoffMexA_zero, wythoffMexB_zero])⟩) hm

-- At level three a diagonal step from (2,2) reaches a terminal pair. The first
-- nonterminal point on this diagonal must therefore lie outside the P-set.
example : (2, 2) ∉ wythoffTerminalPSet 3 := by
  intro hp
  have hm : wythoffTerminalMove 3 (2, 2) (1, 1) :=
    ⟨by decide, Or.inr (Or.inr ⟨1, by decide⟩)⟩
  exact (wythoffTerminal_pPositions 3 (by decide)).1 _ _ hp hm (Or.inl (by decide))

-- At level two the reversed first mex pair `(b₀, a₀) = (6, 3)` is stable.
example (q : ℕ × ℕ) (hm : wythoffTerminalMove 2 (6, 3) q) : q ∉ wythoffTerminalPSet 2 :=
  wythoffTerminal_two_pPositions.1 _ _
    (Or.inr ⟨0, Or.inr (by simp [wythoffMexA_zero, wythoffMexB_zero])⟩) hm

-- The second mex pair at level two is `(a₁, b₁) = (4, 8)`. A one-pile move takes it to
-- `(4, 7)`, which therefore lies outside the P-set, and some move leads from there into it.
example : (4, 7) ∉ wythoffTerminalPSet 2 ∧
    ∃ q, wythoffTerminalMove 2 (4, 7) q ∧ q ∈ wythoffTerminalPSet 2 := by
  have hp : (4, 8) ∈ wythoffTerminalPSet 2 :=
    Or.inr ⟨1, Or.inl (by rw [wythoffMexB, wythoffMexA_one 2 (by decide)])⟩
  have hq : (4, 7) ∉ wythoffTerminalPSet 2 :=
    wythoffTerminal_two_pPositions.1 _ _ hp ⟨by decide, Or.inr (Or.inl ⟨rfl, by decide⟩)⟩
  exact ⟨hq, wythoffTerminal_two_pPositions.2 _ hq⟩

-- In the preceding case a diagonal move reaches the first mex pair `(a₀, b₀) = (3, 6)`.
example : wythoffTerminalMove 2 (4, 7) (3, 6) ∧ (3, 6) ∈ wythoffTerminalPSet 2 :=
  ⟨⟨by decide, Or.inr (Or.inr ⟨1, by decide⟩)⟩,
    Or.inr ⟨0, Or.inl (by simp [wythoffMexA_zero, wythoffMexB_zero])⟩⟩

end MetaMathlibExt.WythoffTerminalOnePPositionsTest
