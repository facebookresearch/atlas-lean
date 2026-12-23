/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.MonochromaticPathCoverErdosProblem518
import Mathlib.Tactic.FinCases

/-! # Tests for covers by few paths of one colour -/

namespace MathlibExtTest.GraphTheory.MonochromaticPathCoverErdosProblem518

open MathlibExt.GraphTheory.MonochromaticPathCoverErdosProblem518Wanted

-- No path is needed when there are no vertices.
example (H : SimpleGraph (Fin 0)) : HasPathCover H 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp, fun i ↦ i.elim0, fun x ↦ x.elim0⟩

-- Without edges every path is a single vertex, so `n` vertices need exactly `n` paths.
example (n : ℕ) (m : ℝ) : HasPathCover (⊥ : SimpleGraph (Fin n)) m ↔ n ≤ m := by
  constructor
  · rintro ⟨k, u, v, p, hk, -, hcov⟩
    have single {a b x : Fin n} (p : (⊥ : SimpleGraph (Fin n)).Walk a b) (hx : x ∈ p.support) :
        a = x := by
      cases p with
      | nil => simpa [eq_comm] using hx
      | cons h _ => exact h.elim
    have hu : Function.Surjective u := fun x ↦ (hcov x).imp fun i hi ↦ single (p i) hi
    have := Fintype.card_le_of_surjective u hu
    simp only [Fintype.card_fin] at this
    exact (Nat.cast_le.mpr this).trans hk
  · exact fun hm ↦ ⟨n, id, id, fun _ ↦ .nil, hm, fun _ ↦ .nil, fun x ↦ ⟨x, by simp⟩⟩

-- Two paths that share the centre cover a star with four leaves.
private def star : SimpleGraph (Fin 5) where
  Adj a b := a ≠ b ∧ (a = 0 ∨ b = 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

example : HasPathCover star 2 := by
  let p : ∀ i : Fin 2, star.Walk (![1, 3] i) (![2, 4] i)
    | 0 => .cons (v := 0) ⟨by decide, by decide⟩ (.cons ⟨by decide, by decide⟩ .nil)
    | 1 => .cons (v := 0) ⟨by decide, by decide⟩ (.cons ⟨by decide, by decide⟩ .nil)
  refine ⟨2, ![1, 3], ![2, 4], p, by norm_num, fun i ↦ ?_, fun x ↦ ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    fin_cases i <;> decide
  · fin_cases x
    exacts [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩]

-- The theorem covers each colouring by at most `√n` paths of one of its two colours.
example : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ red : SimpleGraph (Fin n),
    HasPathCover red (Real.sqrt n) ∨ HasPathCover redᶜ (Real.sqrt n) :=
  sameColourPathCoverSqrt_holds

end MathlibExtTest.GraphTheory.MonochromaticPathCoverErdosProblem518
