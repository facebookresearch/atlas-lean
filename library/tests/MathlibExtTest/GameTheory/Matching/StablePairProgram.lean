/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.StablePairProgram
import Mathlib.Tactic

/-!
**The own-pair term is necessary and optimal entries can be fractional.**
On a one-by-one board a matched pair has no better partners on either side. On a two-by-two
board where rows rank the diagonal first and columns rank the other diagonal first, assigning
one half to each cell is feasible and optimal, but is not any matching's incidence matrix.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.12, pp. 190–191, supplies the constraints;
the singleton and nonbinary certificates are verified here. -/

namespace MathlibExtTest.GameTheory.Matching.StablePairProgram

open MathlibExt.Order MathlibExt.GameTheory.Matching.StablePairProgram

private def first (t : Bool) : StrictTotalOrder Bool where
  lt a b := a = t ∧ b ≠ t
  irrefl a h := h.2 h.1
  trans h g := ⟨h.1, g.2⟩
  total := by intro a b; revert t a b; decide

private abbrev rowOrder := first
private abbrev colOrder := fun j : Bool => first (!j)
private noncomputable abbrev half := fun _ _ : Bool => (1 / 2 : ℝ)

private theorem half_ok : Feasible rowOrder colOrder half := by
  classical
  refine ⟨by intros; norm_num [half], ?_, ?_, ?_⟩
  · intro i; norm_num [half]
  · intro j; norm_num [half]
  · intro i j; cases i <;> cases j <;> norm_num [cover, cut, first, rowOrder, colOrder, half,
      Fintype.sum_bool]

example : Feasible rowOrder colOrder half ∧
    (∀ y, Feasible rowOrder colOrder y → (∑ i, ∑ j, y i j) ≤ 2) ∧
    ¬ ∃ μ : Bool ≃. Bool, incidence μ = half := by
  refine ⟨half_ok, fun y hy => ?_, ?_⟩
  · simpa [half] using (fractional_optimal half_ok).2.1 y hy
  · rintro ⟨μ, eq⟩; have e := congrFun (congrFun eq false) false
    classical
    simp only [PEquiv.toMatrix_apply, Option.mem_def] at e; split at e <;> norm_num [half] at e

private def only : StrictTotalOrder Unit where
  lt _ _ := False
  irrefl _ := id
  trans := fun h => h.elim
  total := fun h => (h (Subsingleton.elim _ _)).elim

example : let x := incidence (PEquiv.refl Unit)
    cut only.lt (x ()) () + cut only.lt (fun i => x i ()) () = 0 ∧
      cover (fun _ => only) (fun _ => only) x () () = 1 := by
  classical norm_num [cover, cut, only, PEquiv.toMatrix_apply]

end MathlibExtTest.GameTheory.Matching.StablePairProgram
