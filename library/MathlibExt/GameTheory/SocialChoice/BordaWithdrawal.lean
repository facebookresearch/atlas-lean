/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.ElectionControl
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.BordaWithdrawal

open ArrowWanted (Profile)

private def rank : Fin 9 → Fin 4 → ℕ :=
  ![![1, 3, 0, 2], ![1, 0, 3, 2], ![2, 1, 0, 3], ![3, 1, 2, 0], ![3, 2, 1, 0],
    ![0, 1, 3, 2], ![1, 2, 0, 3], ![0, 3, 2, 1], ![1, 0, 3, 2]]

private theorem injective_rank : ∀ i, Function.Injective (rank i) := by decide

private def profile : Profile (Fin 4) (Fin 9) := fun i => {
  lt := fun a b => rank i a < rank i b
  irrefl := fun _ => Nat.lt_irrefl _
  trans := Nat.lt_trans
  total := fun h => lt_or_gt_of_ne ((injective_rank i).ne h) }

private abbrev kept : Finset (Fin 4) := {0, 1, 2}

-- Use the same strict comparisons before and after restricting the election.
private theorem full (a : Fin 4) : bordaScore profile a =
    ∑ i : Fin 9, (Finset.univ.filter fun b : Fin 4 => rank i a < rank i b).card := by
  unfold bordaScore
  apply Finset.sum_congr rfl; intro i _; apply congrArg Finset.card
  ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
private theorem rest (a : {x // x ∈ kept}) : bordaScore (restrictProfile profile kept) a =
    ∑ i : Fin 9, (Finset.univ.filter fun b : {x // x ∈ kept} => rank i a < rank i b).card := by
  unfold bordaScore
  apply Finset.sum_congr rfl; intro i _; apply congrArg Finset.card
  ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl

/-- **Last-place withdrawal can reverse an entire Borda ranking.** There exists a strict profile
on four candidates with distinct total scores. After removing the unique last-place candidate
and restricting the original ballots, every pair among the remaining three has its strict Borda
comparison reversed. The removed candidate is last in the aggregate, not necessarily on each ballot.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent
Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §9.3.2,
"Sensitivity to a losing candidate", p. 259. -/
theorem exists_reversal_after_last_withdraws :
    ∃ P : Profile (Fin 4) (Fin 9), StrictAnti (bordaScore P) ∧
      StrictMono (fun j : {x // x ∈ ({0, 1, 2} : Finset (Fin 4))} =>
        bordaScore (restrictProfile P {0, 1, 2}) j) := by
  refine ⟨profile, ?_, ?_⟩
  · intro i j hij; rw [full, full]; revert hij; revert j i; decide
  · change StrictMono (fun j => bordaScore (restrictProfile profile kept) j)
    intro i j hij; dsimp only; rw [rest, rest]; revert hij; revert j i; decide

end MathlibExt.GameTheory.SocialChoice.BordaWithdrawal
