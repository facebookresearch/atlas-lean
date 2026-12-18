/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.CondorcetCycle
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.PairwiseElimination

open ArrowWanted (Profile)
open CondorcetCycle (MajorityPrefers supporters)

open Classical in
/-- **Sequential pairwise elimination.** For a finite electorate, begin with the first candidate
in an agenda. Each next candidate challenges the survivor of the preceding votes, replacing it if
a strict majority prefers the challenger. A tie leaves the incumbent in place.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent
Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §9.3.1, Definition
9.3.6, for the successive comparisons; the tie convention is this definition's and is immaterial
with an odd electorate and strict rankings. -/
noncomputable def survivor {A V : Type*} [Fintype V] (P : Profile A V) (first : A)
    (challengers : List A) : A :=
  challengers.foldl (fun a b => if MajorityPrefers P b a then b else a) first

private def rank : Fin 5 → Fin 4 → ℕ :=
  ![![0, 1, 3, 2], ![1, 0, 3, 2], ![3, 0, 2, 1], ![1, 2, 0, 3], ![1, 2, 0, 3]]

private theorem inj : ∀ i, Function.Injective (rank i) := by decide

private def ballots : Profile (Fin 4) (Fin 5) := fun i => {
  lt := fun a b => rank i a < rank i b
  irrefl := fun _ => Nat.lt_irrefl _
  trans := Nat.lt_trans
  total := fun hab => lt_or_gt_of_ne ((inj i).ne hab) }

private theorem wins (a b : Fin 4) : MajorityPrefers ballots a b ↔
    5 < 2 * (Finset.univ.filter fun i => rank i a < rank i b).card := by
  simp only [MajorityPrefers, Fintype.card_fin]
  have h : supporters ballots a b = (Finset.univ.filter fun i => rank i a < rank i b) := by
    ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  rw [h]

/-- **Pairwise elimination can select a Pareto-dominated candidate.** There is a finite strict
preference profile on four candidates and an agenda listing each candidate once such that every
voter strictly prefers the same alternative to the final survivor. No pairwise comparison is tied.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent
Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §9.3.2,
"Sensitivity to the agenda setter", p. 259. -/
theorem exists_unanimously_dominated_survivor :
    ∃ P : Profile (Fin 4) (Fin 5), ∃ a : Fin 4,
      ∀ i, (P i).lt a (survivor P 0 [1, 2, 3]) := by
  have h₁ : ¬ MajorityPrefers ballots 1 0 := by rw [wins]; decide
  have h₂ : MajorityPrefers ballots 2 0 := (wins 2 0).mpr (by decide)
  have h₃ : MajorityPrefers ballots 3 2 := (wins 3 2).mpr (by decide)
  refine ⟨ballots, 1, ?_⟩
  simp only [survivor, List.foldl_cons, List.foldl_nil, h₁, h₂, h₃, ite_false, ite_true]
  exact (by decide : ∀ i, rank i 1 < rank i 3)

end MathlibExt.GameTheory.SocialChoice.PairwiseElimination
