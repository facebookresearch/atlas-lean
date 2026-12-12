/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExtensiveFormSubgameClosure

/-!
# Subgame-of-subgame regressions

* Extending any subgame root by the root of its own subgame returns a subgame root.
* Positive: a decision whose subtree holds a two-occurrence cell (player 0 does not observe
  player 1) cuts no cell; a root inside it extends to a root of the whole game.
* Negative: when `r` cuts a cell, a root `s` of the subtree at `r` can extend to an occurrence
  that is not a subgame root of the whole game, so the hypothesis on `r` cannot be dropped.
-/

open MathlibExt.GameTheory ExtensiveFormGame

namespace ExtensiveFormSubgameClosureTests

example {ι : Type} {I : ι → Type} {A : ∀ i, I i → Type} {t : ExtensiveFormGame ι I A}
    {r : t.Occurrence} (hr : t.IsSubgameRoot r) :
    t.IsSubgameRoot (t.graft r (t.subtreeAt r).root) :=
  hr.graft (t.subtreeAt r).isSubgameRoot_root

private abbrev Cells : Fin 2 → Type := fun _ => Bool
private abbrev Acts : ∀ i, Cells i → Type := fun _ _ => Bool
private abbrev Game := ExtensiveFormGame (Fin 2) Cells Acts

private def zeroLeaf : Game := .terminal fun _ => 0

/-- Player 0 moves at cell `true`. -/
private def late : Game := .decision 0 true fun _ => zeroLeaf

/-! ## Positive closure across an imperfect-information branch -/

/-- Player 1 moves at cell `true`; player 0 then moves without observing that move. -/
private def hiddenPair : Game := .decision 1 true fun _ => late

private def midNext : Bool → Game
  | false => zeroLeaf
  | true => hiddenPair

private def mid : Game := .decision 1 false midNext

private def outerNext : Bool → Game
  | false => zeroLeaf
  | true => mid

private def outer : Game := .decision 0 false outerNext

private def midOcc : outer.Occurrence := some ⟨true, none⟩
private def pairInMid : (outer.subtreeAt midOcc).Occurrence := some ⟨true, none⟩

private theorem mid_isSubgameRoot : outer.IsSubgameRoot midOcc := by
  refine Or.inr ⟨?_, ?_⟩
  · rintro o ⟨x, hx, hx'⟩
    obtain rfl : (⟨1, false⟩ : Σ i, Cells i) = x := Option.some.inj hx
    rcases o with _ | ⟨_ | _, o⟩
    · cases hx'
    · cases hx'
    · rcases o with _ | ⟨_ | _, o⟩
      · rfl
      · cases hx'
      · rcases o with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> cases hx'
  · rintro o o' ⟨s, rfl⟩ ⟨x, hx, hx'⟩
    rcases o' with _ | ⟨_ | _, w⟩
    · obtain rfl : (⟨0, false⟩ : Σ i, Cells i) = x := Option.some.inj hx'
      rcases s with _ | ⟨_ | _, s⟩
      · cases hx
      · cases hx
      · rcases s with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> cases hx
    · cases hx'
    · exact ⟨w, rfl⟩

private theorem pair_isSubgameRoot : (outer.subtreeAt midOcc).IsSubgameRoot pairInMid := by
  refine Or.inr ⟨?_, ?_⟩
  · rintro o ⟨x, hx, hx'⟩
    obtain rfl : (⟨1, true⟩ : Σ i, Cells i) = x := Option.some.inj hx
    rcases o with _ | ⟨_ | _, o⟩
    · cases hx'
    · cases hx'
    · rcases o with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
      · rfl
      · cases hx'
      · cases hx'
  · rintro o o' ⟨s, rfl⟩ ⟨x, hx, hx'⟩
    rcases o' with _ | ⟨_ | _, w⟩
    · obtain rfl : (⟨1, false⟩ : Σ i, Cells i) = x := Option.some.inj hx'
      rcases s with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> cases hx
    · cases hx'
    · exact ⟨w, rfl⟩

-- Player 0's two-occurrence cell lies inside the extended root, which is a whole-game root.
example : outer.IsSubgameRoot (outer.graft midOcc pairInMid) :=
  mid_isSubgameRoot.graft pair_isSubgameRoot

example : outer.SameCell (some ⟨true, some ⟨true, some ⟨false, none⟩⟩⟩)
    (some ⟨true, some ⟨true, some ⟨true, none⟩⟩⟩) := ⟨⟨0, true⟩, rfl, rfl⟩

/-! ## Without the hypothesis on `r` -/

private def probeNext : Bool → Game
  | false => late
  | true => zeroLeaf

/-- Player 1's only decision; player 0's later cell is also reached without it. -/
private def probe : Game := .decision 1 false probeNext

private def cutNext : Bool → Game
  | false => probe
  | true => late

private def cutGame : Game := .decision 0 false cutNext

private def probeOcc : cutGame.Occurrence := some ⟨false, none⟩
private def lateInProbe : (cutGame.subtreeAt probeOcc).Occurrence := some ⟨false, none⟩

-- `r` cuts player 0's cell.
example : ¬ cutGame.IsSubgameRoot probeOcc := by
  rintro (h | ⟨-, h⟩)
  · cases h
  · obtain ⟨s, hs⟩ := h (some ⟨false, some ⟨false, none⟩⟩) (some ⟨true, none⟩)
      ⟨some ⟨false, none⟩, rfl⟩ ⟨⟨0, true⟩, rfl, rfl⟩
    exact Bool.false_ne_true (congrArg Sigma.fst (Option.some.inj hs))

-- Inside the subtree at `r`, player 0's cell has a single occurrence, which is a root there.
private theorem late_isSubgameRoot_inProbe :
    (cutGame.subtreeAt probeOcc).IsSubgameRoot lateInProbe := by
  have hsingle : (cutGame.subtreeAt probeOcc).IsSingletonEntry lateInProbe := by
    rintro o ⟨x, hx, hx'⟩
    obtain rfl : (⟨0, true⟩ : Σ i, Cells i) = x := Option.some.inj hx
    rcases o with _ | ⟨_ | _, o⟩
    · cases hx'
    · rcases o with _ | ⟨_, ⟨⟩⟩
      · rfl
      · cases hx'
    · cases hx'
  refine Or.inr ⟨hsingle, ?_⟩
  rintro o o' ⟨s, rfl⟩ hc
  rcases s with _ | ⟨_, ⟨⟩⟩
  · obtain rfl := hsingle o' hc
    exact ⟨_, graft_root _ _⟩
  · obtain ⟨x, hx, -⟩ := hc
    cases hx

-- Yet the extension shares player 0's cell with the history outside `r`.
example : ¬ cutGame.IsSubgameRoot (cutGame.graft probeOcc lateInProbe) := by
  rintro (h | ⟨h, -⟩)
  · cases h
  · have h' := h (some ⟨true, none⟩) ⟨⟨0, true⟩, rfl, rfl⟩
    cases h'

end ExtensiveFormSubgameClosureTests

#print axioms MathlibExt.GameTheory.ExtensiveFormGame.graft_injective
#print axioms MathlibExt.GameTheory.ExtensiveFormGame.sameCell_graft_iff
#print axioms MathlibExt.GameTheory.ExtensiveFormGame.isBelow_graft_iff
#print axioms MathlibExt.GameTheory.ExtensiveFormGame.IsSubgameRoot.graft
