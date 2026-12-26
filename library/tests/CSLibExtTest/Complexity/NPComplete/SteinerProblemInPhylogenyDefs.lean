/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SteinerProblemInPhylogenyDefs

namespace MetaMathlibExt.Complexity.NPComplete.SteinerProblemInPhylogeny

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- One species of length `0`, bound `0`. -/
private abbrev single : SteinerProblemInPhylogenyInstance := (0, [[]], 0)

/-- Two species `0` and `1` of length `1`, bound `0`. -/
private abbrev two : SteinerProblemInPhylogenyInstance := (1, [[false], [true]], 0)

example (i : SteinerProblemInPhylogenyInstance) :
    steinerProblemInPhylogenyDec (bitEncode i) = true ↔
      WellFormed i ∧ SteinerProblemInPhylogenyFeasible i := by
  simp [steinerProblemInPhylogenyDec, bitDecode_bitEncode]

/-- A sequence reads its missing positions as `false`. -/
example : toVertex 2 [true] ⟨0, by decide⟩ = true ∧ toVertex 2 [true] ⟨1, by decide⟩ = false :=
  ⟨rfl, rfl⟩

/-- The one-vertex hypercube `Q₀` is a tree with no edge containing the species. -/
private theorem single_feasible : SteinerProblemInPhylogenyFeasible single := by
  refine ⟨⊤, ⟨?_, fun v c hc => ?_⟩, fun _ _ => trivial, ?_⟩
  · have : Nonempty (⊤ : (SimpleGraph.hypercubeGraph 0).Subgraph).verts :=
      ⟨⟨fun i => i.elim0, trivial⟩⟩
    exact ⟨fun a b => by rw [Subsingleton.elim a b]⟩
  · cases c with
    | nil => exact hc.ne_nil rfl
    | cons h _ => exact SimpleGraph.hypercubeGraph_zero_not_adj _ _ h
  · have : (⊤ : (SimpleGraph.hypercubeGraph 0).Subgraph).edgeSet = ∅ := by
      ext e; induction e using Sym2.ind with
      | mk x y => simp
    simp [this]

/-- A tree containing two different vertices has an edge, so the bound `0` fails. -/
private theorem two_infeasible : ¬ SteinerProblemInPhylogenyFeasible two := by
  rintro ⟨T, hT, hmem, hK⟩
  have h0 := hmem [false] (by simp)
  have h1 := hmem [true] (by simp)
  have hE : T.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hK)
  have key : ∀ u v : T.verts, T.coe.Reachable u v → u ≠ v → False := by
    rintro u v ⟨p⟩ hne
    cases p with
    | nil => exact hne rfl
    | cons h _ =>
      have : s(_, _) ∈ T.edgeSet := (SimpleGraph.Subgraph.coe_adj _ _ _).mp h
      simp [hE] at this
  refine key _ _ (hT.1.preconnected ⟨_, h0⟩ ⟨_, h1⟩) fun e => ?_
  have := congrArg (fun x : T.verts => x.1 ⟨0, by decide⟩) e
  simp [toVertex] at this

/-- The decision problem accepts the encoding of `single`. -/
example : steinerProblemInPhylogenyDec (bitEncode single) = true := by
  have hw : WellFormed single := by unfold WellFormed; decide
  simp [steinerProblemInPhylogenyDec, bitDecode_bitEncode, hw, single_feasible]

/-- It rejects the encoding of the well-formed instance `two`. -/
example : WellFormed two ∧ steinerProblemInPhylogenyDec (bitEncode two) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [steinerProblemInPhylogenyDec, bitDecode_bitEncode, two_infeasible]

/-- Malformed: no species, or a species of the wrong length. -/
example : ¬ WellFormed ((1, [], 0) : SteinerProblemInPhylogenyInstance) ∧
    ¬ WellFormed ((1, [[true, false]], 0) : SteinerProblemInPhylogenyInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : steinerProblemInPhylogenyDec [true] = false := by
  have h : bitDecode (α := SteinerProblemInPhylogenyInstance) [true] = none := rfl
  simp [steinerProblemInPhylogenyDec, h]

end MetaMathlibExt.Complexity.NPComplete.SteinerProblemInPhylogeny
