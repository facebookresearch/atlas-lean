/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.MobiusTorusLongitude
import Mathlib.Tactic

noncomputable section
open Set Function Topology MobiusTorusLongitude
namespace MobiusTorusLongitudeTest

local notation "letter" => (FreeGroup.of : Bool → FreeGroup Bool)
local notation "T" => UnitAddCircle
local notation "F" => FreeGroup Bool
local notation "a₀" => MetaMathlibExt.BaumslagSolitar.of 2 2 0
local notation "b₀" => MetaMathlibExt.BaumslagSolitar.of 2 2 1
variable (h : T ≃ₜ T)

example : IsCoveringMap (projection h) ∧ SimplyConnectedSpace (ℝ × Tree) :=
  ⟨(universal h).1.isCoveringMap, (universal h).2⟩
example (z : T) : IsCoveringMap (changeLatitude h z ∘ projection h) :=
  (arbitrary_longitude h z).isCoveringMap
example (u : T) : bandIn h (rim u) = torusIn h (h u, 0) := seam h u
example (u : T) (v : Band) (w : T) (hw : w ≠ 0) : torusIn h (u, w) ≠ bandIn h v := by
  intro e
  obtain ⟨c, _, he⟩ := (attaching_iff h _ v).mp e
  exact hw (congrArg Prod.snd he)

-- The two ends of a lifted rail are distinct upstairs.
example (g : F) (b : Bool) : railEdge g b 0 ≠ railEdge g b 1 := by
  rw [(rail_ends g b).1, (rail_ends g b).2]
  intro e
  have v := congrArg Prod.fst (node_inj e)
  exact letters_ne_one b (mul_left_cancel (v.symm.trans (mul_one g).symm))
example : incidence.IsTree := incidence_tree
example (g : F) (b : Bool) : Nat.card {e : F × Option Bool //
    segment e 0 = node (g, b) ∨ segment e 1 = node (g, b)} = 3 := trivalent g b
example (g : F) (t : unitInterval) : mirror (bridge g t) =
    bridge (swap g) (unitInterval.symm t) := mirror_bridge g t
example (g : F) (b : Bool) (t : unitInterval) : mirror (railEdge g b t) =
    railEdge (swap g) (!b) t := mirror_rail g b t

-- The positive core exchanges the two branches; its square fixes the entire tree.
example (x : Tree) (s : ℝ) : deckEquiv h a₀ • (s, x) = (1 + s, mirror x) := core_action ..
example (x : Tree) (s : ℝ) : deckEquiv h (a₀ ^ 2) • (s, x) = (2 + s, x) := longitude_action ..
example (x : Tree) (s : ℝ) : deckEquiv h b₀ • (s, x) = (s, letter false • x) :=
  transverse_action ..
example : evenPart.index = 2 := even_index
example (g : F × Multiplicative ℤ) : (evenCoordinates g).val ∈ evenPart :=
  (evenCoordinates g).property

example : groupAt h baseLift (FundamentalGroup.fromPath (.mk (coreLoop h))) = a₀ ∧
    groupAt h baseLift (FundamentalGroup.fromPath (.mk (transverseLoop h))) = b₀ :=
  marked_generators h
example : groupAt h baseLift (FundamentalGroup.fromPath (.mk (longitudeLoop h))) = a₀ ^ 2 :=
  marked_longitude h
example : groupAt h coreMark (FundamentalGroup.fromPath (.mk (midCore h))) = a₀ := midCore_class h
example (t : unitInterval) : longitudeLoop h t = torusIn h (h (t.val : T), 0) := longitude_read h t
example (t : unitInterval) : transverseLoop h t = torusIn h (h 0, (t.val : T)) :=
  transverse_read h t

-- On the second rail the boundary parameter is shifted by half a turn before applying `h`.
example (g : F) (s : ℝ) (t : unitInterval) : projection h (s, railEdge g true t) =
    torusIn h (h (phase s + half), (t.val : T)) := project_second ..

end MobiusTorusLongitudeTest
