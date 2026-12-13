/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.InvolutionRoseCayley

noncomputable section
open GridComb (Rose positive)
open Function Set Topology InvolutionRose
namespace InvolutionRoseTest

example : GroupWord ≃* Monoid.Coprod (Multiplicative ℤ) (Multiplicative (ZMod 2)) := factorEquiv
example : Countable Pairs ∧ Infinite Pairs := countably_many_pairs
example : skeleton.IsTree := skeleton_tree
example (g : GroupWord) : Nat.card (skeleton.neighborSet g) = 3 := trivalent g
example (g : GroupWord) : Nat.card {e : GroupWord × Bool // e.1 = g ∨ e.1 * letters e.2 = g} = 4 :=
  valence g
example (g : GroupWord) : g * b * b = g ∧ g * b ≠ g := group_bigon g
example (g : GroupWord) : Injective (fun j : ℤ ↦ g * a ^ j) := rail_embeds g
example (g : GroupWord) : Link (g * b, true) g (g * b) := (doubled ..).mpr (.inr rfl)
example (g : GroupWord) : Link (g, false) g (g * a) := (single ..).mpr rfl
example (g : GroupWord) : ¬Link (g * a, false) g (g * a) := by
  intro h
  have e := congrArg Prod.fst ((single ..).mp h)
  exact ((neighbors g (g * a)).mpr (.inl rfl)).ne e.symm
example (g : GroupWord) (s t : Inside) : segment g true s.val ≠ segment (g * b) true t.val :=
  distinct_sides g s t
example (g : GroupWord) : (QuotientGroup.mk g : Pairs) = QuotientGroup.mk (g * b) :=
  (pair_eq ..).mpr (.inr rfl)
example (g : GroupWord) : floors (g * b) = ((floors g).1, !(floors g).2) := (floor_steps g).2
example (g : GroupWord) :
    floors (g * a) = ((floors g).1 * FreeGroup.of (floors g).2, (floors g).2) :=
  (floor_steps g).1
example : IsQuotientCoveringMap projection GroupWord := quotient_cover
example (x : Rose) : Infinite (projection ⁻¹' {x}) := infinite_sheets x
example (s g : GroupWord) (t : unitInterval) :
    deckEquiv s • segment g true t = segment (s * g) true t := deck_on_edges ..
example (g : GroupWord) : (projected g).range = Subgroup.normalClosure {positive true ^ 2} :=
  marked_subgroup g
example (g : GroupWord) : projected g (FundamentalGroup.fromPath (.mk (bigon g))) =
    positive true ^ 2 := bigon_class g
example : FreeGroup Pairs ≃* FundamentalGroup Total (vertex 1) := bigonBasis 1
example (r : Pairs) : ∃ (v : GroupWord) (p : Path.Homotopic.Quotient (vertex 1) (vertex v)),
    QuotientGroup.mk v = r ∧
      (bigonBasis 1 (FreeGroup.of r)).asHom = (p.trans (.mk (bigon v))).trans p.symm :=
  based_bigon r

end InvolutionRoseTest
