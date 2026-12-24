/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Covering.NullifyingPullback
import Mathlib.Tactic

noncomputable section
open NullifyingCover
open CategoryTheory Topology Function

-- If one nullifying cover has d sheets and another has e sheets, the least possible
-- degree divides their gcd. Coprime degrees force nullity before passing to any cover.
example {A E Y V W : TopCat.{0}} [ContractibleSpace E] [LocallyPathConnectedSpace A]
    [PathConnectedSpace A] [PathConnectedSpace V] [PathConnectedSpace W]
    (p : E ⟶ Y) (hp : IsCoveringMap p) (f : A ⟶ Y) (a : A) (e : p ⁻¹' {f a})
    (r : V ⟶ A) (s : W ⟶ A) (hr : IsCoveringMap r) (hs : IsCoveringMap s)
    (v : r ⁻¹' {a}) (w : s ⁻¹' {a}) (nr : (f.hom.comp r.hom).Nullhomotopic)
    (ns : (f.hom.comp s.hom).Nullhomotopic)
    (cop : Nat.Coprime (Nat.card (r ⁻¹' {a})) (Nat.card (s ⁻¹' {a}))) : f.hom.Nullhomotopic := by
  let g := FundamentalGroup.map f.hom a
  have d : Nat.card g.range ∣ 1 := cop ▸ Nat.dvd_gcd
    (image_dvd p hp f a e r hr v nr) (image_dvd p hp f a e s hs w ns)
  have card := Nat.eq_one_of_dvd_one d
  have ss : Subsingleton g.range := (Nat.card_eq_one_iff_unique.mp card).1
  apply (null_iff p.hom hp f.hom a e).mpr
  apply MonoidHom.ext; intro x
  exact congrArg Subtype.val (Subsingleton.elim (g.rangeRestrict x) 1)

end
