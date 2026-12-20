/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.LogarithmicGeometryCharacteristicFiberComparison

/-!
# Tests for the characteristic fiber comparison

Check the inverse on germs and that the quotient kills every invertible germ of the log monoid.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.LogStructures
open WantedExt.AlgebraicGeometry.LogarithmicGeometryWanted

universe u v

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (O : RingSheaf J) (L : LogStructure J O) (p : J.Point.{max u v})

example (x : (p.sheafFiber (A := CommMonCat)).obj (monoid J L)) :
    (characteristic_fiber_comparison J O L p).iso.inv
      (p.sheafFiber.map (characteristicMap J L) x) = monoidCharacteristicProjection _ x := by
  let c := characteristic_fiber_comparison J O L p
  exact ConcreteCategory.congr_hom ((Iso.comp_inv_eq c.iso).2 c.normalized.symm) x

example (x : ((p.sheafFiber (A := CommMonCat)).obj (monoid J L))ˣ) :
    p.sheafFiber.map (characteristicMap J L) ↑x = 1 := by
  let M := (p.sheafFiber (A := CommMonCat)).obj (monoid J L)
  let c := characteristic_fiber_comparison J O L p
  let T := ⊤_ CommMonCat.{max u v}
  let : Unique T := Types.isTerminalEquivUnique _
    (terminalIsTerminal.isTerminalObj (forget CommMonCat.{max u v}))
  let j : T ⟶ monoidCharacteristic M := pushout.inr _ _
  have hq : monoidCharacteristicProjection M (x : M) = j ((terminal.from (unitFunctor.obj M)) x) :=
    ConcreteCategory.congr_hom (pushout.condition (f := CommGrpCat.forget₂CommMonAdj.counit.app M)
      (g := terminal.from (unitFunctor.obj M))) x
  have h₁ : (terminal.from (unitFunctor.obj M)) x = 1 := Subsingleton.elim _ _
  rw [h₁, map_one] at hq
  rw [← c.normalized, CommMonCat.comp_apply, hq, map_one]
