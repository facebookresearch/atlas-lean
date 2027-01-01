/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.DeriveFintype

/-!
# Coordinates for a group of order `11 ^ 5`

The short coordinates record three graded directions in the elementary abelian normal subgroup.
Its last central direction is represented by a multiple of eleven in the long coordinate.
-/

@[expose] public section

namespace HeinekenWitness

/-- The field of eleven elements, used for the three short coordinates. -/
abbrev F := ZMod 11
/-- The ring of residues modulo 121 for the long coordinate. -/
abbrev R := ZMod 121

/-- Reduction of the long coordinate modulo eleven. -/
def red : R →+* F := ZMod.castHom (by decide : 11 ∣ 121) F

/-- Embed the additive group of the residue field as the multiples of eleven in `R`. -/
def central : F →+ R where
  toFun v := 11 * (v.val : R)
  map_zero' := rfl
  map_add' := by decide

/-- A multiple of eleven in the central copy reduces to zero. -/
@[simp] theorem red_central (v : F) : red (central v) = 0 := by revert v; decide

/-- Three field coordinates and one residue modulo 121, with multiplication given by `product`. -/
@[ext] structure P where
  /-- The first short coordinate. -/
  b : F
  /-- The second short coordinate. -/
  d : F
  /-- The third short coordinate. -/
  e : F
  /-- The long coordinate modulo 121. -/
  t : R
  deriving DecidableEq, Fintype

/-- Equality of all four coordinates implies equality of tuples. -/
add_decl_doc P.ext

/-- Two tuples agree exactly when their four coordinates agree. -/
add_decl_doc P.ext_iff

/-- The cubic correction to the long coordinate, before embedding it with `central`. -/
def bump (r : F) (x : P) : F := 3 * r * x.e + 3 * r ^ 2 * x.d + r ^ 3 * x.b

/-- Multiply two coordinate tuples by translating the short coordinates and adding the central
correction. -/
def product (x y : P) : P :=
  let r := red y.t
  ⟨x.b + y.b, x.d + r * x.b + y.d, x.e + 2 * r * x.d + r ^ 2 * x.b + y.e,
    x.t + y.t + central (bump r x)⟩

/-- The cubic correction in `product` satisfies the associativity identity. -/
theorem product_assoc (x y z : P) : product (product x y) z = product x (product y z) := by
  have hr (v w : P) : red (product v w).t = red v.t + red w.t := by
    simp only [product, map_add, red_central, add_zero]
  have hz : bump (red y.t) x + bump (red z.t) (product x y) =
      bump (red z.t) y + bump (red (product y z).t) x := by
    rw [hr]; dsimp [bump, product]; ring
  have heq := congrArg central hz
  rw [map_add, map_add] at heq
  ext
  · dsimp [product]; ring
  · change (product x y).d + red z.t * (product x y).b + z.d =
      x.d + red (product y z).t * x.b + (product y z).d
    rw [hr]; dsimp [product]; ring
  · change (product x y).e + 2 * red z.t * (product x y).d + red z.t ^ 2 * (product x y).b + z.e =
      x.e + 2 * red (product y z).t * x.d + red (product y z).t ^ 2 * x.b + (product y z).e
    rw [hr]; dsimp [product]; ring
  · change x.t + y.t + central (bump (red y.t) x) + z.t + central (bump (red z.t) (product x y)) =
      x.t + (y.t + z.t + central (bump (red z.t) y)) + central (bump (red (product y z).t) x)
    linear_combination heq

/-- Multiplication of tuples is given by `product`. -/
instance instMulP : Mul P := ⟨product⟩

/-- The tuple with all four coordinates zero is the identity. -/
instance instOneP : One P := ⟨⟨0, 0, 0, 0⟩⟩

/-- Inversion in the coordinate model of the eleven-group. -/
def inverse (x : P) : P :=
  let r := red x.t
  let y : P := ⟨-x.b, -x.d + r * x.b, -x.e + 2 * r * x.d - r ^ 2 * x.b, 0⟩
  { y with t := -x.t - central (bump r y) }

/-- Tuple inversion is given by the coordinate formula `inverse`. -/
instance instInvP : Inv P := ⟨inverse⟩

/-- The coordinate product and inverse make `P` a group with the zero tuple as identity. -/
instance instGroupP : Group P := Group.ofLeftAxioms product_assoc
  (fun x => by change product ⟨0, 0, 0, 0⟩ x = x; ext <;> simp [product, bump])
  (fun x => by
    change product (inverse x) x = ⟨0, 0, 0, 0⟩
    ext <;> dsimp [product, inverse, bump] <;> ring)

/-- The three short coordinates and the long coordinate give exactly `11 ^ 5` elements. -/
theorem card_P : Nat.card P = 11 ^ 5 := by
  let f : P ≃ F × F × F × R :=
    ⟨fun x => (x.b, x.d, x.e, x.t), fun v => ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr f]; simp [F, R, Nat.card_eq_fintype_card, ZMod.card]

end HeinekenWitness
