/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.HomotopyEquivCoefficientSquares
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Tactic

/-!
# An actual unbounded split-contracting integer block

Every integer degree contains four original coordinates. The first two are
retained; the differential sends the fourth coordinate to the third. The
negative reverse map contracts the latter pair in the native homotopy convention.
The original retained inclusion and projection are explicit module maps, and
their chain identities are proved in these coordinates.

No exact coefficient, chosen homology model or contractibility premise is used.
The block is an actual integer-indexed complex, with nonzero retained coordinates
in every degree. Its supplied homotopy equivalence will feed the general
arbitrary-additive coefficient transport, including nonflat coefficients.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.UnboundedSplitContractingIntegerBlock

open CategoryTheory CategoryTheory.Category

/-- The original block category is the native category of small integer modules.
The scalar ring is unchanged in the complex, retained model and tensor clients. -/
abbrev V := ModuleCat.{0} ℤ
/-- The full integer carrier has two retained and two contracting coordinates.
The product association fixes the concrete differential and reverse-map formulas. -/
abbrev M := ℤ × (ℤ × (ℤ × ℤ))
/-- The actual retained carrier consists of the first two integer coordinates.
It is nonzero and occurs in every degree of the unbounded retained complex. -/
abbrev N := ℤ × ℤ
/-- The full native integer module carries the original four coordinates.
Its scalar action is the product action, with no auxiliary ring or field model. -/
abbrev fullModule : V := ModuleCat.of ℤ M
/-- The native retained module carries the original two-coordinate integer model.
The concrete inclusion and projection below use this actual module object. -/
abbrev retainedModule : V := ModuleCat.of ℤ N

/-- The original differential sends the fourth integer coordinate to the third
and annihilates the two retained coordinates. Its domain and codomain are the
same concrete four-coordinate module; the square-zero law is earned below. -/
def differential : fullModule ⟶ fullModule := ModuleCat.ofHom
  { toFun := fun x => (0, (0, (x.2.2.2, 0)))
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; simp }

/-- The negative reverse map sends the third coordinate to the negative fourth
coordinate. The sign is the native convention `f = dh + hd + g` for a homotopy
from the retained projector to the identity on the full integer block. -/
def negativeReverse : fullModule ⟶ fullModule := ModuleCat.ofHom
  { toFun := fun x => (0, (0, (0, -x.2.2.1)))
    map_add' := by intro x y; simp
    map_smul' := by intro a x; simp }

/-- The actual retained-model projection reads the first two original integer
coordinates. It is a concrete linear map of the same scalar ring, without a
surjective-reader or homology-Iso condition supplied as an assumption. -/
def projection : fullModule ⟶ retainedModule := ModuleCat.ofHom
  { toFun := fun x => (x.1, x.2.1)
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; rfl }

/-- The original retained-model inclusion inserts the two retained coordinates
and zeroes only the contracting pair. This is the actual chain section of the
projection; no abstract splitting or expected inverse map is chosen. -/
def inclusion : retainedModule ⟶ fullModule := ModuleCat.ofHom
  { toFun := fun x => (x.1, (x.2, (0, 0)))
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; simp }

/-- The original differential is square-zero on every integer coordinate.
This proves the actual cochain-complex condition, instead of assuming a
square-zero operator or declaring a generic zero complex. -/
theorem differential_squared : differential ≫ differential = 0 := by
  ext x <;> rfl

/-- The actual retained inclusion followed by projection is the identity of
the two-coordinate integer model. Both maps are the original concrete maps,
so their section identity is independent of any homology construction. -/
theorem inclusion_projection : inclusion ≫ projection = 𝟙 retainedModule := by
  ext x <;> rfl

/-- Projecting after the original differential is zero because that
differential has only a third-coordinate value. This is the original chain-map
equation of the projection into the retained zero-differential model. -/
theorem differential_projection : differential ≫ projection = 0 := by
  ext x <;> rfl

/-- Applying the original differential after the retained inclusion is zero.
The retained section is therefore an actual chain map from the original model,
without replacing either of its nonzero retained coordinates. -/
theorem inclusion_differential : inclusion ≫ differential = 0 := by
  ext x <;> rfl

/-- The retained projector is the identity plus the two negative contracting
compositions in the native homotopy sign convention. This is a coordinate
identity of actual integer-linear maps, not an asserted homotopy outcome. -/
theorem original_contraction_identity :
    projection ≫ inclusion = differential ≫ negativeReverse +
      negativeReverse ≫ differential + 𝟙 fullModule := by
  ext x <;> simp [projection, inclusion, differential, negativeReverse]

/-- The actual four-coordinate block complex has the original differential
in every integer degree. Its native constructor uses the proved square-zero
law, so no degree bound or finitely supported replacement is introduced. -/
abbrev fullComplex : CochainComplex V ℤ :=
  CochainComplex.of (fun _ : ℤ => fullModule) (fun _ => differential)
    (fun _ => differential_squared)

/-- The retained model has two nonzero original integer coordinates in every
degree and zero differential. It is an actual unbounded complex, with no
chosen homology object or assumed equivalence to the four-coordinate block. -/
abbrev retainedComplex : CochainComplex V ℤ :=
  CochainComplex.of (fun _ : ℤ => retainedModule) (fun _ => 0)
    (fun _ => by simp)

end MathlibExtTest.UnboundedSplitContractingIntegerBlock
