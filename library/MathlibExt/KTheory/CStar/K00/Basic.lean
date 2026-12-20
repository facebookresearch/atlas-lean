/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Category.Grp.GrothendieckAddGroupConcrete
public import MathlibExt.KTheory.CStar.Projection.Monoid

/-!
# The Grothendieck group of finite projection classes

For a possibly nonunital involutive ring `A`, `ProjectionK00 A` is
`Groth(V(A))`, the Grothendieck additive group of finite matrix star
projections modulo rectangular Murray--von Neumann equivalence.
Every element is a difference `[p]-[q]` of finite projection classes.

Two positive generators agree exactly after a common stabilization:
`[p]=[q]` if and only if some projection `r` makes `p⊕r` and `q⊕r`
Murray--von Neumann equivalent. No cancellation property of `V(A)` is
assumed, and the coefficient ring may be zero.

For a unital C-star algebra this projection group is the usual `K₀`.
For an arbitrary nonunital C-star algebra, `K₀` is defined separately using
the scalar kernel for its unitization; `Groth(V(A))` alone is not that
definition.

## References

M. Rørdam, F. Larsen and N. Laustsen,
*An Introduction to K-Theory for C\*-Algebras*, Chapters 3–4.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CStarKTheory

noncomputable section

universe u v

/-- **The Grothendieck additive group of stable finite-projection classes.** -/
abbrev ProjectionK00 (A : Type u) [NonUnitalRing A] [StarRing A] :=
  Algebra.GrothendieckAddGroup (ProjectionV A)

namespace ProjectionK00

variable {A : Type u} [NonUnitalRing A] [StarRing A]

/-- **The canonical positive map from stable projection classes to projection Grothendieck group.**
-/
abbrev of : ProjectionV A →+ ProjectionK00 A :=
  Algebra.GrothendieckAddGroup.of

/-- **The projection Grothendieck group class of a finite matrix projection.** -/
def mk (p : MatrixProjection A) : ProjectionK00 A :=
  of (ProjectionV.mk p)

/-- **The positive class of the zero stable projection class is zero.** -/
@[simp]
theorem of_zero : of (0 : ProjectionV A) = (0 : ProjectionK00 A) :=
  map_zero of

/-- **The positive-class map sends monoid addition to group addition.** -/
@[simp]
theorem of_add (x y : ProjectionV A) :
    of (x + y) = of x + of y :=
  map_add of x y

/-- **A zero matrix projection of any finite size has zero projection Grothendieck group class.**
-/
@[simp]
theorem mk_zero (n : ℕ) :
    mk (MatrixProjection.zero A n) = (0 : ProjectionK00 A) := by
  change of (ProjectionV.mk (MatrixProjection.zero A n)) = 0
  rw [ProjectionV.mk_zero, of_zero]

/-- **Block sum of matrix projections represents addition in projection Grothendieck group.** -/
@[simp]
theorem mk_blockSum (p q : MatrixProjection A) :
    mk (MatrixProjection.blockSum p q) = mk p + mk q := by
  change of (ProjectionV.mk (MatrixProjection.blockSum p q)) =
    of (ProjectionV.mk p) + of (ProjectionV.mk q)
  rw [← ProjectionV.mk_add, of_add]

/-- **Every projection Grothendieck group element is a difference of two positive stable projection
classes.**
-/
theorem exists_eq_of_sub_of (x : ProjectionK00 A) :
    ∃ a b : ProjectionV A, x = of a - of b :=
  Algebra.GrothendieckAddGroup.exists_eq_of_sub_of x

/-- **Every projection Grothendieck group element is a difference of the classes of two finite
matrix projections.**
-/
theorem exists_eq_mk_sub_mk (x : ProjectionK00 A) :
    ∃ p q : MatrixProjection A, x = mk p - mk q := by
  obtain ⟨a, b, hx⟩ := exists_eq_of_sub_of x
  obtain ⟨p, rfl⟩ := ProjectionV.mk_surjective a
  obtain ⟨q, rfl⟩ := ProjectionV.mk_surjective b
  exact ⟨p, q, hx⟩

/-- **Induction on a projection Grothendieck group element through a difference of two positive
stable projection classes.**
-/
@[elab_as_elim]
theorem inductionOnClasses {motive : ProjectionK00 A → Prop}
    (x : ProjectionK00 A)
    (h : ∀ a b : ProjectionV A, motive (of a - of b)) : motive x := by
  obtain ⟨a, b, hx⟩ := exists_eq_of_sub_of x
  rw [hx]
  exact h a b

/-- **Induction on a projection Grothendieck group element through a difference of two finite
matrix-projection classes.**
-/
@[elab_as_elim]
theorem inductionOn {motive : ProjectionK00 A → Prop}
    (x : ProjectionK00 A)
    (h : ∀ p q : MatrixProjection A, motive (mk p - mk q)) : motive x := by
  obtain ⟨p, q, hx⟩ := exists_eq_mk_sub_mk x
  rw [hx]
  exact h p q

/-- **Additive homomorphisms out of projection Grothendieck group are equal when they agree on all
finite matrix-projection classes.**
-/
theorem hom_ext {G : Type v} [AddCommGroup G]
    {f g : ProjectionK00 A →+ G}
    (h : ∀ p : MatrixProjection A, f (mk p) = g (mk p)) : f = g := by
  apply Algebra.GrothendieckAddGroup.hom_ext f g
  apply AddMonoidHom.ext
  intro x
  refine ProjectionV.inductionOn x ?_
  intro p
  change f (mk p) = g (mk p)
  exact h p

/-- **Two positive stable projection classes define the same projection Grothendieck group class
exactly when they become equal after one common stabilization.**
-/
theorem of_eq_of_iff (x y : ProjectionV A) :
    of x = of y ↔ ∃ z : ProjectionV A, x + z = y + z :=
  Algebra.GrothendieckAddGroup.of_eq_of_iff x y

/-- **Two matrix projections define the same projection Grothendieck group class exactly when they
become rectangularly Murray--von Neumann equivalent after block summing with one common matrix
projection.**
-/
theorem mk_eq_mk_iff (p q : MatrixProjection A) :
    mk p = mk q ↔
      ∃ r : MatrixProjection A,
        MatrixProjection.MurrayVonNeumannEquivalent
          (MatrixProjection.blockSum p r) (MatrixProjection.blockSum q r) := by
  change of (ProjectionV.mk p) = of (ProjectionV.mk q) ↔ _
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (of_eq_of_iff (ProjectionV.mk p) (ProjectionV.mk q)).mp h
    obtain ⟨r, rfl⟩ := ProjectionV.mk_surjective z
    refine ⟨r, (ProjectionV.mk_eq_mk_iff _ _).mp ?_⟩
    simpa only [ProjectionV.mk_add] using hz
  · rintro ⟨r, hr⟩
    apply (of_eq_of_iff (ProjectionV.mk p) (ProjectionV.mk q)).mpr
    refine ⟨ProjectionV.mk r, ?_⟩
    have h := (ProjectionV.mk_eq_mk_iff _ _).mpr hr
    simpa only [ProjectionV.mk_add] using h

end ProjectionK00

end

end CStarKTheory
