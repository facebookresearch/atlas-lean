/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import MathlibExt.RingTheory.ActualUnitGroupLiftGroupCoefficientSquare

/-!
# Original crossed ideal coefficients form an additive subgroup with mixed transport

The crossed coefficients of an actual unit representation form a native additive
subgroup of the original function group. Actual ring coefficients and original group
restriction act additively on that subgroup, preserving their pointwise values and
mixed composition order. This structure assumes no global invariant or flatness.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uH uG uR uS

namespace MathlibExt.UnitGroupLiftReconstruction

open MathlibExt.SquareZeroBoundary MathlibExt.UnitExtensionCoefficients

variable {H : Type uH} [Group H] {G : Type uG} [Group G]
variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **Actual crossed ideal coefficients form a native additive subgroup.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\), and
\(v:G\to R^\times\). In the original pointwise additive group \(G\to I\),
define
\[Z_v=\{a\mid a(1)=0,\ a(xy)=a(x)+v(x)a(y)v(x)^{-1}\}.\]
The actual conjugation map is additive, so \(Z_v\) contains zero and is
closed under addition and additive inverse. No square-zero hypothesis is needed.

Source: derived here.
-/
def originalCrossedIdealCoefficientAddSubgroup (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) : AddSubgroup (G → I) where
  carrier := {a | a 1 = 0 ∧ ∀ x y : G, a (x * y) =
    a x + unitIdealConjugation I (v x) (a y)}
  zero_mem' := by
    refine ⟨rfl, ?_⟩
    intro x y
    change (0 : I) = 0 + unitIdealConjugation I (v x) 0
    rw [map_zero, add_zero]
  add_mem' := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · change a 1 + b 1 = 0
      rw [ha.1, hb.1, add_zero]
    · intro x y
      change a (x * y) + b (x * y) =
        (a x + b x) + unitIdealConjugation I (v x) (a y + b y)
      rw [ha.2, hb.2, map_add]
      exact add_add_add_comm (a x) (unitIdealConjugation I (v x) (a y))
        (b x) (unitIdealConjugation I (v x) (b y))
  neg_mem' := by
    intro a ha
    refine ⟨?_, ?_⟩
    · change -(a 1) = 0
      rw [ha.1, neg_zero]
    · intro x y
      change -(a (x * y)) = -(a x) + unitIdealConjugation I (v x) (-(a y))
      rw [ha.2, map_neg, neg_add]

/-- **Actual coefficient ring transport is additive on the original crossed subgroup.**
Fix groups \(G\), arbitrary rings \(R,S\), two-sided ideals \(I,J\),
\(f:R\to S\) with \(I\subseteq f^{-1}(J)\), and \(v:G\to R^\times\).
For the actual crossed subgroups \(Z_v,Z_{\mathrm{Units}(f)\circ v}\),
\[A_f:Z_v\to^+Z_{\mathrm{Units}(f)\circ v},\qquad
(A_fa)(x)=f_I(a(x)).\]
Its additive laws come from the native original ideal coefficient map.

Source: derived here.
-/
def crossedIdealCoefficientRingAddMap (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) :
    originalCrossedIdealCoefficientAddSubgroup I v →+
      originalCrossedIdealCoefficientAddSubgroup J (mappedUnitGroupBase f v) where
  toFun a := ⟨mappedUnitCrossedCoefficients I J f h a.val,
    mappedUnitCrossedCoefficients_one I J f h a.val a.property.1,
    mappedUnitCrossedCoefficients_mul I J f h v a.val a.property.2⟩
  map_zero' := by
    apply Subtype.ext
    funext x
    change idealCoefficientAddMap I J f h 0 = 0
    exact map_zero _
  map_add' a b := by
    apply Subtype.ext
    funext x
    change idealCoefficientAddMap I J f h (a.val x + b.val x) =
      idealCoefficientAddMap I J f h (a.val x) + idealCoefficientAddMap I J f h (b.val x)
    exact map_add _ _ _

/-- **Original group restriction is additive on the actual crossed subgroup.**
Fix groups \(H,G\), an arbitrary ring \(R\), a two-sided ideal \(I\),
\(k:H\to G\), and \(v:G\to R^\times\). The actual restriction map
\[A_k:Z_v\to^+Z_{v\circ k},\qquad(A_ka)(y)=a(k(y))\]
retains the original group identity, crossed law, and pointwise addition.

Source: derived here.
-/
def crossedIdealCoefficientGroupRestrictionAddMap (I : Ideal R) [I.IsTwoSided]
    (k : H →* G) (v : G →* Rˣ) :
    originalCrossedIdealCoefficientAddSubgroup I v →+
      originalCrossedIdealCoefficientAddSubgroup I (v.comp k) where
  toFun a := ⟨fun y => a.val (k y), by simpa only [map_one] using a.property.1,
    fun x y => by simpa only [map_mul, MonoidHom.comp_apply] using
      a.property.2 (k x) (k y)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **Ring coefficients and group restriction commute as original additive maps.**
Fix groups \(H,G\), arbitrary rings \(R,S\), two-sided ideals \(I,J\),
\(f:R\to S\) with \(I\subseteq f^{-1}(J)\), \(k:H\to G\), and
\(v:G\to R^\times\). For the native crossed-subgroup additive maps,
\[A_f\circ A_k=A_k\circ A_f.\]
Both sides take \(a\) to the original pointwise value \(y\mapsto f_I(a(k(y)))\).

Source: derived here.
-/
theorem crossedIdealCoefficientRingAddMap_groupRestriction (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f)
    (k : H →* G) (v : G →* Rˣ) :
    (crossedIdealCoefficientRingAddMap I J f h (v.comp k)).comp
        (crossedIdealCoefficientGroupRestrictionAddMap I k v) =
      (crossedIdealCoefficientGroupRestrictionAddMap J k (mappedUnitGroupBase f v)).comp
        (crossedIdealCoefficientRingAddMap I J f h v) := by
  apply AddMonoidHom.ext
  intro a
  apply Subtype.ext
  funext y
  rfl

end MathlibExt.UnitGroupLiftReconstruction
