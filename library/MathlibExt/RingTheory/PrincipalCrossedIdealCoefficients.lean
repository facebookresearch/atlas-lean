/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalCrossedIdealCoefficientAdditiveSubgroup
public import Mathlib.Tactic.Abel

/-!
# Original principal crossed coefficients and their actual additive transport

For the actual conjugation action of a unit representation on a two-sided ideal,
the original difference b-v(x)bv(x)^{-1} is a crossed coefficient. Its native
additive homomorphism retains the actual coefficient action and group restriction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uH uG uR uS

namespace MathlibExt.UnitGroupLiftReconstruction

open MathlibExt.SquareZeroBoundary MathlibExt.UnitExtensionCoefficients

variable {H : Type uH} [Group H] {G : Type uG} [Group G]
variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **An original ideal difference is an actual principal crossed coefficient.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\),
\(v:G\to R^\times\), and \(b\in I\). Set
\[d_vb(x)=b-v(x)bv(x)^{-1}.\]
Then \(d_vb(1)=0\) and
\(d_vb(xy)=d_vb(x)+v(x)d_vb(y)v(x)^{-1}\).
The original map \(d_v:I\to^+Z_v\) is additive and uses no square-zero premise.

Source: derived here.
-/
def principalCrossedIdealCoefficientAddMap (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) : I →+ originalCrossedIdealCoefficientAddSubgroup I v where
  toFun b := ⟨fun x => b - unitIdealConjugation I (v x) b, by
    constructor
    · rw [map_one, unitIdealConjugation_one]
      exact sub_self b
    · intro x y
      change b - unitIdealConjugation I (v (x * y)) b =
        (b - unitIdealConjugation I (v x) b) +
          unitIdealConjugation I (v x) (b - unitIdealConjugation I (v y) b)
      rw [map_mul, unitIdealConjugation_mul]
      change b - unitIdealConjugation I (v x) (unitIdealConjugation I (v y) b) = _
      rw [map_sub]
      abel⟩
  map_zero' := by
    apply Subtype.ext
    funext x
    change 0 - unitIdealConjugation I (v x) 0 = 0
    rw [map_zero, sub_self]
  map_add' b c := by
    apply Subtype.ext
    funext x
    change b + c - unitIdealConjugation I (v x) (b + c) =
      (b - unitIdealConjugation I (v x) b) + (c - unitIdealConjugation I (v x) c)
    rw [map_add]
    abel

/-- **The original principal coefficient retains its actual ideal value.**
Fix a group \(G\), an arbitrary ring \(R\), and an actual two-sided ideal \(I\subseteq R\). Write
\(v:G\to R^\times\) for the original unit representation.

Source: derived here.
-/
theorem principalCrossedIdealCoefficientAddMap_apply (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (b : I) (x : G) :
    (principalCrossedIdealCoefficientAddMap I v b).val x =
      b - unitIdealConjugation I (v x) b := rfl

/-- **The principal coefficient vanishes exactly on actual fixed ideal coefficients.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\),
and \(v:G\to R^\times\). For \(b\in I\),
\[d_vb=0\iff\forall x\in G,\ v(x)bv(x)^{-1}=b.\]
The criterion detects the original ideal value and imposes no invariant-outcome premise.

Source: derived here.
-/
theorem principalCrossedIdealCoefficientAddMap_eq_zero_iff (I : Ideal R) [I.IsTwoSided]
    (v : G →* Rˣ) (b : I) :
    principalCrossedIdealCoefficientAddMap I v b = 0 ↔
      ∀ x : G, unitIdealConjugation I (v x) b = b := by
  constructor
  · intro h x
    have hx := congrArg (fun a : originalCrossedIdealCoefficientAddSubgroup I v => a.val x) h
    change b - unitIdealConjugation I (v x) b = 0 at hx
    exact (sub_eq_zero.mp hx).symm
  · intro h
    apply Subtype.ext
    funext x
    change b - unitIdealConjugation I (v x) b = 0
    rw [h x, sub_self]

/-- **Original coefficient ring maps commute with the actual principal map.**
Fix groups \(G\), arbitrary rings \(R,S\), two-sided ideals \(I,J\),
\(f:R\to S\) with \(I\subseteq f^{-1}(J)\), and \(v:G\to R^\times\).
For the native additive ideal map \(f_I\) and crossed-subgroup map \(A_f\),
\[A_f\circ d_v=d_{\mathrm{Units}(f)\circ v}\circ f_I.\]
This follows from actual subtraction and conjugation naturality in the original rings.

Source: derived here.
-/
theorem principalCrossedIdealCoefficientAddMap_ring_naturality
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) :
    (crossedIdealCoefficientRingAddMap I J f h v).comp
        (principalCrossedIdealCoefficientAddMap I v) =
      (principalCrossedIdealCoefficientAddMap J (mappedUnitGroupBase f v)).comp
        (idealCoefficientAddMap I J f h) := by
  apply AddMonoidHom.ext
  intro b
  apply Subtype.ext
  funext x
  change idealCoefficientAddMap I J f h (b - unitIdealConjugation I (v x) b) =
    idealCoefficientAddMap I J f h b - unitIdealConjugation J
      (Units.map f.toMonoidHom (v x)) (idealCoefficientAddMap I J f h b)
  rw [map_sub, unitIdealConjugation_coefficient_naturality]

/-- **Original group restriction commutes with the actual principal map.**
Fix groups \(H,G\), an arbitrary ring \(R\), a two-sided ideal \(I\),
\(k:H\to G\), and \(v:G\to R^\times\). If \(A_k\) is restriction
on the original crossed subgroup, then
\[A_k\circ d_v=d_{v\circ k}.\]
The common value at \(b\in I,y\in H\) is \(b-v(k(y))bv(k(y))^{-1}\).

Source: derived here.
-/
theorem principalCrossedIdealCoefficientAddMap_groupRestriction
    (I : Ideal R) [I.IsTwoSided] (k : H →* G) (v : G →* Rˣ) :
    (crossedIdealCoefficientGroupRestrictionAddMap I k v).comp
        (principalCrossedIdealCoefficientAddMap I v) =
      principalCrossedIdealCoefficientAddMap I (v.comp k) := by
  apply AddMonoidHom.ext
  intro b
  apply Subtype.ext
  funext y
  rfl

end MathlibExt.UnitGroupLiftReconstruction
