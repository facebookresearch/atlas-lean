/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.HSpaceTranslation.Maps
import Mathlib.Topology.Subpath

/-!
# Translation between path components
-/

public noncomputable section
open ContinuousMap
open scoped HSpaces
namespace HSpace.Translation
variable {X : Type*} [TopologicalSpace X] [HSpace X]

-- Keep the restriction machinery private; the translations are the public maps.
private def track {u : X} {F : C(X, X)} (H : F.Homotopy (.id X))
    (g : C(pathComponent u, pathComponent u)) (hg : ∀ z, (g z).val = F z) :
    g.Homotopy (.id _) where
  toFun v := ⟨H (v.1, v.2.val), v.2.property.trans ⟨((H.evalAt v.2.val).subpath 1 v.1).cast
    (H.apply_one _).symm rfl⟩⟩
  continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left x := Subtype.ext ((H.apply_zero _).trans (hg x).symm)
  map_one_left x := Subtype.ext (H.apply_one x.val)

private def between (E : X ≃ₕ X) (u v : X) (hv : Joined v (E u)) :
    pathComponent u ≃ₕ pathComponent v := by
  let f : C(pathComponent u, pathComponent v) :=
    ⟨fun x => ⟨E x, hv.trans (x.property.map E.continuous)⟩,
      (E.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hu : Joined u (E.symm v) :=
    (Joined.symm ⟨E.left_inv.some.evalAt u⟩).trans (hv.symm.map E.symm.continuous)
  let g : C(pathComponent v, pathComponent u) :=
    ⟨fun y => ⟨E.symm y, hu.trans (y.property.map E.symm.continuous)⟩,
      (E.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact ⟨f, g, ⟨track E.left_inv.some (g.comp f) (fun _ => rfl)⟩,
    ⟨track E.right_inv.some (f.comp g) (fun _ => rfl)⟩⟩

/-- **Left multiplication carries the unit component to a specified component.**
Let $X$ be a homotopy-associative H-space. Suppose $a,b\in X$ and both $ab$ and $ba$
are joined to the unit. Then $x\mapsto ax$ is a homotopy equivalence from the unit component
to the path component of $a$, with inverse $y\mapsto by$. Both have their subspace topologies.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 3, printed p. 291, for equivalence of all path components when the component
monoid is a group. The left-translation formulas for a single inverse pair are derived here. -/
def fromUnitLeft (h : Associative X) (a b : X) (p : Joined (a⋀b) HSpace.e)
    (q : Joined (b⋀a) HSpace.e) : pathComponent (HSpace.e : X) ≃ₕ pathComponent a :=
  between (leftEquiv h a b p q) _ a (right_unit a).symm

lemma fromUnitLeft_apply (h : Associative X) (a b : X) (p q) (z) :
    (fromUnitLeft h a b p q z).val = a⋀z.val := by rfl
lemma fromUnitLeft_inv (h : Associative X) (a b : X) (p q) (z) :
    ((fromUnitLeft h a b p q).symm z).val = b⋀z.val := by rfl

/-- **Right multiplication also transports the unit component.**
Let $X$ be a homotopy-associative H-space. Suppose $a,b\in X$ and both $ab$ and $ba$
are joined to the unit. Then $x\mapsto xa$ is a homotopy equivalence from the unit component
to the path component of $a$, with inverse $y\mapsto yb$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 3, printed p. 291, for equivalence of all path components when the component
monoid is a group. The right-translation formulas for a single inverse pair are derived here. -/
def fromUnitRight (h : Associative X) (a b : X) (p : Joined (a⋀b) HSpace.e)
    (q : Joined (b⋀a) HSpace.e) : pathComponent (HSpace.e : X) ≃ₕ pathComponent a :=
  between (rightEquiv h a b p q) _ a (left_unit a).symm

lemma fromUnitRight_apply (h : Associative X) (a b : X) (p q) (z) :
    (fromUnitRight h a b p q z).val = z.val⋀a := by rfl
lemma fromUnitRight_inv (h : Associative X) (a b : X) (p q) (z) :
    ((fromUnitRight h a b p q).symm z).val = z.val⋀b := by rfl

/-- **All path components of a grouplike homotopy-associative H-space are homotopy equivalent.**
Given any two points $a,c$, translate the component of $a$ back to the unit component
and then to the component of $c$. Only inverses in the induced monoid of path components
are required. Neither a global continuous inverse nor homotopy commutativity is assumed.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 3, printed p. 291. -/
def componentsEquiv (h : Associative X) (hg : Grouplike X) (a c : X) :
    pathComponent a ≃ₕ pathComponent c :=
  let E := fun t => fromUnitLeft h t (inverse_points hg t).choose
    (inverse_points hg t).choose_spec.1 (inverse_points hg t).choose_spec.2
  (E a).symm.trans (E c)

lemma componentsEquiv_apply (h : Associative X) (hg : Grouplike X) (a c : X) (z) :
    (componentsEquiv h hg a c z).val = c⋀((inverse_points hg a).choose⋀z.val) := by rfl

end HSpace.Translation
