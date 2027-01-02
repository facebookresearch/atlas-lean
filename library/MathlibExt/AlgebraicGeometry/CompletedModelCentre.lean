/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GenericResidueFraction

import Mathlib.Tactic

/-!
# Centres over the completed residue integers

A bounded fraction map on a model stalk lands in the valuation ring
after completion. If a principal generator of the maximal ideal has
strictly smaller norm than one, reduction gives back the same point.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace MathlibExt.AlgebraicGeometry.DivisorialModels

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open ValuedLineFibres ModelLineMetrics NonarchimedeanChernModels SchemeComponentIntersectionModels

variable {K : Type} [NormedField K] {X : Over (Spec (.of K))}
  {h : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖} {d : ℕ} {L : Fin d → X.left.Modules}
  (M : ModelTuple K X h d L)
  (p : NonArchPoint K X)

open IsLocalRing

private lemma reduction_prime :
    ∃ z : Spec (.of (residueIntegers K X p)), ∀ a : residueIntegers K X p,
      a ∈ z.asIdeal ↔ ‖a.val‖ < 1 := by
  let B := residueIntegers K X p
  have hu (a : B) : IsUnit a ↔ ‖a.val‖ = 1 := integer_unit_iff (completedUltrametric K X p) a
  have hB : IsLocalRing B := by
    apply of_isUnit_or_isUnit_of_isUnit_add
    intro a b ha
    have hmax : 1 ≤ max ‖a.val‖ ‖b.val‖ :=
      ((hu _).mp ha).symm.le.trans (completedUltrametric K X p _ _)
    exact (le_max_iff.mp hmax).imp (fun h ↦ (hu a).mpr (le_antisymm a.property h))
      (fun h ↦ (hu b).mpr (le_antisymm b.property h))
  refine ⟨closedPoint B, fun a ↦ ?_⟩
  change ¬ IsUnit a ↔ _
  rw [hu]
  exact ⟨lt_of_le_of_ne a.property, fun h ↦ h.ne⟩

/-- Norms of residue elements in the completion, by
`UniformSpace.Completion.norm_coe`. -/
private lemma completion_norm (a : X.left.residueField p.val.schemePoint) :
    ‖completionUnit K X p.val a‖ = p.val.absoluteValue a :=
  UniformSpace.Completion.norm_coe (show Residue K X p.val from a)

/-- Suppose an analytic point's residue map from a model stalk induces
the given generic morphism, is bounded by one, and sends a generator of
the maximal ideal to norm less than one. There is a centre over the
completed residue integers reducing at the strict unit ball to that
model point. Both maps are those of `ModelCentre`. -/
public theorem completed_centre (y : M.scheme)
    (f : M.scheme.presheaf.stalk y →+* X.left.residueField p.val.schemePoint)
    (hf : Spec.map (CommRingCat.ofHom f) ≫ M.scheme.fromSpecStalk y =
      X.left.fromSpecResidueField p.val.schemePoint ≫ M.genericMap)
    (hb : ∀ a, p.val.absoluteValue (f a) ≤ 1)
    (t : M.scheme.presheaf.stalk y)
    (ht : maximalIdeal (M.scheme.presheaf.stalk y) = Ideal.span {t})
    (hs : p.val.absoluteValue (f t) < 1) :
    ∃ (c : ModelCentre M p) (z : Spec (.of (residueIntegers K X p))),
      (∀ a : residueIntegers K X p, a ∈ z.asIdeal ↔ ‖a.val‖ < 1) ∧ c.map z = y := by
  let B := residueIntegers K X p
  let g := ((completionUnit K X p.val).comp f).codRestrict B
    (fun a ↦ (completion_norm p (f a)).le.trans (hb a))
  let q := CommRingCat.ofHom g
  let b := Spec.map q ≫ M.scheme.fromSpecStalk y
  have hbase : b ≫ M.structureMap = Spec.map (CommRingCat.ofHom (integralScalar K X h p)) := by
    have he : baseToStalk M.structureMap y ≫ q =
        CommRingCat.ofHom (integralScalar K X h p) := by
      ext a
      exact congrArg (completionUnit K X p.val)
        (fraction_scalars M y p.val.schemePoint f hf a)
    dsimp only [b]
    rw [Category.assoc, ← spec_baseToStalk, ← Spec.map_comp, he]
  have hgen : Spec.map (CommRingCat.ofHom B.subtype) ≫ b =
      Spec.map (CommRingCat.ofHom (completionUnit K X p.val)) ≫
        X.left.fromSpecResidueField p.val.schemePoint ≫ M.genericMap := by
    rw [← hf]
    dsimp only [b]
    rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
    rfl
  obtain ⟨z, hz⟩ := reduction_prime p
  refine ⟨⟨b, hbase, hgen⟩, z, hz, ?_⟩
  have he : Spec.map q z = closedPoint (M.scheme.presheaf.stalk y) := by
    apply PrimeSpectrum.ext
    symm
    apply (maximalIdeal.isMaximal _).eq_of_le (Spec.map q z).isPrime.ne_top
    rw [ht, Ideal.span_le, Set.singleton_subset_iff]
    exact (hz (g t)).mpr ((completion_norm p (f t)).trans_lt hs)
  change M.scheme.fromSpecStalk y (Spec.map q z) = y
  rw [he, Scheme.fromSpecStalk_closedPoint]

end MathlibExt.AlgebraicGeometry.DivisorialModels
