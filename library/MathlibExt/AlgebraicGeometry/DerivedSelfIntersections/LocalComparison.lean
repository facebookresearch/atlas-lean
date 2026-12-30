/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.ChainCriterion
public import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.ConormalPresentation
public import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.DirectImageComplex

/-!
# The Koszul comparison at each stalk

At a point of a smooth closed subscheme of a smooth scheme over a
characteristic-zero field, use the first neighborhood and a tensor
presentation of finite type. The lifted coefficients give a local
Koszul resolution and comparison. Its composite with the exterior
projection is invertible degree by degree over the subscheme stalk.
Neither the basis nor the lifted coefficients need to glue.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.TensorPresentation

open CategoryTheory _root_.AlgebraicGeometry Scheme.Modules KoszulComplex FourierMukai

universe u

variable {k : Type u} [Field k] [CharZero k] {X S Y : Scheme.{u}}
  {r : X ⟶ S} (j : S ⟶ Y) [IsClosedImmersion r] [IsClosedImmersion j]
  (p : Y ⟶ Spec (.of k)) [Smooth p] [Smooth ((r ≫ j) ≫ p)]
  {L : S.Modules} {l : L ⟶ SheafOfModules.unit S.ringCatSheaf}
  (h : TensorPresentation r l) (hf : SheafOfModules.IsFiniteType (R := S.ringCatSheaf) L)

include hf p in
/-- Suppose two successive closed immersions have a tensor
presentation of finite type for the first and satisfy the
first-neighborhood kernel condition at a point. Assume the final
scheme and the initial scheme are smooth over a characteristic-zero
field. At this point the direct image projection satisfies
`ChainStalkComparison`, by the Koszul comparison in stalk coordinates. -/
theorem chainComparison (x : X)
    (hs : RingHom.ker (j.stalkMap (r x)).hom = RingHom.ker ((r ≫ j).stalkMap x).hom ^ 2) :
    ChainStalkComparison (r ≫ j) (h.directComplex j) (exteriorComplex j L)
      (h.directProjection j) x := by
  have := h.free x
  have := finite_stalk L (r x) hf
  let D := S.presheaf.stalk (r x)
  let M := (stalk (r x)).obj L
  let ι := Module.Free.ChooseBasisIndex D M
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let b : Module.Basis ι D M := Module.Free.chooseBasis D M
  obtain ⟨v, hv, hspan, hr⟩ := h.lifts j p x hs b
  let c := h.coordinates j (r x)
  let f := ((r ≫ j).stalkMap x).hom
  let q := (j.stalkMap (r x)).hom
  have hker : Ideal.comap q (LinearMap.range (stalkForm (r x) l)) = RingHom.ker f := by
    unfold f
    rw [h.image, Scheme.Hom.stalkMap_comp]
    rfl
  have hk : RingHom.ker q ≤ RingHom.ker f := by
    rw [← hker]
    intro m hm
    exact Ideal.mem_comap.mpr ((RingHom.mem_ker.mp hm).symm ▸
      (LinearMap.range (stalkForm (r x) l)).zero_mem)
  have hq : Function.Surjective q := j.stalkMap_surjective (r x)
  have ht : Function.Surjective f := (r ≫ j).stalkMap_surjective x
  refine ⟨finsuppComplex _ v, c.comparison b v hv, finsuppComplex_projective _ v, ?_, ?_⟩
  · exact c.quasiIso_comparison b v hv f ht hq hker hspan hr
      (h.exact_directComplex j (j (r x)))
  · intro n
    exact c.isIso_comparison_projection b v hv f ht hq hk n (factorial_unit (j ≫ p) (r x) n)

include hf p h in
/-- For two closed immersions satisfying the first-neighborhood
kernel condition, assume the first has a tensor presentation of
finite type and the composite is between smooth schemes over a
characteristic-zero field. If the derived functors exist, the
derived self-intersection of the composite is formal. -/
theorem formal [HasDerivedPullbacks.{u}] [HasDerivedPushforwards.{u}]
    (hs : ∀ x : X, RingHom.ker (j.stalkMap (r x)).hom =
      RingHom.ker ((r ≫ j).stalkMap x).hom ^ 2) :
    IsFormal (selfIntersection (r ≫ j)) := by
  have := h.quasiIso_directAugmentation j
  refine isFormal_of_chainComparison (r ≫ j) (h.directProjection j) p
    (h.directAugmentation j) (h.differential_zero j) ?_ ?_
  · intro n
    exact ChainComplex.of_d _ (fun n => (0 : (exteriorComplex j L).X (n + 1) ⟶
      (exteriorComplex j L).X n)) n
  · exact fun x => h.chainComparison j p hf x (hs x)

end MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.TensorPresentation
