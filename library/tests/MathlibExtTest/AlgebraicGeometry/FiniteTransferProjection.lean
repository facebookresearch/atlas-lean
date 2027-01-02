/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FiniteTransferProjection

/-!
# Tests for the projection of the intersection of two finite correspondences

The two coordinates determine the projection and are read off the two correspondences. Over the
point, the projection is an isomorphism.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels

namespace MathlibExtTest.AlgebraicGeometry.FiniteTransferProjection

section

variable {k : Type} [Field k] {U X Y : SmoothScheme k} (g : Generator U X) (h : Generator X Y)

-- An importer finds finiteness by instance search.
example : IsFinite (finite_correspondence_projection k U X Y g h).map := inferInstance

-- The two coordinates determine the projection.
example (P : CompositionProjection g h) :
    P.map = (finite_correspondence_projection k U X Y g h).map :=
  pullback.hom_ext (P.fst_eq.trans (finite_correspondence_projection k U X Y g h).fst_eq.symm)
    (P.snd_eq.trans (finite_correspondence_projection k U X Y g h).snd_eq.symm)

-- The coordinate in `U` is that of the first correspondence.
example :
    (finite_correspondence_projection k U X Y g h).map ≫ pullback.fst U.scheme.hom Y.scheme.hom =
      pullback.fst (leftInclusion g) (rightInclusion h) ≫ pullback.fst g.presentation.inclusion _ ≫
        g.presentation.inclusion ≫ pullback.fst U.scheme.hom X.scheme.hom :=
  (finite_correspondence_projection k U X Y g h).fst_eq.trans
    (congrArg (pullback.fst (leftInclusion g) (rightInclusion h) ≫ ·)
      (pullback.condition_assoc _).symm)

-- The coordinate in `Y` is that of the second correspondence.
example :
    (finite_correspondence_projection k U X Y g h).map ≫ pullback.snd U.scheme.hom Y.scheme.hom =
      pullback.snd (leftInclusion g) (rightInclusion h) ≫ pullback.fst h.presentation.inclusion _ ≫
        h.presentation.inclusion ≫ pullback.snd X.scheme.hom Y.scheme.hom :=
  (finite_correspondence_projection k U X Y g h).snd_eq.trans
    (congrArg (pullback.snd (leftInclusion g) (rightInclusion h) ≫ ·)
      (pullback.condition_assoc _).symm)

end

-- The spectrum of `k` as a smooth scheme over `k`.
private noncomputable def point (k : Type) [Field k] : SmoothScheme k where
  scheme := Over.mk (𝟙 (Spec (.of k)))
  finiteType := inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of k))))
  quasiCompact := inferInstanceAs (QuasiCompact (𝟙 (Spec (.of k))))
  noetherian := inferInstanceAs (IsNoetherian (Spec (.of k)))
  smooth := inferInstanceAs (Smooth (𝟙 (Spec (.of k))))
  separated := inferInstanceAs (IsSeparated (𝟙 (Spec (.of k))))

private theorem isIso_of_isClosedImmersion {S Z : Scheme.{0}} [Subsingleton S] [IsReduced S]
    [Nonempty Z] (i : Z ⟶ pullback (𝟙 S) (𝟙 S)) (hi : IsClosedImmersion i) : IsIso i := by
  have : Surjective (i ≫ pullback.fst _ _) :=
    ⟨fun y ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ y⟩⟩
  have := isIso_of_isClosedImmersion_of_surjective (i ≫ pullback.fst (𝟙 S) (𝟙 S))
  exact IsIso.of_isIso_comp_right i (pullback.fst (𝟙 S) (𝟙 S))

private theorem isIso_of_comp_fst_eq {S Z W : Scheme.{0}} (a : Z ⟶ pullback (𝟙 S) (𝟙 S))
    (b : W ⟶ pullback (𝟙 S) (𝟙 S)) (ha : IsIso a) (hb : IsIso b)
    (m : pullback (pullback.snd a (pullback.fst (pullback.snd _ _) (pullback.fst _ _)))
      (pullback.snd b (pullback.snd (pullback.snd _ _) (pullback.fst _ _))) ⟶ pullback (𝟙 S) (𝟙 S))
    (hm : m ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.snd a _ ≫ pullback.fst _ _ ≫ pullback.fst _ _) : IsIso m := by
  have : IsIso (m ≫ pullback.fst _ _) := by rw [hm]; infer_instance
  exact IsIso.of_isIso_comp_right m (pullback.fst _ _)

variable (k : Type) [Field k]

-- The diagonal of the point is a finite correspondence from the point to itself.
example : Nonempty (Generator (point k) (point k)) :=
  let S : Scheme := Spec (.of k)
  ⟨⊤, ⟨{
    scheme := S
    inclusion := pullback.diagonal (𝟙 S)
    closed := inferInstanceAs (IsClosedImmersion (pullback.diagonal (𝟙 S)))
    finite := inferInstanceAs (IsFinite (pullback.diagonal (𝟙 S) ≫ pullback.fst (𝟙 S) (𝟙 S)))
    support_eq := (pullback.diagonal (𝟙 S)).surjective.range_eq
    component := ⟨(default : S), (Subsingleton.eq_univ_of_nonempty (α := S)
      (Set.range_nonempty _)).trans
        (Subsingleton.eq_univ_of_nonempty (α := S) connectedComponent_nonempty).symm⟩ }⟩⟩

-- Over the point, the projection of any two of them is an isomorphism.
example (g h : Generator (point k) (point k)) :
    IsIso (finite_correspondence_projection k _ _ _ g h).map :=
  isIso_of_comp_fst_eq (S := Spec (.of k)) _ _ (isIso_of_isClosedImmersion _ g.presentation.closed)
    (isIso_of_isClosedImmersion _ h.presentation.closed) _
    (finite_correspondence_projection k _ _ _ g h).fst_eq

end MathlibExtTest.AlgebraicGeometry.FiniteTransferProjection
