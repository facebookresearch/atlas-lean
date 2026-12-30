/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.PrimeToEllAlterations
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.RegularRationalFunctions

@[expose] public noncomputable section

/-!
# Specialization of rational functions along a morphism of integral schemes
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory TopologicalSpace Opposite
open _root_.AlgebraicGeometry

universe u

variable {C Y : Scheme.{u}} [IsIntegral C] [IsIntegral Y] (q : C ⟶ Y)

-- The image of the generic point of `C`.
abbrev genImage : Y := q.base (genericPoint C)

omit [_root_.AlgebraicGeometry.IsIntegral Y] in
-- An open set meets the image of the generic point when its preimage is nonempty.
theorem genImage_mem {O : Y.Opens} (h : Nonempty (q ⁻¹ᵁ O)) : genImage q ∈ O := by
  obtain ⟨⟨c, hc⟩⟩ := h
  have : genericPoint C ∈ q ⁻¹ᵁ O :=
    ((genericPoint_spec C).mem_open_set_iff (q ⁻¹ᵁ O).isOpen).mpr ⟨c, trivial, hc⟩
  exact this

-- A point in every nonempty open is the generic point.
theorem genImage_eq (h : ∀ O : Y.Opens, Nonempty O → genImage q ∈ O) :
    genImage q = genericPoint Y := by
  symm
  apply (genericPoint_spec Y).eq
  change closure {genImage q} = Set.univ
  refine Set.eq_univ_of_forall fun y ↦ mem_closure_iff.mpr fun U hU hy ↦ ?_
  exact ⟨_, h ⟨U, hU⟩ ⟨⟨y, hy⟩⟩, rfl⟩

-- The map on the generic stalk takes the germ of a section to the germ of its pullback.
theorem genericFieldMap_germ (h : genImage q = genericPoint Y) {W : Y.Opens}
    (hW : genericPoint Y ∈ W) (f : Γ(Y, W)) :
    PrimeToEllAlterations.genericFieldMap q h (Y.presheaf.germ W _ hW f) =
      C.presheaf.germ (q ⁻¹ᵁ W) _ (show genImage q ∈ W from h ▸ hW) (q.app W f) := by
  have h' : genImage q ∈ W := h ▸ hW
  have he (y : Y) (hy : y ∈ W) (e : y = genImage q) :
      eqToHom (congrArg (fun z : Y ↦ Y.presheaf.stalk z) e) (Y.presheaf.germ W y hy f) =
        Y.presheaf.germ W (genImage q) h' f := by
    subst y
    rfl
  rw [PrimeToEllAlterations.genericFieldMap, CategoryTheory.comp_apply, he _ _ h.symm,
    Scheme.Hom.germ_stalkMap_apply]

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
