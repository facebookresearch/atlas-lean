/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BettiKunneth.Stalks
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Restriction of a rational sheaf to a closed subset

For a closed subset `S` of a space, the functor `restr S` sends a sheaf `F` to the direct image of
its inverse image on `S`. The result has the stalks of `F` at the points of `S` and zero stalks
outside. The functor is exact and receives a morphism `toRestr S` from the identity.

The predicate `IsRestr q S` says that a morphism `q : F ⟶ F'` is an isomorphism on the stalks at the
points of `S`, and that `F'` has zero stalks outside `S`. Unlike the functor `restr S` itself, it is
visibly stable under inverse images.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BettiKunneth

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes

/- The preadditive structure underlying the abelian structure is the one `Ext` uses. -/
attribute [local instance high] CategoryTheory.Abelian.toPreadditive

variable {Z W : TopCat.{0}}

/-- A morphism `q : F ⟶ F'` restricts `F` to the set `S` when it is an isomorphism on the stalks
at the points of `S` and `F'` has zero stalks outside `S`. -/
structure IsRestr {F F' : RationalSheaf Z} (q : F ⟶ F') (S : Set Z) : Prop where
  /-- The morphism is an isomorphism on the stalks at the points of `S`. -/
  iso : ∀ z ∈ S, IsIso ((st z).map q)
  /-- The target has zero stalks outside `S`. -/
  zero : ∀ z ∉ S, IsZero ((st z).obj F')

namespace IsRestr

variable {F F' F'' G : RationalSheaf Z} {q : F ⟶ F'} {S S' : Set Z}

/-- A restriction morphism is an epimorphism. -/
theorem epi (h : IsRestr q S) : Epi q := by
  apply epi_of_st
  intro z
  by_cases hz : z ∈ S
  · have := h.iso z hz
    infer_instance
  · exact (h.zero z hz).epi _

/-- A morphism to a sheaf supported on `S` factors through the restriction to `S`. -/
theorem exists_desc (h : IsRestr q S) (g : F ⟶ G) (hG : ∀ z ∉ S, IsZero ((st z).obj G)) :
    ∃ g' : F' ⟶ G, q ≫ g' = g := by
  have := h.epi
  refine ⟨Abelian.epiDesc q g ?_, Abelian.comp_epiDesc _ _ _⟩
  apply hom_ext_st
  intro z
  by_cases hz : z ∈ S
  · have := h.iso z hz
    have h0 : (st z).map (kernel.ι q) = 0 := by
      rw [← cancel_mono ((st z).map q), ← Functor.map_comp, kernel.condition, zero_comp,
        Functor.map_zero]
    rw [Functor.map_comp, h0, zero_comp, Functor.map_zero]
  · exact (hG z hz).eq_of_tgt _ _

/-- The inverse image along `f` of a restriction to `S` is a restriction to the preimage of `S`. -/
theorem pullback (h : IsRestr q S) (f : W ⟶ Z) :
    IsRestr ((pb f).map q) (f ⁻¹' S) where
  iso w hw := by
    have := h.iso (f w) hw
    exact (NatIso.isIso_map_iff (stPull f w) q).mp this
  zero w hw := (h.zero (f w) hw).of_iso ((stPull f w).symm.app F')

/-- If `q` restricts `F` to `S` and `q ≫ r` restricts it to a smaller set `S'`, then `r` restricts
to `S'`. -/
theorem of_comp_eq (h : IsRestr q S) {q' : F ⟶ F''} (h' : IsRestr q' S') (hS : S' ⊆ S)
    {r : F' ⟶ F''} (hr : q ≫ r = q') : IsRestr r S' where
  iso z hz := by
    have := h.iso z (hS hz)
    have h2 := h'.iso z hz
    rw [← hr, Functor.map_comp] at h2
    exact IsIso.of_isIso_comp_left ((st z).map q) _
  zero := h'.zero

end IsRestr

/-- The inclusion of a subset, as a morphism of topological spaces. -/
def incl (S : Set Z) : TopCat.of S ⟶ Z := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

private theorem range_incl (S : Set Z) : Set.range (incl S) = S := Subtype.range_val

/-- For a closed embedding `f`, the unit from `F` to the direct image of its inverse image restricts
`F` to the range of `f`. -/
theorem isRestr_unit (f : W ⟶ Z) (hf : Topology.IsClosedEmbedding f) (F : RationalSheaf Z) :
    IsRestr ((pbAdj f).unit.app F) (Set.range f) where
  iso := by
    rintro _ ⟨w, rfl⟩
    exact isIso_st_unit f hf.isInducing F w
  zero z hz := isZero_st_pf f hf.isClosed_range subset_rfl hz _

/-- Direct image along a closed embedding preserves finite colimits. -/
theorem pf_preservesFiniteColimits (f : W ⟶ Z) (hf : Topology.IsClosedEmbedding f) :
    PreservesFiniteColimits (pf f) := by
  have hl : PreservesFiniteLimits (pf f) := inferInstance
  rw [Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi]
  intro S hS
  refine ⟨((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mp hl S hS).1, ?_⟩
  have := hS.epi_g
  apply epi_of_st
  intro z
  by_cases hz : z ∈ Set.range f
  · obtain ⟨w, rfl⟩ := hz
    have h1 (G : RationalSheaf W) : IsIso (stPush f w G) :=
      TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing (ModuleCat.{0} ℚ)
        hf.isInducing G.obj w
    have h2 := stPush_naturality f w S.g
    have h3 : (st (f w)).map ((pf f).map S.g) =
        stPush f w S.X₂ ≫ (st w).map S.g ≫ inv (stPush f w S.X₃) := by
      rw [← Category.assoc, ← h2, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    change Epi ((st (f w)).map ((pf f).map S.g))
    rw [h3]
    infer_instance
  · exact (isZero_st_pf f hf.isClosed_range subset_rfl hz _).epi _

/-- Restriction of rational sheaves to a closed subset, extended by zero: the direct image of the
inverse image along the inclusion. -/
def restr (S : Closeds Z) : RationalSheaf Z ⥤ RationalSheaf Z :=
  pb (incl (S : Set Z)) ⋙ pf (incl (S : Set Z))

/-- The morphism from a sheaf to its restriction to a closed subset, given by the unit of the
adjunction between inverse and direct image. -/
def toRestr (S : Closeds Z) : 𝟭 (RationalSheaf Z) ⟶ restr S := (pbAdj (incl (S : Set Z))).unit

private theorem isClosedEmbedding_incl (S : Closeds Z) :
    Topology.IsClosedEmbedding (incl (S : Set Z)) := S.isClosed.isClosedEmbedding_subtypeVal

/-- The morphism from a sheaf to its restriction to a closed subset `S` restricts it to `S`. -/
theorem isRestr_toRestr (S : Closeds Z) (F : RationalSheaf Z) :
    IsRestr ((toRestr S).app F) (S : Set Z) := by
  have h := isRestr_unit (incl (S : Set Z)) (isClosedEmbedding_incl S) F
  rwa [range_incl] at h

/-- Restriction to a closed subset preserves finite limits. -/
instance restr_preservesFiniteLimits (S : Closeds Z) : PreservesFiniteLimits (restr S) :=
  have := pf_preservesFiniteLimits (incl (S : Set Z))
  have := pb_preservesFiniteLimits (incl (S : Set Z))
  comp_preservesFiniteLimits (pb (incl (S : Set Z))) _

/-- Restriction to a closed subset preserves finite colimits. -/
instance restr_preservesFiniteColimits (S : Closeds Z) : PreservesFiniteColimits (restr S) :=
  have := pf_preservesFiniteColimits _ (isClosedEmbedding_incl S)
  have := pb_preservesFiniteColimits (incl (S : Set Z))
  comp_preservesFiniteColimits (pb (incl (S : Set Z))) _

/-- Restriction to a closed subset is additive. -/
instance restr_additive (S : Closeds Z) : (restr S).Additive :=
  Functor.additive_of_preserves_binary_products _

end MathlibExt.AlgebraicGeometry.BettiKunneth
