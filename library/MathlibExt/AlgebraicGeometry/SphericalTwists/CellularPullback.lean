/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.TensorSheaf
public import MathlibExt.Algebra.Homology.DerivedCategory.DerivedAdjunction

/-!
# Pullback of cellular complexes of module sheaves

The termwise pullback along a morphism of schemes preserves the complexes of module sheaves that are
cellular for the module sheaves representing sections (`cell_pullback`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MorphismProperty Opposite
  TopologicalSpace AlgebraicGeometry
open scoped ZeroObject

universe u

namespace MathlibExt.AlgebraicGeometry.CellularPullback

open FourierMukai SectionExt CellularResolution

noncomputable section

variable {X Y : Scheme.{u}} (q : Y ⟶ X)

-- The generators.
abbrev GG (X : Scheme.{u}) : X.Opens → X.Modules := fun V => Zf V

-- Sections of a direct image.
def secPush (V : X.Opens) (F : Y.Modules) :
    (Zf V ⟶ (Scheme.Modules.pushforward q).obj F) ≃ (Zf (q ⁻¹ᵁ V) ⟶ F) :=
  (secEquiv V ((Scheme.Modules.pushforward q).obj F)).trans (secEquiv (q ⁻¹ᵁ V) F).symm

lemma secPush_comp (V : X.Opens) {F G : Y.Modules} (x : Zf V ⟶ (Scheme.Modules.pushforward q).obj F)
    (g : F ⟶ G) : secPush q V G (x ≫ (Scheme.Modules.pushforward q).map g) =
      secPush q V F x ≫ g := by
  apply (secEquiv (q ⁻¹ᵁ V) G).injective
  rw [secEquiv_comp]
  refine (Equiv.apply_symm_apply _ _).trans ((secEquiv_comp _ _).trans ?_)
  exact congrArg (g.app (q ⁻¹ᵁ V)) (Equiv.apply_symm_apply (secEquiv (q ⁻¹ᵁ V) F) _).symm

lemma secPush_zero (V : X.Opens) (F : Y.Modules) : secPush q V F 0 = 0 := by
  have h1 := secPush_comp q V (0 : Zf V ⟶ (Scheme.Modules.pushforward q).obj F) (0 : F ⟶ F)
  rwa [comp_zero, zero_comp] at h1

-- Direct images preserve the lifting property.
lemma rlp_pushforward {E B : Cochains Y} {p : E ⟶ B} (hp : (gens (GG Y)).rlp p) :
    (gens (GG X)).rlp
      (((Scheme.Modules.pushforward q).mapHomologicalComplex (ComplexShape.up ℤ)).map p) := by
  apply rlp_of_exists_lift
  intro V n a b ha hab
  change Zf V ⟶ (Scheme.Modules.pushforward q).obj (E.X (n + 1)) at a
  change Zf V ⟶ (Scheme.Modules.pushforward q).obj (B.X n) at b
  have ha' : a ≫ (Scheme.Modules.pushforward q).map (E.d (n + 1) (n + 2)) = 0 := ha
  have hab' : a ≫ (Scheme.Modules.pushforward q).map (p.f (n + 1)) =
    b ≫ (Scheme.Modules.pushforward q).map (B.d n (n + 1)) := hab
  obtain ⟨e, h1, h2⟩ := exists_lift_of_rlp (GG Y) hp (q ⁻¹ᵁ V) n (secPush q V _ a)
    (secPush q V _ b) (by rw [← secPush_comp, ha', secPush_zero])
    (by rw [← secPush_comp, ← secPush_comp, hab'])
  refine ⟨(secPush q V _).symm e, ?_, ?_⟩
  · apply (secPush q V _).injective
    exact (secPush_comp q V _ _).trans (by rw [Equiv.apply_symm_apply, h1])
  · apply (secPush q V _).injective
    exact (secPush_comp q V _ _).trans (by rw [Equiv.apply_symm_apply, h2])

/-- **Pullback preserves cellular complexes.** Let `q : Y ⟶ X` be a morphism of schemes. If a
cochain complex `K` of module sheaves on `X` is cellular for the module sheaves representing
sections over the open subsets of `X`, then its termwise pullback is cellular for the module sheaves
representing sections over the open subsets of `Y`. -/
theorem cell_pullback {K : Cochains X} (hK : Cell (GG X) K) :
    Cell (GG Y)
      (((Scheme.Modules.pullback q).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  let Q := (Scheme.Modules.pullback q).mapHomologicalComplex (ComplexShape.up ℤ)
  let P := (Scheme.Modules.pushforward q).mapHomologicalComplex (ComplexShape.up ℤ)
  let adj : Q ⊣ P := DerivedAdjunction.adjC (Scheme.Modules.pullbackPushforwardAdjunction q)
  intro E B p hp
  have h1 : HasLiftingProperty (0 : (0 : Cochains X) ⟶ K) (P.map p) := hK _ (rlp_pushforward q hp)
  have h2 : HasLiftingProperty (Q.map (0 : (0 : Cochains X) ⟶ K)) p :=
    (adj.hasLiftingProperty_iff _ _).2 h1
  have h3 : IsZero (Q.obj (0 : Cochains X)) := Q.map_isZero (isZero_zero _)
  have e : CategoryTheory.Arrow.mk (Q.map (0 : (0 : Cochains X) ⟶ K)) ≅
      CategoryTheory.Arrow.mk (0 : (0 : Cochains Y) ⟶ Q.obj K) :=
    Arrow.isoMk (h3.iso (isZero_zero _)) (Iso.refl _) (h3.eq_of_src _ _)
  exact HasLiftingProperty.of_arrow_iso_left e p

end

end MathlibExt.AlgebraicGeometry.CellularPullback
