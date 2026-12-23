/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPathContraction
public import MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPathFibration
public import MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.ReplacementWeakEquivalence

/-!
# Weak equivalences with cofibrant target

The mapping path endpoint is weakly equivalent to the original algebra map. If that map
is weak and the target is cofibrant, lifting its identity gives a right inverse up to an
algebra homotopy. This inverse is itself weak.
-/

@[expose] public noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPath

open CategoryTheory SimplexCategory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open scoped Simplicial
open SSet TopCat
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

variable {k : Type u} [CommRing k] {A B : SAlg k} (f : A ⟶ B)

private def track : Homotopy (down f ≫ f) (finish f) where
  app n t := CommAlgCat.ofHom (sample f n (𝟙 n) (SSet.stdSimplex.objEquiv t))
  naturality {n m} θ t := by
    apply CommAlgCat.hom_ext
    ext1 z
    change z.1.2 m (θ ≫ 𝟙 _) _ = (B.map θ).hom (z.1.2 n (𝟙 _) (SSet.stdSimplex.objEquiv t))
    rw [z.2.1, Category.id_comp, Category.comp_id]
    rfl
  zero n := by
    apply CommAlgCat.hom_ext
    ext1 z
    exact (z.2.2 n (𝟙 n)).trans (ConcreteCategory.congr_hom (B.map_id n) _)
  one _ := rfl

private abbrev topFunctor (k : Type u) [CommRing k] := underlying k ⋙ SSet.toTop

private theorem down_weak : AlgebraWeakEquivalence (down f) := by
  let G := topFunctor k
  have hl := (contract f).realize
  change (G.map (down f ≫ stationary f)).hom.Homotopic (G.map (𝟙 _)).hom at hl
  rw [G.map_comp, G.map_id] at hl
  have hr : G.map (stationary f) ≫ G.map (down f) = 𝟙 _ := by
    rw [← G.map_comp, stationary_down, G.map_id]
  apply IsWeakHomotopyEquivalence.ofEquiv (X := G.obj (obj f)) (Y := G.obj A)
    ⟨(G.map (down f)).hom, (G.map (stationary f)).hom, hl, ?_⟩
  change (G.map (stationary f) ≫ G.map (down f)).hom.Homotopic (ContinuousMap.id _)
  rw [hr]
  exact .refl _

private theorem finish_trivial (hf : AlgebraWeakEquivalence f) :
    IsAlgebraTrivialFibration (finish f) :=
  ⟨finish_fibration f, (IsWeakHomotopyEquivalence.homotopic_iff (track f).realize).mp
    ((alg_comp_weak_iff f hf).mpr (down_weak f))⟩

/-- A weak algebra map to a cofibrant algebra has a weak right inverse up to homotopy. -/
theorem right_inverse_up_to_homotopy (hf : AlgebraWeakEquivalence f) (hB : IsAlgebraCofibrant B) :
    ∃ g : B ⟶ A, AlgebraWeakEquivalence g ∧ Nonempty (Homotopy (g ≫ f) (𝟙 B)) := by
  obtain ⟨s, hs⟩ := hB _ _ (finish f) (finish_trivial f hf) (𝟙 B)
  let g := s ≫ down f
  have h : Homotopy (g ≫ f) (𝟙 B) := {
    app n t := s.app n ≫ (track f).app n t
    naturality θ t := by
      rw [← Category.assoc, s.naturality, Category.assoc, (track f).naturality, Category.assoc]
    zero n := by
      rw [(track f).zero]
      rfl
    one n := by
      rw [(track f).one]
      exact NatTrans.congr_app hs n }
  refine ⟨g, (alg_comp_weak_iff (f := g) f hf).mp ?_, ⟨h⟩⟩
  apply (IsWeakHomotopyEquivalence.homotopic_iff h.realize).mpr
  change IsWeakHomotopyEquivalence ((topFunctor k).map (𝟙 B))
  rw [(topFunctor k).map_id]
  exact IsWeakHomotopyEquivalence.ofEquiv (X := (topFunctor k).obj B)
      (Y := (topFunctor k).obj B) (.refl _)

end MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPath
