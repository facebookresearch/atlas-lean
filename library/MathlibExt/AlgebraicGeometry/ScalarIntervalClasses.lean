/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels

/-!
# Classes of scalar intervals

The augmentation of each term of a scalar frame is fully faithful on H⁰.
The preimage of the scalar identity therefore gives compatible isomorphisms
between all its objects. We apply this to the faces of moduli simplices.
-/

open CategoryTheory Opposite
open MathlibExt.DGSource DGHomotopyCategory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open scoped Simplicial

universe u

noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels

variable {k : Type u} [CommRing k] {R : DGFrame k (oppositeCategory (scalarCategory k))}
  {r : ScalarFramePoint R} {I : ScalarFrameInterval r}

set_option backward.isDefEq.respectTransparency false

/-- Lift the identity by `Functor.preimageIso` along the augmentation on H⁰. -/
private def scalarFrameIso (R : DGFrame k (oppositeCategory (scalarCategory k)))
    (n : SimplexCategory) (x y : R.diagram.obj n) : of k x ≅ of k y :=
  letI := (R.augmentation_weak n).isEquivalence_mapDGHomotopyCategory
  (R.augmentation.app n).mapDGHomotopyCategory.preimageIso
    (Iso.refl (of k (C := oppositeCategory (scalarCategory k)) (op PUnit.unit)))

/-- The composition law is `Functor.preimage_comp` applied to scalar identities. -/
private lemma scalarFrameIso_comp (n : SimplexCategory) (x y z : R.diagram.obj n) :
    (scalarFrameIso R n x y).hom ≫ (scalarFrameIso R n y z).hom =
      (scalarFrameIso R n x z).hom := by
  have := (R.augmentation_weak n).isEquivalence_mapDGHomotopyCategory
  simp only [scalarFrameIso, Functor.preimageIso_hom, ← Functor.preimage_comp, Iso.refl_hom]
  congr 1
  exact Category.id_comp (𝟙 (of k (C := oppositeCategory (scalarCategory k)) (op PUnit.unit)))

private lemma intervalClass (I : ScalarFrameInterval r) {n : SimplexCategory}
    (φ : ⦋1⦌ ⟶ n) :
    homOf k ((R.diagram.map φ).dgMap 0 I.arrow)
      ((R.diagram.map φ).dgMap_mem_dgCycles ((mem_dgCycles k).mpr I.closed)) =
      (scalarFrameIso R n ((R.diagram.map φ).obj (frameEndpoint r 0))
        ((R.diagram.map φ).obj (frameEndpoint r 1))).hom := by
  have := (R.augmentation_weak n).isEquivalence_mapDGHomotopyCategory
  apply (R.augmentation.app n).mapDGHomotopyCategory.map_injective
  rw [EnrichedFunctor.mapDGHomotopyCategory_map_homOf, scalarFrameIso,
    Functor.preimageIso_hom, Functor.map_preimage]
  have h : (R.diagram.map φ).comp (Cochains k) (R.augmentation.app n) =
      R.augmentation.app ⦋1⦌ := by
    simpa only [Functor.const_obj_map, Category.comp_id] using! R.augmentation.naturality φ
  have he := congrArg (fun G : R.diagram.obj ⦋1⦌ ⟶ oppositeCategory (scalarCategory k) =>
    (G.dgMap 0 I.arrow : DGHom k 0 (C := oppositeCategory (scalarCategory k))
      (op PUnit.unit) (op PUnit.unit))) h
  rw [EnrichedFunctor.comp_dgMap] at he
  have hi := he.trans (eq_of_heq I.augmentation)
  refine Eq.trans ?_ (homOf_dgId k (C := oppositeCategory (scalarCategory k)) (op PUnit.unit))
  congr 1

namespace ScalarFrameEdgeMaps

variable {N : ShuffleAlgebraFunctor k} {S : AffineScalarSystem N} {P : StrictPerfectSystem N S}
  {A : CommAlgCat.{u} k} (F : ScalarFrameEdgeMaps I P A)
  {x y z : ((underivedModuliFunctor R P).obj A) _⦋0⦌}

/-- Apply `DGHomotopyCategory.homOf` to the normalized module map of a moduli edge
over the ordinary algebra `A`. -/
@[expose] public def edgeClass (e : SSet.Edge x y) :
    of k (vertexModule r P A x) ⟶ of k (vertexModule r P A y) :=
  homOf k (F.map e) ((mem_dgCycles k).mpr (F.closed e))

private lemma face (e : SSet.Edge x y) {n : SimplexCategory}
    (s : ((underivedModuliFunctor R P).obj A).obj (op n)) (φ : ⦋1⦌ ⟶ n)
    (h : ((underivedModuliFunctor R P).obj A).map φ.op s = e.edge)
    (a b : R.diagram.obj n)
    (ha : (R.diagram.map φ).obj (frameEndpoint r 0) = a)
    (hb : (R.diagram.map φ).obj (frameEndpoint r 1) = b) :
    let G := s.comp (Cochains k) ((P.realization (ordinaryAlgebras.obj A)).comp (Cochains k)
      (perfectToRaw (coefficientCategory N (ordinaryAlgebras.obj A))))
    of k (vertexModule r P A x) = of k (G.obj a) ∧
    of k (vertexModule r P A y) = of k (G.obj b) ∧
    HEq (F.edgeClass e) (G.mapDGHomotopyCategory.map (scalarFrameIso R n a b).hom) := by
  subst a b
  intro G
  have hx : vertexModule r P A x = G.obj ((R.diagram.map φ).obj (frameEndpoint r 0)) := by
    rw [← e.src_eq, ← h]
    unfold SimplicialObject.δ
    rw [SimplexCategory.δ_one_eq_const]
    rfl
  have hy : vertexModule r P A y = G.obj ((R.diagram.map φ).obj (frameEndpoint r 1)) := by
    rw [← e.tgt_eq, ← h]
    unfold SimplicialObject.δ
    rw [SimplexCategory.δ_zero_eq_const]
    rfl
  refine ⟨congrArg (of k) hx, congrArg (of k) hy, ?_⟩
  rw [← intervalClass I φ, EnrichedFunctor.mapDGHomotopyCategory_map_homOf]
  have he := F.normalized e
  rw [← h] at he
  have hm : HEq (F.map e) (G.dgMap 0 ((R.diagram.map φ).dgMap 0 I.arrow)) := by
    dsimp only [G]
    rw [EnrichedFunctor.comp_dgMap]
    change HEq (F.map e) (frameEdgeModuleImage I P A
      ((R.diagram.map φ).comp (Cochains k) s)) at he
    unfold frameEdgeModuleImage at he
    rw [EnrichedFunctor.comp_dgMap _ s] at he
    exact he
  unfold edgeClass
  congr!

/-- For every moduli edge the normalized map is invertible in the H⁰ category of modules. -/
public theorem isIso_edgeClass (e : SSet.Edge x y) : IsIso (F.edgeClass e) := by
  obtain ⟨hx, hy, he⟩ := F.face e e.edge (𝟙 ⦋1⦌)
    (by rw [op_id, CategoryTheory.Functor.map_id]; rfl) (frameEndpoint r 0) (frameEndpoint r 1)
    (by rw [CategoryTheory.Functor.map_id]; rfl) (by rw [CategoryTheory.Functor.map_id]; rfl)
  rw [(conj_eqToHom_iff_heq _ _ hx hy).mpr he]
  infer_instance

/-- On every moduli two-simplex over `A`, the H⁰ classes of the normalized module maps
on faces 2 and 0 compose to the class on face 1. -/
public theorem edgeClass_comp {e : SSet.Edge x y} {f : SSet.Edge y z} {g : SSet.Edge x z}
    (t : e.CompStruct f g) : F.edgeClass e ≫ F.edgeClass f = F.edgeClass g := by
  let v (i : Fin 3) := (R.diagram.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)).obj r.point
  have hv (i : Fin 3) (j : Fin 2) :
      (R.diagram.map (SimplexCategory.δ i)).obj (frameEndpoint r j) =
        v ((SimplexCategory.δ i).toOrderHom j) := by
    change (R.diagram.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) ≫
      R.diagram.map (SimplexCategory.δ i)).obj r.point = _
    rw [← Functor.map_comp, SimplexCategory.const_comp]
  obtain ⟨hx, hy, he⟩ := F.face e t.simplex (SimplexCategory.δ 2) t.d₂ (v 0) (v 1)
    (hv 2 0) (hv 2 1)
  obtain ⟨_, hz, hf⟩ := F.face f t.simplex (SimplexCategory.δ 0) t.d₀ (v 1) (v 2)
    (hv 0 0) (hv 0 1)
  obtain ⟨_, _, hg⟩ := F.face g t.simplex (SimplexCategory.δ 1) t.d₁ (v 0) (v 2)
    (hv 1 0) (hv 1 1)
  have h := heq_comp hx hy hz he hf
  rw [← Functor.map_comp, scalarFrameIso_comp] at h
  exact eq_of_heq (h.trans hg.symm)

end ScalarFrameEdgeMaps

end MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels
