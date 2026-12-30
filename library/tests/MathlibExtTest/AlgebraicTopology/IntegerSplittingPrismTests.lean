/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialObject.ConstantSourcePrism
import MathlibExt.AlgebraicTopology.SimplicialObject.SplittingZeroIso
import MathlibExt.AlgebraicTopology.SimplicialObject.SplittingDegreeOne
import MathlibExt.AlgebraicTopology.SimplicialObject.SplittingPrismFaceDescent
import Mathlib.AlgebraicTopology.SimplicialSet.Splitting
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Tactic.FinCases

/-!
# Integer generators in splitting descent and simplicial homotopies

The free integer module on Δ[1] inherits its actual nondegenerate splitting through the
free-forgetful adjunction. The degree-one descendant has value two on a degenerate vertex and
three on the nondegenerate edge. Descended prism operators have nonzero value one, and their
face equations construct the native simplicial homotopy bridge.

Separately, the actual nondegenerate integer edge constructs a constant-source homotopy
between distinct vertex maps. Its degree-zero prism is the edge generator, not the zero map.
The coefficient category ModuleCat.{0} ℤ has object universe 1 and morphism universe 0.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.SimplicialObject Opposite
open scoped Simplicial

namespace MathlibExtTest.AlgebraicTopology.IntegerSplittingPrismTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev F : Type ⥤ C := ModuleCat.free ℤ

local instance : F.IsLeftAdjoint := (ModuleCat.adj ℤ).isLeftAdjoint

private abbrev T : SSet.{0} := Δ[1]
private abbrev P : SimplicialObject C := T ⋙ F
private abbrev Q : SimplicialObject C := (SimplicialObject.const C).obj Z
private abbrev split : P.Splitting := T.splitting.map F

/-- The actual free-module descendant which sends each generator to the integer one. -/
private def sumMap (A : Type) : F.obj A ⟶ Z :=
  ModuleCat.freeDesc (R := ℤ) (X := A) (M := Z) (↾fun _ : A => (1 : ℤ))

private lemma sumMap_unit (A : Type) (a : A) :
    (sumMap A).hom (ModuleCat.freeMk (R := ℤ) a) = (1 : ℤ) :=
  ModuleCat.freeDesc_apply (R := ℤ) (X := A) (M := Z) (↾fun _ : A => (1 : ℤ)) a

private lemma sumMap_natural {A B : Type} (f : A ⟶ B) :
    F.map f ≫ sumMap B = sumMap A := by
  apply ModuleCat.free_hom_ext
  intro a
  change (sumMap B).hom ((F.map f).hom (ModuleCat.freeMk (R := ℤ) a)) =
    (sumMap A).hom (ModuleCat.freeMk (R := ℤ) a)
  rw [ModuleCat.free_map_apply]
  exact (sumMap_unit B (f a)).trans (sumMap_unit A a).symm

private def augmentation : P ⟶ Q where
  app Δ := sumMap (T.obj Δ)
  naturality {Δ Δ'} θ := by
    change F.map (T.map θ) ≫ sumMap (T.obj Δ') = sumMap (T.obj Δ) ≫ 𝟙 Z
    exact (sumMap_natural (T.map θ)).trans (Category.comp_id _).symm

private def prescribed (n : ℕ) (_ : Fin (n + 1)) :
    split.N n ⟶ Q.obj (op ⦋n + 1⦌) := sumMap (T.splitting.N n)

private lemma prism_is_sum {n : ℕ} (i : Fin (n + 1)) :
    split.prismDegree prescribed i = sumMap (T.obj (op ⦋n⦌)) := by
  apply split.hom_ext'
  intro a
  rw [split.prismDegree_summand, split.cofan_inj_eq]
  change sumMap (T.splitting.N a.1.unop.len) ≫ 𝟙 Z =
    (F.map (T.splitting.ι a.1.unop.len) ≫ F.map (T.map a.e.op)) ≫
      sumMap (T.obj (op ⦋n⦌))
  rw [Category.comp_id, Category.assoc, sumMap_natural (T.map a.e.op)]
  exact (sumMap_natural (T.splitting.ι a.1.unop.len)).symm

private lemma face_augmentation {n : ℕ} (i : Fin (n + 2)) :
    P.δ i ≫ sumMap (T.obj (op ⦋n⦌)) = sumMap (T.obj (op ⦋n + 1⦌)) :=
  sumMap_natural (T.δ i)

private theorem faceLaws (d : ℕ) :
    SplittingPrismFaceDescent.Faces split prescribed augmentation augmentation d where
  zero := by
    rw [prism_is_sum]
    exact Category.comp_id _
  last := by
    rw [prism_is_sum]
    exact Category.comp_id _
  early r hr j hj := by
    simp only [prism_is_sum]
    exact (Category.comp_id _).trans
      (face_augmentation (n := d) (⟨j, by omega⟩ : Fin (d + 2))).symm
  late _ j _ hj' := by
    simp only [prism_is_sum]
    exact (Category.comp_id _).trans
      (face_augmentation (n := d) (⟨j - 1, by omega⟩ : Fin (d + 2))).symm
  middle _ _ := by simp only [prism_is_sum]

private def splitHomotopy : SimplicialObject.Homotopy augmentation augmentation :=
  SplittingPrismFaceDescent.toHomotopy split prescribed augmentation augmentation
    (by rw [prism_is_sum]; exact Category.comp_id _)
    (by rw [prism_is_sum]; exact Category.comp_id _) fun d =>
      have h := faceLaws d
      ⟨by rw [h.zero], by rw [h.last], fun r hr j hj => by rw [h.early r hr j hj],
        fun r j hj hj' => by rw [h.late r j hj hj'], fun r hr => by rw [h.middle r hr]⟩

private abbrev vertexMap : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (1 : Fin 2)
private abbrev otherVertexMap : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (0 : Fin 2)
private abbrev vertex : T.obj (op ⦋0⦌) := SSet.stdSimplex.objEquiv.symm vertexMap
private abbrev otherVertex : T.obj (op ⦋0⦌) := SSet.stdSimplex.objEquiv.symm otherVertexMap
private abbrev edge : T.obj (op ⦋1⦌) := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

private def vertexN : T.splitting.N 0 := by
  change T.nonDegenerate 0
  exact ⟨vertex, (SSet.stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono vertexMap).mpr
    (by infer_instance)⟩

private def edgeN : T.splitting.N 1 := by
  change T.nonDegenerate 1
  exact ⟨edge, SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1⟩

private abbrev vertexElement : P.obj (op ⦋0⦌) := ModuleCat.freeMk (R := ℤ) vertex
private abbrev otherVertexElement : P.obj (op ⦋0⦌) := ModuleCat.freeMk (R := ℤ) otherVertex
private abbrev edgeElement : P.obj (op ⦋1⦌) := ModuleCat.freeMk (R := ℤ) edge

private lemma inclusion_vertex :
    (split.ι 0).hom (ModuleCat.freeMk (R := ℤ) vertexN) = vertexElement :=
  ModuleCat.free_map_apply (R := ℤ) (T.splitting.ι 0) vertexN

private lemma inclusion_edge :
    (split.ι 1).hom (ModuleCat.freeMk (R := ℤ) edgeN) = edgeElement :=
  ModuleCat.free_map_apply (R := ℤ) (T.splitting.ι 1) edgeN

private def old : split.N 0 ⟶ Z := (2 : ℕ) • sumMap (T.splitting.N 0)
private def new : split.N 1 ⟶ Z := (3 : ℕ) • sumMap (T.splitting.N 1)

private lemma scaled_sum_unit (n : ℕ) (A : Type) (a : A) :
    (n • sumMap A).hom (ModuleCat.freeMk (R := ℤ) a) = (n : ℤ) := by
  rw [ModuleCat.hom_nsmul, LinearMap.smul_apply]
  exact (congrArg (fun x : ℤ => n • x) (sumMap_unit A a)).trans
    (by simp only [nsmul_eq_mul, mul_one])

private abbrev degenerateVertex : P.obj (op ⦋1⦌) := (P.σ (0 : Fin 1)).hom vertexElement

private lemma old_value : (split.oneDesc old new).hom degenerateVertex = (2 : ℤ) := by
  let v : split.N 0 := ModuleCat.freeMk (R := ℤ) (X := T.splitting.N 0) vertexN
  have h : ((split.ι 0 ≫ P.σ (0 : Fin 1)) ≫ split.oneDesc old new) v = old.hom v :=
    congrArg (fun f : split.N 0 ⟶ Z => f v) (split.oneDesc_old old new)
  have hc : ((split.ι 0 ≫ P.σ (0 : Fin 1)) ≫ split.oneDesc old new) v =
      (split.oneDesc old new).hom ((P.σ (0 : Fin 1)).hom ((split.ι 0).hom v)) :=
    (ModuleCat.comp_apply (split.ι 0 ≫ P.σ (0 : Fin 1)) (split.oneDesc old new) v).trans
      (congrArg (split.oneDesc old new).hom
        (ModuleCat.comp_apply (split.ι 0) (P.σ (0 : Fin 1)) v))
  have hi : (split.ι 0).hom v = vertexElement := inclusion_vertex
  have hs : (split.oneDesc old new).hom degenerateVertex =
      (split.oneDesc old new).hom ((P.σ (0 : Fin 1)).hom ((split.ι 0).hom v)) :=
    congrArg (fun x : P.obj (op ⦋0⦌) =>
      (split.oneDesc old new).hom ((P.σ (0 : Fin 1)).hom x)) hi.symm
  exact hs.trans ((hc.symm.trans h).trans (scaled_sum_unit 2 (T.splitting.N 0) vertexN))

private lemma new_value : (split.oneDesc old new).hom edgeElement = (3 : ℤ) := by
  let v : split.N 1 := ModuleCat.freeMk (R := ℤ) (X := T.splitting.N 1) edgeN
  have h : (split.ι 1 ≫ split.oneDesc old new) v = new.hom v :=
    congrArg (fun f : split.N 1 ⟶ Z => f v) (split.oneDesc_new old new)
  have hc : (split.ι 1 ≫ split.oneDesc old new) v =
      (split.oneDesc old new).hom ((split.ι 1).hom v) :=
    ModuleCat.comp_apply (split.ι 1) (split.oneDesc old new) v
  have hi : (split.ι 1).hom v = edgeElement := inclusion_edge
  exact (congrArg (split.oneDesc old new).hom hi.symm).trans
    ((hc.symm.trans h).trans (scaled_sum_unit 3 (T.splitting.N 1) edgeN))

example : (split.zeroIso).inv.hom ((split.zeroIso).hom.hom
    (ModuleCat.freeMk (R := ℤ) vertexN)) = ModuleCat.freeMk (R := ℤ) vertexN := by
  exact ModuleCat.inv_hom_apply split.zeroIso
    (ModuleCat.freeMk (R := ℤ) (X := T.splitting.N 0) vertexN)

example : (split.oneDesc old new).hom degenerateVertex = (2 : ℤ) := old_value
example : (split.oneDesc old new).hom edgeElement = (3 : ℤ) := new_value

example : edgeElement ≠ degenerateVertex := by
  intro h
  have hx := congrArg (split.oneDesc old new).hom h
  have hbad : (3 : ℤ) = 2 := new_value.symm.trans (hx.trans old_value)
  exact (by decide : (3 : ℤ) ≠ 2) hbad

example : (splitHomotopy.h (0 : Fin 1)).hom vertexElement = (1 : ℤ) := by
  change (split.prismDegree prescribed (0 : Fin 1)).hom vertexElement = (1 : ℤ)
  rw [prism_is_sum]
  exact sumMap_unit _ vertex

example : splitHomotopy.h (0 : Fin 1) ≠ 0 := by
  intro h
  have hx := congrArg (fun f : P.obj (op ⦋0⦌) ⟶ Q.obj (op ⦋1⦌) => f.hom vertexElement) h
  have hv : (splitHomotopy.h (0 : Fin 1)).hom vertexElement = (1 : ℤ) := by
    change (split.prismDegree prescribed (0 : Fin 1)).hom vertexElement = (1 : ℤ)
    rw [prism_is_sum]
    exact sumMap_unit _ vertex
  have hbad : (1 : ℤ) = 0 := hv.symm.trans hx
  exact one_ne_zero hbad

/-- The real nondegenerate edge, as an integer-linear map from the coefficient module. -/
private def edgeArrow : Z ⟶ P.obj (op ⦋1⦌) :=
  ModuleCat.ofHom (Finsupp.lsingle edge : ℤ →ₗ[ℤ] (T.obj (op ⦋1⦌) →₀ ℤ))

private lemma edgeArrow_unit : edgeArrow.hom (1 : ℤ) = edgeElement := rfl

private def first : (SimplicialObject.const C).obj Z ⟶ P :=
  ConstantSourcePrism.fromZero (edgeArrow ≫ P.δ (1 : Fin 2))

private def last : (SimplicialObject.const C).obj Z ⟶ P :=
  ConstantSourcePrism.fromZero (edgeArrow ≫ P.δ (0 : Fin 2))

private def edgeHomotopy : SimplicialObject.Homotopy first last :=
  ConstantSourcePrism.homotopy first last edgeArrow
    (ConstantSourcePrism.fromZero_zero _).symm (ConstantSourcePrism.fromZero_zero _).symm

private lemma edge_faces (i : Fin 2) :
    T.δ i edge = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i) :=
  (SSet.stdSimplex.δ_objEquiv_symm_apply (𝟙 ⦋1⦌) i).trans
    (congrArg SSet.stdSimplex.objEquiv.symm (Category.comp_id (SimplexCategory.δ i)))

private lemma first_unit : (first.app (op ⦋0⦌)).hom (1 : ℤ) = vertexElement := by
  rw [first, ConstantSourcePrism.fromZero_zero]
  change (P.δ (1 : Fin 2)).hom (edgeArrow.hom (1 : ℤ)) = vertexElement
  rw [edgeArrow_unit]
  have h := ModuleCat.free_map_apply (R := ℤ) (T.δ (1 : Fin 2)) edge
  change (P.δ (1 : Fin 2)).hom edgeElement = ModuleCat.freeMk (R := ℤ) vertex
  rw [edge_faces] at h
  exact h

private lemma last_unit : (last.app (op ⦋0⦌)).hom (1 : ℤ) = otherVertexElement := by
  rw [last, ConstantSourcePrism.fromZero_zero]
  change (P.δ (0 : Fin 2)).hom (edgeArrow.hom (1 : ℤ)) = otherVertexElement
  rw [edgeArrow_unit]
  have h := ModuleCat.free_map_apply (R := ℤ) (T.δ (0 : Fin 2)) edge
  change (P.δ (0 : Fin 2)).hom edgeElement = ModuleCat.freeMk (R := ℤ) otherVertex
  rw [edge_faces] at h
  exact h

private lemma cut_zero_id :
    SimplexCategory.toMk₁ ((0 : Fin 1).castSucc.succ) = 𝟙 ⦋1⦌ := by
  ext i : 3
  fin_cases i <;> rfl

private lemma edge_prism_unit : (edgeHomotopy.h (0 : Fin 1)).hom (1 : ℤ) = edgeElement := by
  change (edgeArrow ≫ P.map (SimplexCategory.toMk₁ ((0 : Fin 1).castSucc.succ)).op).hom
    (1 : ℤ) = edgeElement
  rw [cut_zero_id, op_id, P.map_id, Category.comp_id]
  exact edgeArrow_unit

example : (first.app (op ⦋0⦌)).hom (1 : ℤ) = vertexElement ∧
    (last.app (op ⦋0⦌)).hom (1 : ℤ) = otherVertexElement := ⟨first_unit, last_unit⟩

example : first ≠ last := by
  intro h
  have hx := congrArg (fun f : (SimplicialObject.const C).obj Z ⟶ P =>
    (f.app (op ⦋0⦌)).hom (1 : ℤ)) h
  have heq : vertexElement = otherVertexElement := first_unit.symm.trans (hx.trans last_unit)
  let ev : P.obj (op ⦋0⦌) →ₗ[ℤ] ℤ :=
    (Finsupp.lapply vertex : (T.obj (op ⦋0⦌) →₀ ℤ) →ₗ[ℤ] ℤ)
  have hv := congrArg ev heq
  have hneq : vertex ≠ otherVertex := by decide
  have hv0 : ev vertexElement = (1 : ℤ) := by
    change (Finsupp.single vertex (1 : ℤ)) vertex = (1 : ℤ)
    simp
  have hv1 : ev otherVertexElement = (0 : ℤ) := by
    change (Finsupp.single otherVertex (1 : ℤ)) vertex = (0 : ℤ)
    simp [Finsupp.single_apply, hneq, Ne.symm hneq]
  exact one_ne_zero (hv0.symm.trans (hv.trans hv1))

example : (edgeHomotopy.h (0 : Fin 1)).hom (1 : ℤ) = edgeElement := edge_prism_unit

example : edgeHomotopy.h (0 : Fin 1) ≠ 0 := by
  intro h
  have hx := congrArg (fun f : Z ⟶ P.obj (op ⦋1⦌) => f.hom (1 : ℤ)) h
  have heq : edgeElement = 0 := edge_prism_unit.symm.trans hx
  let ev : P.obj (op ⦋1⦌) →ₗ[ℤ] ℤ :=
    (Finsupp.lapply edge : (T.obj (op ⦋1⦌) →₀ ℤ) →ₗ[ℤ] ℤ)
  have hv := congrArg ev heq
  have hv1 : ev edgeElement = (1 : ℤ) := by
    change (Finsupp.single edge (1 : ℤ)) edge = (1 : ℤ)
    simp
  exact one_ne_zero (hv1.symm.trans (hv.trans ev.map_zero))

end MathlibExtTest.AlgebraicTopology.IntegerSplittingPrismTests
