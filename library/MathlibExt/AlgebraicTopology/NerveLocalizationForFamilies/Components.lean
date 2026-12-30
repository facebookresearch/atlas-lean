/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
public import MathlibExt.AlgebraicTopology.SimplicialSet.ConnectedComponents
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda

/-!
# Comparing simplicial and realized components

Every realized point lies in a simplex and can be joined to one of its
vertices. The component coproduct gives continuous discrete labels which
separate vertices in distinct simplicial components.
-/

open CategoryTheory Limits SSet Opposite
open scoped Simplicial

universe u

namespace MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

noncomputable section

variable {X Y : SSet.{u}}

private def point (x : X _⦋0⦌) : toTop.obj X :=
  toTop.map (SSet.yonedaEquiv.symm x) default

private lemma map_point (f : X ⟶ Y) (x : X _⦋0⦌) :
    toTop.map f (point x) = point (f.app _ x) := by
  unfold point
  rw [← SSet.yonedaEquiv_symm_comp, Functor.map_comp]
  rfl

private lemma in_simplex {k : SimplexCategory} (f : stdSimplex.obj k ⟶ X)
    (z : toTop.obj (stdSimplex.obj k))
    (x : (stdSimplex.obj k) _⦋0⦌) : Joined (point (f.app _ x)) (toTop.map f z) := by
  let _ := (SimplexCategory.toTopHomeo.{u} k).symm.pathConnectedSpace
  rw [← map_point]
  exact (PathConnectedSpace.joined _ _).map (toTop.map f).hom.continuous

private lemma exists_vertex (z : toTop.obj X) : ∃ x, Joined (point x) z := by
  obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (toTop ⋙ forget TopCat)
      (Functor.Elements.isColimitUliftYonedaCocone.{u} X)) z
  exact ⟨_, in_simplex (SSet.yonedaEquiv.symm j.unop.val) y
    (stdSimplex.objEquiv.symm (⦋0⦌.const _ 0))⟩

private lemma joined_of_eq {x y : X _⦋0⦌} (h : π₀.mk x = π₀.mk y) :
    Joined (point x) (point y) := by
  rw [π₀.mk_eq_mk_iff] at h
  induction h with
  | rel x y h =>
    obtain ⟨e⟩ := h
    let f := SSet.yonedaEquiv.symm e.edge
    let i := stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌)
    let j := stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌)
    have h : Joined (point (X.δ 1 e.edge)) (point (X.δ 0 e.edge)) :=
      (in_simplex f (point i) i).trans (in_simplex f (point i) j).symm
    rwa [e.src_eq, e.tgt_eq] at h
  | refl => exact Joined.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

private lemma eq_of_joined {x y : X _⦋0⦌} (h : Joined (point x) (point y)) :
    π₀.mk x = π₀.mk y := by
  let _ : TopologicalSpace (π₀ X) := ⊥
  let _ : DiscreteTopology (π₀ X) := ⟨rfl⟩
  let c := isColimitOfPreserves toTop (π₀.isColimitCofan X)
  let t : Cocone (Discrete.functor (fun i : π₀ X => (π₀.component i).toSSet) ⋙ toTop) :=
    { pt := TopCat.of (π₀ X)
      ι := Discrete.natTrans (fun i => TopCat.const i.as) }
  let f := c.desc t
  have hf (v : X _⦋0⦌) : f (point v) = π₀.mk v := by
    let u : (π₀.component (π₀.mk v)).toSSet _⦋0⦌ := ⟨v, by simp [π₀.component]⟩
    have eq : toTop.map (π₀.component (π₀.mk v)).ι ≫ f = TopCat.const (π₀.mk v) :=
      c.fac t ⟨π₀.mk v⟩
    have h' := congrArg (fun g => g (point u)) eq
    change f (toTop.map (π₀.component (π₀.mk v)).ι (point u)) = π₀.mk v at h'
    rw [map_point] at h'
    exact h'
  obtain ⟨γ⟩ := h.map f.hom.continuous
  rw [← hf x, ← hf y]
  refine γ.source.symm.trans (Eq.trans ?_ γ.target)
  exact isPreconnected_univ.constant γ.continuous.continuousOn (Set.mem_univ _) (Set.mem_univ _)

/-- A map satisfying the realization weak-equivalence test induces a
bijection on the edge-generated connected components of simplicial sets. -/
public lemma WeakEquivalence.bijective_mapπ₀ {f : X ⟶ Y} (h : WeakEquivalence f) :
    Function.Bijective (mapπ₀ f) := by
  constructor
  · intro x y he
    obtain ⟨x, rfl⟩ := π₀.mk_surjective x
    obtain ⟨y, rfl⟩ := π₀.mk_surjective y
    apply eq_of_joined
    apply h.2.1
    rw [map_point, map_point]
    exact joined_of_eq he
  · intro y
    obtain ⟨y, rfl⟩ := π₀.mk_surjective y
    obtain ⟨z, hz⟩ := h.1 (point y)
    obtain ⟨x, hx⟩ := exists_vertex z
    refine ⟨π₀.mk x, eq_of_joined (x := f.app _ x) ?_⟩
    rw [← map_point]
    exact (hx.map (toTop.map f).hom.continuous).trans hz

end

end MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
