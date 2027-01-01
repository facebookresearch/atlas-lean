/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.RelativeIntervalRealization.Gluing
public import MathlibExt.AlgebraicTopology.SimplexCategory.PrismMapDegeneracies
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Natural singular prisms

For a map from a simplicial cylinder into a singular set, glue
the singular simplices on the prism cells. The duplicated-vertex
maps commute with both projections, so gluing is natural even under
operators that merge consecutive vertices.
-/

open CategoryTheory SimplexCategory Convexity Topology Opposite MonoidalCategory
open scoped Simplicial unitInterval

universe u

noncomputable section

namespace SSet.IntervalRealization

variable {n m : ℕ} {X : SSet.{u}} {T : TopCat.{u}}

/-- The duplicated-vertex lift in `PrismMap.map` commutes with collapsing
the duplicated edge, by the two vertex formulas for `σ`. -/
public lemma map_collapse (f : ⦋n⦌ ⟶ ⦋m⦌) (k : Fin (n + 1)) :
    PrismMap.map f k ≫ SimplexCategory.σ (f.toOrderHom k) = SimplexCategory.σ k ≫ f := by
  ext r : 3
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  by_cases h : r ≤ k.castSucc
  · obtain ⟨r, rfl⟩ := Fin.eq_castSucc_of_ne_last
      (Fin.ne_last_of_lt (h.trans_lt (Fin.castSucc_lt_last _)))
    have hr := Fin.castSucc_le_castSucc_iff.mp h
    rw [PrismMap.map_left f k r hr]
    exact (Fin.predAbove_castSucc_of_le _ _ (f.toOrderHom.monotone hr)).trans
      (congrArg f.toOrderHom (Fin.predAbove_castSucc_of_le _ _ hr).symm)
  · obtain ⟨r, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt (lt_of_not_ge h))
    have hr := Fin.castSucc_lt_succ_iff.mp (lt_of_not_ge h)
    rw [PrismMap.map_right f k r hr]
    exact (Fin.predAbove_succ_of_le _ _ (f.toOrderHom.monotone hr)).trans
      (congrArg f.toOrderHom (Fin.predAbove_succ_of_le _ _ hr).symm)

variable (H : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj T)

private def eval (x : X _⦋n⦌) (j : ⦋n⦌ ⟶ ⦋1⦌) : C(Point n, T) :=
  T.toSSetObjEquiv _ (H.app _ (x, stdSimplex.objEquiv.symm j))

private lemma eval_map (f : ⦋n⦌ ⟶ ⦋m⦌) (x : X _⦋m⦌) (j : ⦋m⦌ ⟶ ⦋1⦌) (p : Point n) :
    eval H x j (p.map f) = eval H (X.map f.op x) (f ≫ j) p := by
  let y : (X ⊗ Δ[1]) _⦋m⦌ := (x, stdSimplex.objEquiv.symm j)
  have h := ConcreteCategory.congr_hom (H.naturality f.op) y
  exact (TopCat.toSSetObjEquiv_naturality_apply f (H.app _ y) p).symm.trans
    (congrArg (fun z ↦ T.toSSetObjEquiv (op ⦋n⦌) z p) h.symm)

private def cells (x : X _⦋n⦌) : CellMaps n T where
  edge j := eval H x (toMk₁ j)
  cell k := eval H (X.map (SimplexCategory.σ k).op x) (toMk₁ (cut k))
  lower k p := by
    rw [eval_map, ← Functor.map_comp_apply, ← op_comp, δ_comp_σ_self, op_id,
      Functor.map_id_apply, lower_cut]
  upper k p := by
    rw [eval_map, ← Functor.map_comp_apply, ← op_comp, δ_comp_σ_succ, op_id,
      Functor.map_id_apply, upper_cut]

private lemma natural (f : ⦋n⦌ ⟶ ⦋m⦌) (x : X _⦋m⦌) (p : Point n) (t : I) :
    (cells H (X.map f.op x)).glue (p, t) = (cells H x).glue (p.map f, t) := by
  obtain ⟨⟨k, q⟩, h⟩ := (project_quotient n).surjective (p, t)
  change (q.map (SimplexCategory.σ k), time k q) = (p, t) at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  have ht : time (f.toOrderHom k) (q.map (PrismMap.map f k)) = time k q := by
    apply Subtype.ext
    change ((q.map _).map (toMk₁ (cut _))).weights 0 = _
    rw [map_comp, cut, PrismMap.map_cut]
    rfl
  rw [CellMaps.glue_project, map_comp, ← map_collapse, ← map_comp, ← ht,
    CellMaps.glue_project]
  change eval H _ _ _ = eval H _ _ _
  rw [eval_map, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
    map_collapse, cut, cut, PrismMap.map_cut]

/-- A simplicial cylinder in the singular set of `T` gives singular
simplices in the space of continuous paths in `T`. Time zero corresponds
to the last vertex of the simplicial interval. -/
public def singularPrism : X ⟶ TopCat.toSSet.obj (TopCat.of C(I, T)) where
  app _ := ↾fun x ↦ (TopCat.toSSetObjEquiv _ _).symm (cells H x).glue.curry
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply (TopCat.toSSetObjEquiv _ _).injective
    ext p t
    exact natural H f.unop x p t

/-- At time zero the singular prism evaluates on the one end of the interval. -/
public lemma singularPrism_zero (x : X _⦋n⦌) (p : Point n) :
    (TopCat.toSSetObjEquiv _ _ ((singularPrism H).app _ x) p) 0 =
      T.toSSetObjEquiv _ ((ι₁ ≫ H).app _ x) p := by
  change (cells H x).glue (p, 0) = _
  rw [CellMaps.glue_at _ _ 0 _ (before_zero p)]
  have e : (x, stdSimplex.objEquiv.symm (toMk₁ (0 : Fin (n + 2)))) = ι₁.app _ x := by
    refine Prod.ext rfl ?_
    ext j
    exact congrArg Fin.val (toMk₁_of_le_castSucc _ j (Fin.zero_le _))
  exact congrArg (fun a ↦ T.toSSetObjEquiv _ (H.app _ a) p) e

/-- At time one the singular prism evaluates on the zero end of the interval. -/
public lemma singularPrism_one (x : X _⦋n⦌) (p : Point n) :
    (TopCat.toSSetObjEquiv _ _ ((singularPrism H).app _ x) p) 1 =
      T.toSSetObjEquiv _ ((ι₀ ≫ H).app _ x) p := by
  change (cells H x).glue (p, 1) = _
  rw [CellMaps.glue_at _ _ (Fin.last _) _ (before_last p)]
  have e : (x, stdSimplex.objEquiv.symm (toMk₁ (Fin.last (n + 1)))) = ι₀.app _ x := by
    refine Prod.ext rfl ?_
    ext j
    exact congrArg Fin.val (toMk₁_of_castSucc_lt _ j (Fin.castSucc_lt_last _))
  exact congrArg (fun a ↦ T.toSSetObjEquiv _ (H.app _ a) p) e

end SSet.IntervalRealization
