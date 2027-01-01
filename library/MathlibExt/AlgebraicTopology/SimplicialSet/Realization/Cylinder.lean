/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Points
import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Prism
import MathlibExt.Topology.Convenient.StdSimplexProductCellGluing

/-!
# The realized simplicial cylinder

The continuous map `|X| × I → |X ⊗ Δ[1]|` is natural in every simplicial set `X`.
At times `0` and `1` it realizes the corresponding endpoint inclusions. Composing it with
the realized first projection sends `(x, t)` to `x` for every `t`.
-/

public noncomputable section

universe u

open CategoryTheory Convexity Opposite Simplicial MonoidalCategory
open scoped unitInterval

namespace SSet.Realization

variable {X Y : SSet.{u}}

local notation "Bary" => fun (d : SimplexCategory) => StdSimplex ℝ (Fin (SimplexCategory.len d + 1))

private def pair {n d : SimplexCategory} (x : X.obj (op n)) (a : d ⟶ n) (b : d ⟶ ⦋1⦌) :
    (X ⊗ Δ[1]).obj (op d) := (X.map a.op x, stdSimplex.objEquiv.symm b)

private lemma pair_comp {n d e : SimplexCategory} (x : X.obj (op n))
    (a : d ⟶ n) (b : d ⟶ ⦋1⦌) (r : e ⟶ d) :
    pair x (r ≫ a) (r ≫ b) = (X ⊗ Δ[1]).map r.op (pair x a b) := by
  apply Prod.ext
  · exact X.map_comp_apply a.op r.op x
  · rfl

private lemma prism_exists {n : SimplexCategory} (x : X.obj (op n)) :
    ∃ G : C(Bary n × Bary ⦋1⦌, |X ⊗ Δ[1]|), ∀ {d : SimplexCategory}
      (a : d ⟶ n) (b : d ⟶ ⦋1⦌) (w : Bary d), G (w.map a, w.map b) = point (pair x a b) w :=
  SimplexCategory.Prism.exists_gluing (fun a b => point (pair x a b)) (fun r a b w => by
    rw [pair_comp, point_map])

private lemma cover {n : SimplexCategory} (x : Bary n) (y : Bary ⦋1⦌) :
    ∃ (d : SimplexCategory) (a : d ⟶ n) (b : d ⟶ ⦋1⦌) (w : Bary d), w.map a = x ∧ w.map b = y := by
  obtain ⟨S, w, h⟩ := exists_shuffleCell_mem_range x y
  exact ⟨⦋n.len + 1⦌, .mk ⟨S.projA, S.monoA⟩, .mk ⟨S.projB, S.monoB⟩, w,
    congrArg Prod.fst h, congrArg Prod.snd h⟩

private def paths {n : SimplexCategory} (x : X.obj (op n)) : C(Bary n, C(I, |X ⊗ Δ[1]|)) :=
  ((prism_exists x).choose.comp ((ContinuousMap.id _).prodMap
    ⟨StdSimplex.homeomorphI.symm, StdSimplex.homeomorphI.symm.continuous⟩)).curry

private lemma paths_apply {n d : SimplexCategory} (x : X.obj (op n))
    (a : d ⟶ n) (b : d ⟶ ⦋1⦌) (w : Bary d) :
    paths x (w.map a) (StdSimplex.homeomorphI (w.map b)) = point (pair x a b) w := by
  change (prism_exists x).choose (_, StdSimplex.homeomorphI.symm (StdSimplex.homeomorphI _)) = _
  rw [Homeomorph.symm_apply_apply]
  exact (prism_exists x).choose_spec a b w

private lemma paths_map {d e : SimplexCategory} (r : e ⟶ d) (x : X.obj (op d)) (v : Bary e) :
    paths (X.map r.op x) v = paths x (v.map r) := by
  ext t
  obtain ⟨l, a, b, w, rfl, ht⟩ := cover v (StdSimplex.homeomorphI.symm t)
  rw [← StdSimplex.homeomorphI.apply_symm_apply t, ← ht, paths_apply]
  change _ = paths x ((w.map a).map r) _
  rw [← StdSimplex.map_comp]
  change _ = paths x (w.map (a ≫ r)) _
  rw [paths_apply]
  congr 2
  apply Prod.ext
  · exact (X.map_comp_apply r.op a.op x).symm
  · rfl

private lemma cylinder_exists (X : SSet.{u}) :
    ∃ H : C(|X| × I, |X ⊗ Δ[1]|), ∀ {n d : SimplexCategory} (x : X.obj (op n))
      (a : d ⟶ n) (b : d ⟶ ⦋1⦌) (w : Bary d),
      H (point x (w.map a), StdSimplex.homeomorphI (w.map b)) = point (pair x a b) w := by
  obtain ⟨g, hg⟩ := exists_desc (X := X) (Z := TopCat.of C(I, |X ⊗ Δ[1]|))
    (@paths X) paths_map
  refine ⟨g.hom.uncurry, fun x a b w => ?_⟩
  change g (point x (w.map a)) _ = _
  rw [hg, paths_apply]

/-- The prism map from the topological cylinder to the realization of the simplicial cylinder. -/
def cylinder (X : SSet.{u}) : C(|X| × I, |X ⊗ Δ[1]|) := (cylinder_exists X).choose

private lemma cylinder_apply {n d : SimplexCategory} (x : X.obj (op n))
    (a : d ⟶ n) (b : d ⟶ ⦋1⦌) (w : Bary d) :
    cylinder X (point x (w.map a), StdSimplex.homeomorphI (w.map b)) = point (pair x a b) w :=
  (cylinder_exists X).choose_spec x a b w

/-- At time zero the prism map realizes the first endpoint inclusion. -/
lemma cylinder_zero (p : |X|) : cylinder X (p, 0) = toTop.map ι₀ p := by
  obtain ⟨d, x, w, rfl⟩ := exists_point p
  have h := cylinder_apply x (𝟙 d) (SimplexCategory.const d ⦋1⦌ 0) w
  change cylinder X (point x (w.map id), StdSimplex.homeomorphI (w.map (fun _ => 0))) = _ at h
  rw [StdSimplex.map_id, StdSimplex.map_const, StdSimplex.homeomorphI_single_zero] at h
  rw [h, map_point]
  congr 2
  apply Prod.ext
  · exact X.map_id_apply _ x
  · rfl

/-- At time one the prism map realizes the second endpoint inclusion. -/
lemma cylinder_one (p : |X|) : cylinder X (p, 1) = toTop.map ι₁ p := by
  obtain ⟨d, x, w, rfl⟩ := exists_point p
  have h := cylinder_apply x (𝟙 d) (SimplexCategory.const d ⦋1⦌ 1) w
  change cylinder X (point x (w.map id), StdSimplex.homeomorphI (w.map (fun _ => 1))) = _ at h
  rw [StdSimplex.map_id, StdSimplex.map_const, StdSimplex.homeomorphI_single_one] at h
  rw [h, map_point]
  congr 2
  apply Prod.ext
  · exact X.map_id_apply _ x
  · rfl

/-- The prism map commutes with the realization of a map in the simplicial-set variable. -/
lemma cylinder_naturality (g : X ⟶ Y) (p : |X|) (t : I) :
    cylinder Y (toTop.map g p, t) = toTop.map (g ▷ Δ[1]) (cylinder X (p, t)) := by
  obtain ⟨n, x, v, rfl⟩ := exists_point p
  obtain ⟨d, a, b, w, rfl, ht⟩ := cover v (StdSimplex.homeomorphI.symm t)
  rw [← StdSimplex.homeomorphI.apply_symm_apply t, ← ht, map_point, cylinder_apply,
    cylinder_apply, map_point]
  congr 2
  apply Prod.ext
  · exact (g.naturality_apply a.op x).symm
  · rfl

/-- Projection away from the interval recovers the original point for every time. -/
lemma cylinder_fst (p : |X|) (t : I) :
    toTop.map (CartesianMonoidalCategory.fst X Δ[1]) (cylinder X (p, t)) = p := by
  obtain ⟨n, x, v, rfl⟩ := exists_point p
  obtain ⟨d, a, b, w, rfl, ht⟩ := cover v (StdSimplex.homeomorphI.symm t)
  rw [← StdSimplex.homeomorphI.apply_symm_apply t, ← ht, cylinder_apply, map_point]
  exact point_map a x w

end SSet.Realization
