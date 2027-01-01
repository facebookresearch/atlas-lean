/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Analysis.Convex.StdSimplex

/-!
# The realization of the boundary of a simplex

The map `|∂Δ[n]| ⟶ |Δ[n]|` is a closed embedding. More generally, the realization of a simplicial
set is covered by the realizations of any jointly epimorphic family of maps. Points of `|Δ[n]|` are
described by their barycentric coordinates: a face of `|Δ[n]|` consists of the points at which one
coordinate vanishes.
-/

public section

universe u v

open CategoryTheory Simplicial Topology Convexity

namespace SSet

/-- A family of maps of simplicial sets with a common target `X` which is jointly epimorphic covers
the realization of `X`. -/
theorem exists_toTop_map_eq {X : SSet.{u}} {J : Type v} {F : J → SSet.{u}} (ι : ∀ j, F j ⟶ X)
    (h : ∀ {Z : SSet.{u}} (f g : X ⟶ Z), (∀ j, ι j ≫ f = ι j ≫ g) → f = g) (z : |X|) :
    ∃ j y, SSet.toTop.map (ι j) y = z := by
  let S : Set |X| := {z | ∃ j y, SSet.toTop.map (ι j) y = z}
  let _ : TopologicalSpace (Set PUnit.{u + 1}) := ⊤
  let Z := TopCat.of (Set PUnit.{u + 1})
  let f (T : Set |X|) : |X| ⟶ Z := TopCat.ofHom ⟨fun z => {_p | z ∈ T}, continuous_top⟩
  have e : f S = f Set.univ := by
    apply (sSetTopAdj.homEquiv X Z).injective
    refine h _ _ fun j => ?_
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
    refine congrArg _ (TopCat.ext fun y => ?_)
    change ({_p | SSet.toTop.map (ι j) y ∈ S} : Set PUnit) = {_p | _ ∈ Set.univ}
    exact Set.ext fun _ => ⟨fun _ => trivial, fun _ => ⟨j, y, rfl⟩⟩
  have hz : ({_p | z ∈ S} : Set PUnit.{u + 1}) = {_p | z ∈ Set.univ} :=
    ConcreteCategory.congr_hom e z
  exact (Set.ext_iff.1 hz PUnit.unit).2 trivial

/-- The realization of a standard simplex is compact. -/
instance instCompactSpaceToTopStdSimplex (n : SimplexCategory) :
    CompactSpace (SSet.toTop.obj (stdSimplex.{u}.obj n)) :=
  n.toTopHomeo.symm.compactSpace

/-- The realization of a standard simplex is a Hausdorff space. -/
instance instT2SpaceToTopStdSimplex (n : SimplexCategory) :
    T2Space (SSet.toTop.obj (stdSimplex.{u}.obj n)) :=
  have : T2Space (StdSimplex ℝ (Fin (n.len + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n.len + 1))).t2Space
  n.toTopHomeo.symm.t2Space

/-- Every point of the realization of `∂Δ[n + 1]` lies on the realization of a face. -/
theorem exists_toTop_map_boundaryι_eq {n : ℕ} (z : |(∂Δ[n + 1] : SSet.{u})|) :
    ∃ (i : Fin (n + 2)) (y : |Δ[n]|), SSet.toTop.map (boundary.ι i) y = z :=
  exists_toTop_map_eq (fun i : Fin (n + 2) => boundary.ι i) (fun _ _ => boundary.hom_ext) z

/-- The realization of the boundary of the zero-simplex is empty. -/
instance instIsEmptyToTopBoundaryZero : IsEmpty |(∂Δ[0] : SSet.{u})| :=
  ⟨fun z => (exists_toTop_map_eq (J := PEmpty.{1}) (F := fun j => j.elim) (fun j => j.elim)
    (fun _ _ _ => boundary.hom_ext₀) z).choose.elim⟩

/-- The barycentric coordinates of a point of the realization of `Δ[n]`. -/
noncomputable def barycentricCoord {n : ℕ} (x : |(Δ[n] : SSet.{u})|) : Fin (n + 1) → ℝ :=
  (⦋n⦌.toTopHomeo x).weights

theorem barycentricCoord_apply {n : ℕ} (x : |(Δ[n] : SSet.{u})|) (i : Fin (n + 1)) :
    barycentricCoord x i = (⦋n⦌.toTopHomeo x).weights i := by rfl

theorem barycentricCoord_δ {n : ℕ} (i : Fin (n + 2)) (y : |(Δ[n] : SSet.{u})|) :
    barycentricCoord (SSet.toTop.map (stdSimplex.δ i) y) =
      (StdSimplex.map i.succAbove (⦋n⦌.toTopHomeo y)).weights :=
  congrArg (fun x : StdSimplex ℝ (Fin (n + 2)) => (x.weights : Fin (n + 2) → ℝ))
    (SimplexCategory.toTopHomeo_naturality_apply (SimplexCategory.δ i) y)

/-- The `i`-th coordinate vanishes on the `i`-th face. -/
theorem barycentricCoord_δ_self {n : ℕ} (i : Fin (n + 2)) (y : |(Δ[n] : SSet.{u})|) :
    barycentricCoord (SSet.toTop.map (stdSimplex.δ i) y) i = 0 := by
  rw [barycentricCoord_δ, StdSimplex.weights_map]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by rw [Fin.range_succAbove]; simp)

theorem barycentricCoord_δ_succAbove {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (y : |(Δ[n] : SSet.{u})|) :
    barycentricCoord (SSet.toTop.map (stdSimplex.δ i) y) (i.succAbove j) =
      barycentricCoord y j := by
  rw [barycentricCoord_δ, StdSimplex.weights_map]
  exact Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective _ _

/-- A point of the simplex whose `i`-th weight vanishes comes from the `i`-th face. -/
theorem _root_.Convexity.StdSimplex.exists_map_succAbove_eq {n : ℕ} {i : Fin (n + 1)}
    {x : StdSimplex ℝ (Fin (n + 1))} (h : x.weights i = 0) :
    ∃ y : StdSimplex ℝ (Fin n), StdSimplex.map i.succAbove y = x := by
  change x ∈ Set.range _
  rw [StdSimplex.mem_range_map_iff]
  intro j hj
  rw [Fin.range_succAbove] at hj
  obtain rfl : j = i := by simpa using hj
  exact h

/-- A point whose `i`-th coordinate vanishes lies on the `i`-th face. -/
theorem exists_toTop_map_δ_eq {n : ℕ} (i : Fin (n + 2)) (x : |(Δ[n + 1] : SSet.{u})|)
    (h : barycentricCoord x i = 0) : ∃ y : |Δ[n]|, SSet.toTop.map (stdSimplex.δ i) y = x := by
  obtain ⟨q, hq⟩ := StdSimplex.exists_map_succAbove_eq (x := ⦋n + 1⦌.toTopHomeo x) h
  refine ⟨⦋n⦌.toTopHomeo.symm q, ⦋n + 1⦌.toTopHomeo.injective ?_⟩
  refine (SimplexCategory.toTopHomeo_naturality_apply (SimplexCategory.δ i) _).trans ?_
  rw [Homeomorph.apply_symm_apply]
  exact hq

theorem barycentricCoord_injective {n : ℕ} :
    Function.Injective (barycentricCoord.{u} (n := n)) := fun _ _ h =>
  ⦋n⦌.toTopHomeo.injective (StdSimplex.ext (DFunLike.coe_injective h))

theorem toTop_map_δ_injective {n : ℕ} (i : Fin (n + 2)) :
    Function.Injective (SSet.toTop.map (stdSimplex.{u}.δ (n := n) i)) := fun _ _ h =>
  barycentricCoord_injective (funext fun j => by
    rw [← barycentricCoord_δ_succAbove i, h, barycentricCoord_δ_succAbove])

/-- Points of two faces of `|∂Δ[n + 1]|` which agree in `|Δ[n + 1]|` are equal. -/
private theorem toTop_map_boundaryι_eq {n : ℕ} (i j : Fin (n + 2)) (x y : |(Δ[n] : SSet.{u})|)
    (h : SSet.toTop.map (stdSimplex.δ i) x = SSet.toTop.map (stdSimplex.δ j) y) :
    SSet.toTop.map (boundary.ι i) x = SSet.toTop.map (boundary.ι j) y := by
  wlog hij : i ≤ j generalizing i j x y
  · exact (this j i y x h.symm (le_of_not_ge hij)).symm
  obtain rfl | hij := hij.eq_or_lt
  · rw [toTop_map_δ_injective i h]
  cases n with
  | zero =>
    exfalso
    have h₀ : ∀ t : Fin 2, barycentricCoord (SSet.toTop.map (stdSimplex.δ i) x) t = 0 := by
      intro t
      obtain rfl | rfl : t = i ∨ t = j := by omega
      · exact barycentricCoord_δ_self _ x
      · rw [h]; exact barycentricCoord_δ_self _ y
    exact zero_ne_one ((Finset.sum_eq_zero fun t _ => h₀ t).symm.trans
      (StdSimplex.total_of_fintype (⦋1⦌.toTopHomeo (SSet.toTop.map (stdSimplex.δ i) x))))
  | succ n =>
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_zero_of_lt hij)
    obtain ⟨i, rfl⟩ : ∃ i' : Fin (n + 2), i'.castSucc = i :=
      ⟨i.castLT (by have := j.is_lt; have : i.val < j.val + 1 := hij; omega), by ext; rfl⟩
    have hij' : i ≤ j := Fin.le_iff_val_le_val.2 (by have : i.val < j.val + 1 := hij; omega)
    have e : stdSimplex.δ i ≫ stdSimplex.δ j.succ =
        (stdSimplex.δ j ≫ stdSimplex.δ i.castSucc : (Δ[n] : SSet.{u}) ⟶ Δ[n + 2]) :=
      (SSet.stdSimplex.map_comp _ _).symm.trans ((congrArg (fun φ => SSet.stdSimplex.map φ)
        (SimplexCategory.δ_comp_δ hij')).trans (SSet.stdSimplex.map_comp _ _))
    have e' : stdSimplex.δ i ≫ boundary.ι j.succ =
        (stdSimplex.δ j ≫ boundary.ι i.castSucc : (Δ[n] : SSet.{u}) ⟶ ∂Δ[n + 2]) := by
      rw [← cancel_mono ∂Δ[n + 2].ι, Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι, e]
    obtain ⟨z, rfl⟩ := exists_toTop_map_δ_eq i y (by
      rw [← barycentricCoord_δ_succAbove j.succ i y, Fin.succAbove_of_castSucc_lt _ _ hij, ← h,
        barycentricCoord_δ_self])
    have map_comp_apply {A B C : SSet.{u}} (p : A ⟶ B) (q : B ⟶ C) (w : |A|) :
        SSet.toTop.map q (SSet.toTop.map p w) = SSet.toTop.map (p ≫ q) w := by
      rw [Functor.map_comp]; rfl
    obtain rfl : x = SSet.toTop.map (stdSimplex.δ j) z := by
      apply toTop_map_δ_injective i.castSucc
      rw [h, map_comp_apply, map_comp_apply, e]
    rw [map_comp_apply, map_comp_apply, e']

/-- The realization of the boundary inclusion of a simplex is a closed embedding. -/
theorem isClosedEmbedding_toTop_map_boundary (n : ℕ) :
    IsClosedEmbedding (SSet.toTop.map (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) := by
  cases n with
  | zero =>
    refine .of_continuous_injective_isClosedMap (by fun_prop) (fun x => isEmptyElim x) fun S _ => ?_
    rw [Set.eq_empty_of_isEmpty S, Set.image_empty]
    exact isClosed_empty
  | succ n =>
    have comp (i : Fin (n + 2)) (y : |(Δ[n] : SSet.{u})|) :
        SSet.toTop.map ∂Δ[n + 1].ι (SSet.toTop.map (boundary.ι i) y) =
          SSet.toTop.map (stdSimplex.δ i) y := by
      rw [← boundary.ι_ι, Functor.map_comp]; rfl
    refine .of_continuous_injective_isClosedMap (by fun_prop) ?_ ?_
    · intro x y h
      obtain ⟨i, x, rfl⟩ := exists_toTop_map_boundaryι_eq x
      obtain ⟨j, y, rfl⟩ := exists_toTop_map_boundaryι_eq y
      rw [comp, comp] at h
      exact toTop_map_boundaryι_eq i j x y h
    · intro S hS
      have : SSet.toTop.map ∂Δ[n + 1].ι '' S = ⋃ i : Fin (n + 2),
          SSet.toTop.map (stdSimplex.δ i) '' (SSet.toTop.map (boundary.ι i) ⁻¹' S) := by
        ext z
        simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
        constructor
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨i, x, rfl⟩ := exists_toTop_map_boundaryι_eq x
          exact ⟨i, x, hx, (comp i x).symm⟩
        · rintro ⟨i, x, hx, rfl⟩
          exact ⟨_, hx, comp i x⟩
      rw [this]
      exact isClosed_iUnion_of_finite fun i =>
        (SSet.toTop.map (stdSimplex.δ i)).hom.continuous.isClosedMap _
          (hS.preimage (SSet.toTop.map (boundary.ι i)).hom.continuous)

end SSet
