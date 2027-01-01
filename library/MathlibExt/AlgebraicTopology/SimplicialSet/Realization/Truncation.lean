/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Connection
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.LevelCoordinates
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.ProductSimplex

/-!
# Truncating the coordinates of a levelled simplicial set

The points of the realization of a levelled simplicial set are moved continuously to points whose
coordinates of small weight vanish. For a Kan fibration to the levelled simplicial set, this
homotopy lifts to the total space.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite Convexity MonoidalCategory
  CartesianMonoidalCategory HomotopicalAlgebra

namespace SSet.Levelling

local notation "I" => unitInterval

open BasePullback Realization modelCategoryQuillen

/-- The amount by which the value of `v` at `n` exceeds half the norm of `v`, or zero if it does
not. -/
def excess (v : BoundedContinuousFunction ℕ ℝ) (n : ℕ) : ℝ := max 0 (v n - ‖v‖ / 2)

private lemma excess_nonneg (v : BoundedContinuousFunction ℕ ℝ) (n : ℕ) : 0 ≤ excess v n :=
  le_max_left _ _

section Reweight

variable {k : ℕ} (l : Fin (k + 1) → ℕ)

/-- For a point of a standard simplex whose vertices have levels, the sum over the vertices of their
weights times the excesses of the total weights of their levels. -/
def totalExcess (b : StdSimplex ℝ (Fin (k + 1))) : ℝ :=
  ∑ i, b.weights i * excess (vec l b) (l i)

private lemma totalExcess_pos (b : StdSimplex ℝ (Fin (k + 1))) : 0 < totalExcess l b := by
  obtain ⟨i, hi, h⟩ := exists_vec_gt l b
  refine Finset.sum_pos' (fun j _ => mul_nonneg (b.weights_nonneg j) (excess_nonneg _ _))
    ⟨i, Finset.mem_univ i, mul_pos hi ?_⟩
  exact lt_max_of_lt_right (sub_pos.mpr h)

/-- The factor by which the truncation at time `t` multiplies the weights of the vertices of level
`n`. -/
def factor (t : ℝ) (b : StdSimplex ℝ (Fin (k + 1))) (n : ℕ) : ℝ :=
  (1 - t) + t * (excess (vec l b) n / totalExcess l b)

/-- The truncation at time `t` of a point of a standard simplex whose vertices have levels: the
weights of the vertices of each level are multiplied by a common factor, which is one at time zero
and which vanishes at time one if the total weight of the level is at most half of the largest
one. -/
def trunc (t : I) (b : StdSimplex ℝ (Fin (k + 1))) : StdSimplex ℝ (Fin (k + 1)) where
  weights := Finsupp.equivFunOnFinite.symm fun i => b.weights i * factor l t b (l i)
  nonneg i := by
    refine mul_nonneg (b.weights_nonneg i) (add_nonneg (sub_nonneg.mpr t.2.2)
      (mul_nonneg t.2.1 (div_nonneg (excess_nonneg _ _) (totalExcess_pos l b).le)))
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, factor, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, b.total_of_fintype, one_mul]
    have h : ∑ i, b.weights i * ((t : ℝ) * (excess (vec l b) (l i) / totalExcess l b)) =
        t * (totalExcess l b / totalExcess l b) := by
      rw [totalExcess, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h, div_self (totalExcess_pos l b).ne']
    ring

private lemma trunc_apply (t : I) (b : StdSimplex ℝ (Fin (k + 1))) (i : Fin (k + 1)) :
    (trunc l t b).weights i = b.weights i * factor l t b (l i) := rfl

private lemma trunc_zero (b : StdSimplex ℝ (Fin (k + 1))) : trunc l 0 b = b := by
  ext i
  rw [trunc_apply]
  simp [factor]

/-- For a standard simplex whose vertices have levels, the truncation of a point depends jointly
continuously on the time and on the point. -/
lemma continuous_trunc :
    Continuous fun p : I × StdSimplex ℝ (Fin (k + 1)) => trunc l p.1 p.2 := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
  refine continuous_pi fun i => ?_
  change Continuous fun p : I × StdSimplex ℝ (Fin (k + 1)) =>
    p.2.weights i * factor l p.1 p.2 (l i)
  have hw (j : Fin (k + 1)) : Continuous fun p : I × StdSimplex ℝ (Fin (k + 1)) => p.2.weights j :=
    (StdSimplex.continuous_weights_apply (R := ℝ) j).comp continuous_snd
  have hv : Continuous fun p : I × StdSimplex ℝ (Fin (k + 1)) => vec l p.2 :=
    (continuous_vec l).comp continuous_snd
  have he (n : ℕ) : Continuous fun p : I × StdSimplex ℝ (Fin (k + 1)) => excess (vec l p.2) n :=
    continuous_const.max (((continuous_eval_const n).comp hv).sub (hv.norm.div_const 2))
  have hN : Continuous fun p : I × StdSimplex ℝ (Fin (k + 1)) => totalExcess l p.2 :=
    continuous_finsetSum _ fun j _ => (hw j).mul (he (l j))
  have ht : Continuous fun p : I × StdSimplex ℝ (Fin (k + 1)) => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact (hw i).mul ((continuous_const.sub ht).add
    (ht.mul ((he (l i)).div hN fun p => (totalExcess_pos l p.2).ne')))

private lemma trunc_map {m : ℕ} (φ : Fin (m + 1) → Fin (k + 1)) (t : I)
    (b : StdSimplex ℝ (Fin (m + 1))) : (trunc (l ∘ φ) t b).map φ = trunc l t (b.map φ) := by
  classical
  have hN : totalExcess (l ∘ φ) b = totalExcess l (b.map φ) := by
    unfold totalExcess
    rw [vec_map]
    simp only [StdSimplex.weights_map_apply, Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp
  ext j
  rw [trunc_apply, StdSimplex.weights_map_apply, StdSimplex.weights_map_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [trunc_apply, factor, factor, hN, vec_map, Function.comp_apply, (Finset.mem_filter.mp hi).2]

/-- If a vertex has positive weight after truncation at time one, then the total weight of its level
exceeds half of the largest total weight of a level. -/
lemma lt_of_trunc_pos {b : StdSimplex ℝ (Fin (k + 1))} {i : Fin (k + 1)}
    (h : 0 < (trunc l 1 b).weights i) : ‖vec l b‖ / 2 < vec l b (l i) := by
  rw [trunc_apply] at h
  by_contra! h'
  have h0 : excess (vec l b) (l i) = 0 := max_eq_left (sub_nonpos.mpr h')
  simp [factor, h0] at h

end Reweight

/-- A point all of whose weights lie on one level is not moved. -/
private lemma trunc_of_const {k : ℕ} (l : Fin (k + 1) → ℕ) (n : ℕ) (hl : ∀ i, l i = n) (t : I)
    (b : StdSimplex ℝ (Fin (k + 1))) : trunc l t b = b := by
  have h : totalExcess l b = excess (vec l b) n := by
    unfold totalExcess
    simp only [hl]
    rw [← Finset.sum_mul, b.total_of_fintype, one_mul]
  have hpos := totalExcess_pos l b
  ext i
  rw [trunc_apply, factor, hl, ← h, div_self hpos.ne']
  ring

section Pair

open ProductSimplex

/-- The projection to `Δ[k]` sends the point of the realization of `A ⊗ Δ[k]` corresponding to
`(x, b)` to the point with barycentric coordinates `b`. -/
lemma snd_pair {k : ℕ} {A : SSet.{u}} (x : toTop.obj A) (b : StdSimplex ℝ (Fin (k + 1))) :
    toTop.map (snd A Δ[k]) (pair k A (x, b)) = ⦋k⦌.toTopHomeo.symm b := by
  rw [Homeomorph.eq_symm_apply]
  exact congrArg Prod.snd (proj_pair (x, b))

/-- Let `s : A ⟶ Δ[k]` be a map of simplicial sets. The point of the realization of `A ⊗ Δ[k]`
corresponding to `x` and to the barycentric coordinates of the image of `x` under `s` is the image
of `x` under the graph of `s`. -/
lemma pair_lift {k : ℕ} {A : SSet.{u}} (s : A ⟶ Δ[k]) (x : toTop.obj A) :
    pair k A (x, ⦋k⦌.toTopHomeo (toTop.map s x)) = toTop.map (lift (𝟙 A) s) x := by
  obtain ⟨⟨m⟩, σ, a, rfl⟩ := exists_point x
  rw [map_point, toTopHomeo_point, pair_diag, map_point]
  rfl

/-- The map from the product of the realization of `A` with a standard simplex to the realization of
`A ⊗ Δ[k]` is natural in `A` and in the standard simplex. -/
lemma pair_tensor {m k : ℕ} {A A' : SSet.{u}} (f : A' ⟶ A) (θ : ⦋m⦌ ⟶ ⦋k⦌) (x : toTop.obj A')
    (b : StdSimplex ℝ (Fin (m + 1))) : toTop.map (f ⊗ₘ SSet.stdSimplex.map θ) (pair m A' (x, b)) =
      pair k A (toTop.map f x, b.map θ) := by
  rw [pair_map_simplex, pair_map, ← toTop.map_comp_apply, MonoidalCategory.tensorHom_def]

end Pair

variable {B : SSet.{u}} (L : Levelling B)

private lemma exists_truncMap : ∃ g : toTop.obj B ⟶ TopCat.of C(I, toTop.obj B),
    ∀ {d : SimplexCategory} (τ : B.obj (op d)) (b) (t : I),
      (g (point τ b) : C(I, toTop.obj B)) t = point τ (trunc (L.lv (k := d.len) τ) t b) := by
  obtain ⟨g, hg⟩ := exists_desc (X := B) (Z := TopCat.of C(I, toTop.obj B))
    (fun {d} τ => (⟨fun p => point τ (trunc (L.lv (k := d.len) τ) p.2 p.1),
        (point τ).continuous.comp
          ((continuous_trunc _).comp (continuous_snd.prodMk continuous_fst))⟩ :
      C(StdSimplex ℝ (Fin (d.len + 1)) × I, toTop.obj B)).curry)
    (fun {d e} θ τ b => ContinuousMap.ext fun t => by
      change point (B.map θ.op τ) (trunc (L.lv (k := e.len) (B.map θ.op τ)) t b) =
        point τ (trunc (L.lv (k := d.len) τ) t (b.map θ))
      have : L.lv (k := e.len) (B.map θ.op τ) = L.lv (k := d.len) τ ∘ θ :=
        funext fun j => L.lv_map (k := d.len) (l := e.len) θ τ j
      rw [point_map, this, trunc_map])
  exact ⟨g, fun τ b t => congrArg (fun f : C(I, toTop.obj B) => f t) (hg τ b)⟩

/-- **The truncation homotopy of the base.** The continuous map sending a point of the realization
of a levelled simplicial set to the path of its truncations. -/
@[no_expose] def truncMap : C(toTop.obj B, C(I, toTop.obj B)) := L.exists_truncMap.choose.hom

/-- The truncation homotopy sends the point of a simplex `τ` with barycentric coordinates `b` to the
path of the points of `τ` whose barycentric coordinates are the truncations of `b`. -/
lemma truncMap_point {k : ℕ} (τ : B _⦋k⦌) (b : StdSimplex ℝ (Fin (k + 1))) (t : I) :
    L.truncMap (point τ b) t = point τ (trunc (L.lv τ) t b) :=
  L.exists_truncMap.choose_spec τ b t

/-- At time zero, the truncation homotopy of the base is the identity. -/
lemma truncMap_zero (z : toTop.obj B) : L.truncMap z 0 = z := by
  obtain ⟨⟨k⟩, τ, b, rfl⟩ := exists_point z
  rw [truncMap_point, trunc_zero]

variable {F : SSet.{u}} (q : F ⟶ B) [Fibration q]

/-- For a simplex `ξ` of `F`, the connection of a Kan fibration `q : F ⟶ B` over the image of `ξ`,
as a map from the product of two standard simplices to `F`. -/
def connAt {k : ℕ} (ξ : F _⦋k⦌) : (Δ[k] ⊗ Δ[k] : SSet.{u}) ⟶ F :=
  Connection.conn (q := q) (yonedaEquiv.symm ξ) (𝟙 Δ[k]) (yonedaEquiv.symm (q.app _ ξ)) (by
    rw [yonedaEquiv_symm_comp, Category.id_comp])

/-- The connections of a Kan fibration given by equal maps are equal. -/
lemma conn_congr {T : SSet.{u}} {n : ℕ} {e e' : T ⟶ F} {s s' : T ⟶ Δ[n]} {σ σ' : Δ[n] ⟶ B}
    (he : e = e') (hs : s = s') (hσ : σ = σ') (h : e ≫ q = s ≫ σ) (h' : e' ≫ q = s' ≫ σ') :
    Connection.conn e s σ h = Connection.conn e' s' σ' h' := by
  subst he hs hσ; rfl

private lemma connAt_map {k m : ℕ} (θ : ⦋m⦌ ⟶ ⦋k⦌) (ξ : F _⦋k⦌) :
    connAt q (F.map θ.op ξ) =
      (SSet.stdSimplex.map θ ⊗ₘ SSet.stdSimplex.map θ) ≫ connAt q ξ := by
  unfold connAt
  rw [Connection.conn_natural _ _ _ _ (SSet.stdSimplex.map θ) θ (𝟙 Δ[m]) (by simp)]
  refine conn_congr q (yonedaEquiv_symm_naturality_left θ ξ).symm rfl ?_ _ _
  rw [yonedaEquiv_symm_naturality_left, NatTrans.naturality_apply]

private lemma exists_liftTrunc : ∃ g : toTop.obj F ⟶ TopCat.of C(I, toTop.obj F),
    ∀ {k : ℕ} (ξ : F _⦋k⦌) (c) (t : I), (g (point ξ c) : C(I, toTop.obj F)) t =
      toTop.map (connAt q ξ) (ProductSimplex.pair k Δ[k]
        (⦋k⦌.toTopHomeo.symm c, trunc (L.lv (q.app _ ξ)) t c)) := by
  obtain ⟨g, hg⟩ := exists_desc (X := F) (Z := TopCat.of C(I, toTop.obj F))
    (fun {d} ξ => (⟨fun p => toTop.map (connAt q (k := d.len) ξ) (ProductSimplex.pair d.len Δ[d.len]
        (⦋d.len⦌.toTopHomeo.symm p.1, trunc (L.lv (k := d.len) (q.app _ ξ)) p.2 p.1)),
      (toTop.map _).hom.continuous.comp ((ProductSimplex.pair d.len Δ[d.len]).continuous.comp
        ((⦋d.len⦌.toTopHomeo.symm.continuous.comp continuous_fst).prodMk
          ((continuous_trunc _).comp (continuous_snd.prodMk continuous_fst))))⟩ :
        C(StdSimplex ℝ (Fin (d.len + 1)) × I, toTop.obj F)).curry)
    (fun {d e} θ ξ c => ContinuousMap.ext fun t => by
      obtain ⟨k⟩ := d
      obtain ⟨m⟩ := e
      change toTop.map (connAt q (F.map θ.op ξ)) (ProductSimplex.pair m Δ[m]
          (⦋m⦌.toTopHomeo.symm c, trunc (L.lv (q.app _ (F.map θ.op ξ))) t c)) =
        toTop.map (connAt q ξ) (ProductSimplex.pair k Δ[k]
          (⦋k⦌.toTopHomeo.symm (c.map θ), trunc (L.lv (q.app _ ξ)) t (c.map θ)))
      have h : L.lv (q.app _ (F.map θ.op ξ)) = L.lv (q.app _ ξ) ∘ θ := by
        rw [NatTrans.naturality_apply]
        exact funext fun j => L.lv_map θ _ j
      rw [connAt_map, toTop.map_comp_apply, pair_tensor, h, trunc_map]
      congr 2
      exact congrArg (·, _) (SimplexCategory.toTopHomeo_symm_naturality_apply θ c).symm)
  exact ⟨g, fun ξ c t => congrArg (fun f : C(I, toTop.obj F) => f t) (hg ξ c)⟩

/-- **The truncation homotopy of a Kan fibration.** For a Kan fibration `q : F ⟶ B` to a levelled
simplicial set, the continuous map sending a point of the realization of `F` to a path which starts
at this point and lies over the path of truncations of its image. -/
@[no_expose] def liftTrunc : C(toTop.obj F, C(I, toTop.obj F)) :=
  (L.exists_liftTrunc q).choose.hom

/-- The truncation homotopy of a Kan fibration `q` sends the point of a simplex `ξ` with barycentric
coordinates `c` to the path of the images, under the connection of `q` over the image of `ξ`, of the
pairs of the point `c` and its truncations. -/
lemma liftTrunc_point {k : ℕ} (ξ : F _⦋k⦌) (c : StdSimplex ℝ (Fin (k + 1))) (t : I) :
    L.liftTrunc q (point ξ c) t = toTop.map (connAt q ξ) (ProductSimplex.pair k Δ[k]
      (⦋k⦌.toTopHomeo.symm c, trunc (L.lv (q.app _ ξ)) t c)) :=
  (L.exists_liftTrunc q).choose_spec ξ c t

private lemma connAt_diag {k : ℕ} (ξ : F _⦋k⦌) (c : StdSimplex ℝ (Fin (k + 1))) :
    toTop.map (connAt q ξ) (ProductSimplex.pair k Δ[k] (⦋k⦌.toTopHomeo.symm c, c)) = point ξ c := by
  have h := pair_lift (𝟙 Δ[k]) (⦋k⦌.toTopHomeo.symm c)
  rw [CategoryTheory.Functor.map_id, TopCat.id_app, Homeomorph.apply_symm_apply] at h
  rw [h, ← toTop.map_comp_apply, connAt, Connection.conn_diag, point_eq_map]

/-- At time zero, the truncation homotopy of a Kan fibration is the identity. -/
lemma liftTrunc_zero (x : toTop.obj F) : L.liftTrunc q x 0 = x := by
  obtain ⟨⟨k⟩, ξ, c, rfl⟩ := exists_point x
  rw [liftTrunc_point, trunc_zero, connAt_diag]

/-- The truncation homotopy of a Kan fibration lies over the truncation homotopy of the base. -/
lemma map_liftTrunc (x : toTop.obj F) (t : I) :
    toTop.map q (L.liftTrunc q x t) = L.truncMap (toTop.map q x) t := by
  obtain ⟨⟨k⟩, ξ, c, rfl⟩ := exists_point x
  rw [liftTrunc_point, ← toTop.map_comp_apply, connAt, Connection.conn_comp, toTop.map_comp_apply,
    snd_pair, map_point, truncMap_point, point_eq_map]

/-- Over a vertex the truncation does nothing. -/
private lemma trunc_of_vertex {k : ℕ} {τ : B _⦋k⦌} {c : StdSimplex ℝ (Fin (k + 1))}
    (hc : ∀ i, 0 < c.weights i) {y : B _⦋0⦌} (h : point τ c = point y default) (t : I) :
    trunc (L.lv τ) t c = c := by
  refine trunc_of_const _ (L.lv y 0) (fun i => ?_) t c
  have h1 : 0 < L.coord (point τ c) (L.lv τ i) := by
    rw [coord_point]; exact (hc i).trans_le (weights_le_vec _ _ i)
  rw [h, coord_point] at h1
  obtain ⟨j, hj, -⟩ := exists_of_vec_pos _ _ h1
  rw [← hj]
  exact congrArg _ (Subsingleton.elim (α := Fin 1) _ _)

/-- The truncation homotopy of the base does not move the points given by vertices. -/
lemma truncMap_vertex (y : B _⦋0⦌) (t : I) : L.truncMap (point y default) t = point y default := by
  rw [truncMap_point, L.trunc_of_vertex (fun i => ?_) rfl]
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  rw [StdSimplex.weights_apply_eq_one]; exact one_pos

/-- The truncation homotopy of a Kan fibration does not move the points over a vertex of the base.
-/
lemma liftTrunc_of_vertex {y : B _⦋0⦌} {x : toTop.obj F} (h : toTop.map q x = point y default)
    (t : I) : L.liftTrunc q x t = x := by
  obtain ⟨k, ξ, c, hc, rfl⟩ := exists_pos_point x
  rw [map_point] at h
  rw [liftTrunc_point, L.trunc_of_vertex hc h, connAt_diag]

end SSet.Levelling
