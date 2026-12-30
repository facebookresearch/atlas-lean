/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Truncation

/-!
# Sliding points of a realized Kan fibration inside a simplex of the base

Let `q : F ⟶ B` be a Kan fibration to a levelled simplicial set. A point `x` of the realization of
`F` is moved to a point over a given point `ζ` of the realization of `B`, inside a simplex of `B`
which contains `ζ` and the image of `x`, whose vertices have distinct levels and whose open star
contains a reference point `z`. For families of points `z`, `x` and `ζ`, with `x` and `ζ`
continuous, the result depends continuously on the parameter if every parameter has a neighbourhood
on which a single such simplex contains the points of `ζ` and the images of the points of `x`, and
has the points of `z` in its open star.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite Convexity MonoidalCategory
  CartesianMonoidalCategory HomotopicalAlgebra Topology

namespace SSet.Levelling

local notation "I" => unitInterval

open BasePullback Realization modelCategoryQuillen

variable {B F : SSet.{u}} (q : F ⟶ B) [Fibration q]

/-- The part of `F` over a simplex `σ` of `B`: the pullback of `q : F ⟶ B` along `σ`. -/
abbrev part {n : ℕ} (σ : B _⦋n⦌) : SSet.{u} := pullback q (yonedaEquiv.symm σ)

/-- The connection of a Kan fibration `q : F ⟶ B` over a simplex `σ` of `B`, on the part of `F` over
`σ`. -/
def moveOver {n : ℕ} (σ : B _⦋n⦌) : part q σ ⊗ Δ[n] ⟶ F :=
  Connection.conn (q := q) (pullback.fst q (yonedaEquiv.symm σ)) (pullback.snd q _)
    (yonedaEquiv.symm σ) pullback.condition

/-- The continuous map which moves a point of the part of `F` over `σ` to a point of the realization
of `F` over the point of `σ` with given barycentric coordinates. -/
def mv {n : ℕ} (σ : B _⦋n⦌) : C(toTop.obj (part q σ) × StdSimplex ℝ (Fin (n + 1)), toTop.obj F) :=
  (toTop.map (moveOver q σ)).hom.comp (ProductSimplex.pair n (part q σ))

private lemma map_mv {n : ℕ} (σ : B _⦋n⦌) (x : toTop.obj (part q σ))
    (b : StdSimplex ℝ (Fin (n + 1))) :
    toTop.map q (mv q σ (x, b)) = point σ b := by
  change toTop.map q (toTop.map (moveOver q σ) (ProductSimplex.pair n (part q σ) (x, b))) = _
  rw [← toTop.map_comp_apply, moveOver, Connection.conn_comp, toTop.map_comp_apply, snd_pair,
    point_eq_map]

private lemma mv_diag {n : ℕ} (σ : B _⦋n⦌) (x : toTop.obj (part q σ)) :
    mv q σ (x, ⦋n⦌.toTopHomeo (toTop.map (pullback.snd q (yonedaEquiv.symm σ)) x)) =
      toTop.map (pullback.fst q (yonedaEquiv.symm σ)) x := by
  change toTop.map (moveOver q σ) (ProductSimplex.pair n (part q σ) _) = _
  rw [pair_lift, ← toTop.map_comp_apply, moveOver, Connection.conn_diag]

omit [Fibration q] in
/-- The map of parts induced by a simplicial operator. -/
private def partMap {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : B _⦋n⦌) : part q (B.map θ.op σ) ⟶ part q σ :=
  pullback.map _ _ _ _ (𝟙 F) (SSet.stdSimplex.map θ) (𝟙 B) (by simp)
    (by rw [yonedaEquiv_symm_naturality_left, Category.comp_id])

omit [Fibration q] in
private lemma partMap_fst {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : B _⦋n⦌) :
    partMap q θ σ ≫ pullback.fst q _ = pullback.fst q _ := by
  rw [partMap, pullback.lift_fst, Category.comp_id]

private lemma mv_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : B _⦋n⦌) (x : toTop.obj (part q (B.map θ.op σ)))
    (b : StdSimplex ℝ (Fin (m + 1))) :
    mv q (B.map θ.op σ) (x, b) = mv q σ (toTop.map (partMap q θ σ) x, b.map θ) := by
  have h : moveOver q (B.map θ.op σ) =
      (partMap q θ σ ⊗ₘ SSet.stdSimplex.map θ) ≫ moveOver q σ := by
    unfold moveOver
    rw [Connection.conn_natural _ _ _ _ (partMap q θ σ) θ (pullback.snd q _)
      (pullback.lift_snd _ _ _)]
    exact conn_congr q (partMap_fst q θ σ).symm rfl (yonedaEquiv_symm_naturality_left θ σ).symm _ _
  change toTop.map (moveOver q (B.map θ.op σ)) (ProductSimplex.pair m _ (x, b)) =
    toTop.map (moveOver q σ) (ProductSimplex.pair n _ (_, _))
  rw [h, toTop.map_comp_apply, pair_tensor]

variable (L : Levelling B)

/-- The realized projection of the part over a simplex. -/
private abbrev partFst {n : ℕ} (σ : B _⦋n⦌) : toTop.obj (part q σ) ⟶ toTop.obj F :=
  toTop.map (pullback.fst q (yonedaEquiv.symm σ))

include L in
/-- The result of sliding does not depend on the simplex around the reference point `z`. -/
private lemma mv_indep {z : toTop.obj B} {n₁ n₂ : ℕ} {σ₁ : B _⦋n₁⦌} {σ₂ : B _⦋n₂⦌}
    (h₁ : StrictMono (L.lv σ₁)) (h₂ : StrictMono (L.lv σ₂)) (hz₁ : z ∈ L.star σ₁ h₁)
    (hz₂ : z ∈ L.star σ₂ h₂) {x₁ : toTop.obj (part q σ₁)} {x₂ : toTop.obj (part q σ₂)}
    (hx : partFst q σ₁ x₁ = partFst q σ₂ x₂) {b₁ : StdSimplex ℝ (Fin (n₁ + 1))}
    {b₂ : StdSimplex ℝ (Fin (n₂ + 1))} (hb : point σ₁ b₁ = point σ₂ b₂) :
    mv q σ₁ (x₁, b₁) = mv q σ₂ (x₂, b₂) := by
  obtain ⟨k, τ, c, hτ, -, rfl⟩ := L.exists_strict_point z
  obtain ⟨⟨θ₁, rfl⟩, -⟩ := (L.point_mem_star h₁).mp hz₁
  obtain ⟨⟨θ₂, rfl⟩, -⟩ := (L.point_mem_star h₂).mp hz₂
  rw [mv_map, mv_map]
  rw [point_map, point_map] at hb
  rw [L.point_injective hτ hb]
  congr 2
  apply (L.isEmbedding_fst q hτ).injective
  rw [← toTop.map_comp_apply, ← toTop.map_comp_apply, partMap_fst, partMap_fst]
  exact hx

/-- The points `x` of the realization of `F` and `ζ` of that of `B` can be compared near the point
`z`: some simplex of `B`, whose vertices have distinct levels and whose open star contains `z`,
contains both the image of `x` and `ζ`. -/
def CanSlide (z : toTop.obj B) (x : toTop.obj F) (ζ : toTop.obj B) : Prop :=
  ∃ (n : ℕ) (σ : B _⦋n⦌) (hσ : StrictMono (L.lv σ)), z ∈ L.star σ hσ ∧
    (∃ b, toTop.map q x = point σ b) ∧ ∃ b, ζ = point σ b

open Classical in
/-- The point over `ζ` obtained by moving the point `x` inside a simplex of `B` whose open star
contains `z`, and `x` itself if there is no such simplex containing `ζ` and the image of `x`. -/
def slide (z : toTop.obj B) (x : toTop.obj F) (ζ : toTop.obj B) : toTop.obj F :=
  if h : CanSlide q L z x ζ then
    mv q h.choose_spec.choose ((L.exists_fst_eq q
      h.choose_spec.choose_spec.choose_spec.2.1.choose_spec).choose,
        h.choose_spec.choose_spec.choose_spec.2.2.choose)
  else x

private lemma slide_eq {z : toTop.obj B} {x : toTop.obj F} {ζ : toTop.obj B} {n : ℕ} {σ : B _⦋n⦌}
    (hσ : StrictMono (L.lv σ)) (hz : z ∈ L.star σ hσ) {x' : toTop.obj (part q σ)}
    (hx : partFst q σ x' = x) {b : StdSimplex ℝ (Fin (n + 1))} (hb : point σ b = ζ) :
    slide q L z x ζ = mv q σ (x', b) := by
  have h : CanSlide q L z x ζ := ⟨n, σ, hσ, hz, ⟨_, by rw [← hx]; exact map_fst_eq q σ x'⟩,
    ⟨b, hb.symm⟩⟩
  rw [slide, dite_eq_left h]
  refine mv_indep q L h.choose_spec.choose_spec.choose hσ h.choose_spec.choose_spec.choose_spec.1 hz
    ?_ ?_
  · exact (L.exists_fst_eq q
      h.choose_spec.choose_spec.choose_spec.2.1.choose_spec).choose_spec.trans hx.symm
  · exact h.choose_spec.choose_spec.choose_spec.2.2.choose_spec.symm.trans hb.symm

/-- Let `q` be a Kan fibration to a levelled simplicial set. If `x` and `ζ` can be compared near
`z`, then the point obtained by moving `x` to `ζ` lies over `ζ`. -/
lemma map_slide {z : toTop.obj B} {x : toTop.obj F} {ζ : toTop.obj B} (h : CanSlide q L z x ζ) :
    toTop.map q (slide q L z x ζ) = ζ := by
  obtain ⟨n, σ, hσ, hz, ⟨b, hb⟩, ⟨b', rfl⟩⟩ := h
  obtain ⟨x', hx'⟩ := L.exists_fst_eq q hb
  rw [slide_eq q L hσ hz hx' rfl, map_mv]

/-- Let `q` be a Kan fibration to a levelled simplicial set. If `x` and its image `q x` can be
compared near `z`, then moving `x` to `q x` does not change `x`. -/
lemma slide_self {z : toTop.obj B} {x : toTop.obj F} (h : CanSlide q L z x (toTop.map q x)) :
    slide q L z x (toTop.map q x) = x := by
  obtain ⟨n, σ, hσ, hz, ⟨b, hb⟩, -⟩ := h
  obtain ⟨x', rfl⟩ := L.exists_fst_eq q hb
  rw [slide_eq q L hσ hz rfl (map_fst_eq q σ x').symm, mv_diag]

/-- **Continuity of sliding.** Let `z`, `x` and `ζ` be families of points parametrized by a space
`A`, with `x` and `ζ` continuous. Suppose that every point of `A` has a neighbourhood for which a
single simplex of `B`, whose vertices have distinct levels, contains the images of the points of `x`
and the points of `ζ`, and has the points of `z` in its open star. Then the points obtained by
moving the points of `x` to the points of `ζ` depend continuously on the parameter. -/
lemma continuous_slide {A : Type*} [TopologicalSpace A] {z : A → toTop.obj B}
    {x : A → toTop.obj F} {ζ : A → toTop.obj B} (hx : Continuous x) (hζ : Continuous ζ)
    (h : ∀ a₀, ∃ (n : ℕ) (σ : B _⦋n⦌) (hσ : StrictMono (L.lv σ)), ∀ᶠ a in 𝓝 a₀,
      z a ∈ L.star σ hσ ∧ (∃ b, toTop.map q (x a) = point σ b) ∧ ∃ b, ζ a = point σ b) :
    Continuous fun a => slide q L (z a) (x a) (ζ a) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  obtain ⟨n, σ, hσ, h⟩ := h a₀
  obtain ⟨U, hU, hUo, ha₀⟩ := eventually_nhds_iff.mp h
  have hon : ContinuousOn (fun a => slide q L (z a) (x a) (ζ a)) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    choose! hz hb hb' using hU
    have : Nonempty (toTop.obj (part q σ)) := ⟨(L.exists_fst_eq q (hb a₀ ha₀).choose_spec).choose⟩
    choose! x' hx' using fun a ha => L.exists_fst_eq q (hb a ha).choose_spec
    choose! b hb using hb'
    have e : U.domRestrict (fun a => slide q L (z a) (x a) (ζ a)) =
        fun a : U => mv q σ (x' a, b a) := by
      funext a
      exact slide_eq q L hσ (hz a a.2) (hx' a a.2) (hb a a.2).symm
    rw [e]
    refine (mv q σ).continuous.comp (Continuous.prodMk ?_ ?_)
    · rw [(L.isEmbedding_fst q hσ).continuous_iff]
      have : (toTop.map (pullback.fst q (yonedaEquiv.symm σ))) ∘ (fun a : U => x' a) =
          fun a : U => x a := funext fun a => hx' a a.2
      rw [this]
      exact hx.comp continuous_subtype_val
    · rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
      refine continuous_pi fun i => ?_
      have : (fun a : U => (b a).weights i) = fun a : U => L.coord (ζ a) (L.lv σ i) :=
        funext fun a => by rw [hb a a.2, L.coord_point_lv hσ]
      change Continuous fun a : U => (b a).weights i
      rw [this]
      exact (continuous_eval_const _).comp
        (L.coord.continuous.comp (hζ.comp continuous_subtype_val))
  exact hon.continuousAt (hUo.mem_nhds ha₀)

end SSet.Levelling
