/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.KanHomotopyFiber
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.PathPullback

/-!
# Pullbacks of Kan fibrations over levelled simplicial sets

Let `q : F ⟶ B` be a Kan fibration to a levelled simplicial set and `g : A ⟶ B` a map of simplicial
sets which preserves levels, for a levelling of `A`. The realization of the pullback of `q` and `g`
is homotopy equivalent to the homotopy pullback of the realizations of `q` and `g`, compatibly with
the projections.

The proof extends the comparison of the fibres of `q` with its homotopy fibres to families: a point
of the homotopy pullback is moved to the truncations of its coordinates, and the starting point in
`F` slides along the truncated path. A point of the realization of the pullback is determined by its
two projections, and it depends continuously on them as long as the projection to `A` stays in one
simplex.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite Convexity MonoidalCategory
  CartesianMonoidalCategory HomotopicalAlgebra Topology

namespace SSet.Levelling.Internal

open BasePullback Realization modelCategoryQuillen SSet.Internal

local notation "I" => unitInterval

section Simplex

variable {B : SSet.{u}} (L : Levelling B)

/-- **Truncated points lie locally in one simplex.** Every point of the realization of a levelled
simplicial set has a neighbourhood whose points have their truncations at time one in a common
simplex with vertices of distinct levels. -/
private lemma exists_simplex_truncMap (z₀ : toTop.obj B) :
    ∃ (n : ℕ) (σ : B _⦋n⦌) (_ : StrictMono (L.lv σ)),
      ∀ᶠ z in 𝓝 z₀, ∃ b, L.truncMap z 1 = point σ b := by
  obtain ⟨n, σ, a, hσ, ha, e⟩ := L.exists_strict_point z₀
  have hpos : 0 < ‖L.coord z₀‖ := by rw [← e, coord_point]; exact vec_norm_pos _ _
  have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ L.star σ hσ :=
    (L.isOpen_star σ hσ).mem_nhds (by rw [← e]; exact L.mem_star_self hσ ha)
  have h2 : ∀ᶠ z in 𝓝 z₀, ‖L.coord z - L.coord z₀‖ < ‖L.coord z₀‖ / 4 := by
    have hc : Continuous fun z => ‖L.coord z - L.coord z₀‖ :=
      (L.coord.continuous.sub continuous_const).norm
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    rw [sub_self, norm_zero]; linarith
  refine ⟨n, σ, hσ, ?_⟩
  filter_upwards [h1, h2] with z hz hz'
  refine L.truncMap_mem hσ (η := ‖L.coord z₀‖ / 4) hz (fun m hm => ?_) ?_ fun _ _ _ h _ => h
  · have h4 : L.coord z₀ m = 0 := by
      rw [← e, coord_point, vec_apply]
      exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hm ⟨i, h⟩
    have h5 := (L.coord z - L.coord z₀).norm_coe_le_norm m
    rw [sub_apply, h4, sub_zero, Real.norm_eq_abs] at h5
    exact (le_abs_self _).trans_lt (h5.trans_lt hz')
  · rw [sub_self, norm_zero]
    have h3 := norm_sub_norm_le (L.coord z₀) (L.coord z)
    rw [norm_sub_rev] at h3
    linarith

end Simplex

variable {A B F : SSet.{u}} (L : Levelling B) (M : Levelling A) {g : A ⟶ B}
  (hg : g ≫ L.map = M.map) (q : F ⟶ B)

include hg in
/-- A map of simplicial sets compatible with levellings preserves the levels of the vertices of
every simplex. -/
private lemma lv_app {k : ℕ} (σ : A _⦋k⦌) : L.lv (g.app _ σ) = M.lv σ := by
  unfold lv
  rw [← hg]
  rfl

include hg in
/-- The truncation homotopies are natural with respect to maps compatible with levellings. -/
private lemma truncMap_app (z : toTop.obj A) (t : I) :
    L.truncMap (toTop.map g z) t = toTop.map g (M.truncMap z t) := by
  obtain ⟨⟨k⟩, σ, a, rfl⟩ := exists_point z
  rw [map_point, truncMap_point, truncMap_point, map_point, lv_app L M hg]

section Pair

/-- The part of `F` over the image of a simplex `σ` of `A`, as a part of the pullback. -/
private def fromPart (g : A ⟶ B) {n : ℕ} (σ : A _⦋n⦌) :
    pullback q (yonedaEquiv.symm (g.app _ σ)) ⟶ pullback q g :=
  pullback.map _ _ _ _ (𝟙 F) (yonedaEquiv.symm σ) (𝟙 B) (by simp)
    (by rw [Category.comp_id, yonedaEquiv_symm_comp])

private lemma fromPart_fst {n : ℕ} (σ : A _⦋n⦌) :
    fromPart q g σ ≫ pullback.fst q g = pullback.fst q _ := by simp [fromPart]

private lemma fromPart_snd {n : ℕ} (σ : A _⦋n⦌) :
    fromPart q g σ ≫ pullback.snd q g = pullback.snd q _ ≫ yonedaEquiv.symm σ := by
  simp [fromPart]

include M in
/-- Points of the pullback over a simplex of `A` come from the part of `F` over its image. -/
private lemma exists_fromPart_eq {n : ℕ} {σ : A _⦋n⦌} {z : toTop.obj (pullback q g)}
    {b : StdSimplex ℝ (Fin (n + 1))} (h : toTop.map (pullback.snd q g) z = point σ b) :
    ∃ y, toTop.map (fromPart q g σ) y = z := by
  obtain ⟨y, rfl⟩ := M.exists_fst_eq (pullback.snd q g) h
  let ψ : pullback (pullback.snd q g) (yonedaEquiv.symm σ) ⟶
      pullback q (yonedaEquiv.symm (g.app _ σ)) :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) (by
      rw [Category.assoc, pullback.condition,
        reassoc_of% pullback.condition (f := pullback.snd q g), yonedaEquiv_symm_comp])
  have e : ψ ≫ fromPart q g σ = pullback.fst _ _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, fromPart_fst, pullback.lift_fst]
    · rw [Category.assoc, fromPart_snd, pullback.lift_snd_assoc, pullback.condition]
  exact ⟨toTop.map ψ y, by rw [← toTop.map_comp_apply, e]⟩

include L M hg

/-- A point of the realization of the pullback is determined by its two projections. -/
private lemma pair_ext {z z' : toTop.obj (pullback q g)}
    (h₁ : toTop.map (pullback.fst q g) z = toTop.map (pullback.fst q g) z')
    (h₂ : toTop.map (pullback.snd q g) z = toTop.map (pullback.snd q g) z') : z = z' := by
  obtain ⟨n, σ, c, hσ, -, e⟩ := M.exists_strict_point (toTop.map (pullback.snd q g) z)
  have hσ' : StrictMono (L.lv (g.app _ σ)) := by rw [lv_app L M hg]; exact hσ
  obtain ⟨y', rfl⟩ := exists_fromPart_eq M q (e.trans h₂).symm
  obtain ⟨y, rfl⟩ := exists_fromPart_eq M q e.symm
  rw [← toTop.map_comp_apply, ← toTop.map_comp_apply, fromPart_fst] at h₁
  rw [(L.isEmbedding_fst q hσ').injective h₁]

/-- Points of the realizations of `F` and `A` with the same image come from the realization of the
pullback. -/
private lemma exists_pair {x : toTop.obj F} {a : toTop.obj A} (h : toTop.map q x = toTop.map g a) :
    ∃ z : toTop.obj (pullback q g), toTop.map (pullback.fst q g) z = x ∧
      toTop.map (pullback.snd q g) z = a := by
  obtain ⟨n, σ, c, hσ, -, rfl⟩ := M.exists_strict_point a
  have hσ' : StrictMono (L.lv (g.app _ σ)) := by rw [lv_app L M hg]; exact hσ
  rw [map_point] at h
  obtain ⟨y, rfl⟩ := L.exists_fst_eq q h
  refine ⟨toTop.map (fromPart q g σ) y, ?_, ?_⟩
  · rw [← toTop.map_comp_apply, fromPart_fst]
  · rw [map_fst_eq] at h
    rw [← toTop.map_comp_apply, fromPart_snd, toTop.map_comp_apply, point_eq_map,
      ← L.point_injective hσ' h, Homeomorph.symm_apply_apply]

/-- A family of points of the realization of the pullback is continuous if its projection to the
realization of `F` is continuous and its projection to that of `A` lies locally in one simplex. -/
private lemma continuous_of_fst {T : Type*} [TopologicalSpace T]
    {z : T → toTop.obj (pullback q g)}
    (hz : Continuous fun t => toTop.map (pullback.fst q g) (z t))
    (h : ∀ t₀, ∃ (n : ℕ) (σ : A _⦋n⦌) (_ : StrictMono (M.lv σ)),
      ∀ᶠ t in 𝓝 t₀, ∃ b, toTop.map (pullback.snd q g) (z t) = point σ b) : Continuous z := by
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨n, σ, hσ, h⟩ := h t₀
  have hσ' : StrictMono (L.lv (g.app _ σ)) := by rw [lv_app L M hg]; exact hσ
  obtain ⟨U, hU, hUo, ht₀⟩ := eventually_nhds_iff.mp h
  have hon : ContinuousOn z U := by
    rw [continuousOn_iff_continuous_domRestrict]
    choose b hb using fun t : U => hU t t.2
    choose y hy using fun t : U => exists_fromPart_eq M q (hb t)
    have e : U.domRestrict z = fun t => toTop.map (fromPart q g σ) (y t) :=
      funext fun t => (hy t).symm
    rw [e]
    refine (toTop.map (fromPart q g σ)).hom.continuous.comp ?_
    rw [(L.isEmbedding_fst q hσ').continuous_iff]
    have : (toTop.map (pullback.fst q (yonedaEquiv.symm (g.app _ σ)))) ∘ y =
        fun t : U => toTop.map (pullback.fst q g) (z t) := funext fun t => by
      rw [Function.comp_apply, ← hy t, ← toTop.map_comp_apply, fromPart_fst]
    rw [this]
    exact hz.comp continuous_subtype_val
  exact hon.continuousAt (hUo.mem_nhds ht₀)

/-- The family of points of the realization of the pullback whose projections are given by the
truncation homotopies is continuous. -/
private lemma continuous_of_trunc [Fibration q]
    {Θ : I × toTop.obj (pullback q g) → toTop.obj (pullback q g)}
    (h₁ : ∀ p, toTop.map (pullback.fst q g) (Θ p) =
      L.liftTrunc q (toTop.map (pullback.fst q g) p.2) p.1)
    (h₂ : ∀ p, toTop.map (pullback.snd q g) (Θ p) =
      M.truncMap (toTop.map (pullback.snd q g) p.2) p.1) : Continuous Θ := by
  let P : SSet.{u} := pullback q g
  have key {k : ℕ} (ζ : P _⦋k⦌) :
      Continuous fun p : StdSimplex ℝ (Fin (k + 1)) × I => Θ (p.2, point ζ p.1) := by
    let ξ := (pullback.fst q g).app _ ζ
    let α := (pullback.snd q g).app _ ζ
    have hξ : q.app _ ξ = g.app _ α := congr($(pullback.condition (f := q) (g := g)).app _ ζ)
    let c : (Δ[k] ⊗ Δ[k] : SSet.{u}) ⟶ P :=
      pullback.lift (connAt q ξ) (snd _ _ ≫ yonedaEquiv.symm α) (by
        rw [connAt, Connection.conn_comp, Category.assoc, yonedaEquiv_symm_comp, hξ])
    have e : (fun p : StdSimplex ℝ (Fin (k + 1)) × I => Θ (p.2, point ζ p.1)) = fun p =>
        toTop.map c (ProductSimplex.pair k Δ[k]
          (⦋k⦌.toTopHomeo.symm p.1, trunc (M.lv α) p.2 p.1)) := by
      funext p
      refine pair_ext L M hg q ?_ ?_
      · rw [h₁, map_point, liftTrunc_point, ← toTop.map_comp_apply, pullback.lift_fst]
        change _ = toTop.map (connAt q ξ) _
        rw [← lv_app L M hg, ← hξ]
      · rw [h₂, map_point, truncMap_point, ← toTop.map_comp_apply, pullback.lift_snd,
          toTop.map_comp_apply, snd_pair, point_eq_map]
    rw [e]
    exact (toTop.map c).hom.continuous.comp ((ProductSimplex.pair k Δ[k]).continuous.comp
      ((⦋k⦌.toTopHomeo.symm.continuous.comp continuous_fst).prodMk
        ((continuous_trunc _).comp (continuous_snd.prodMk continuous_fst))))
  obtain ⟨G, hG⟩ := exists_desc (X := P) (Z := TopCat.of C(I, toTop.obj P))
    (fun {d} ζ => (⟨fun p => Θ (p.2, point ζ p.1), key (k := d.len) ζ⟩ :
      C(StdSimplex ℝ (Fin (d.len + 1)) × I, toTop.obj P)).curry)
    (fun {d e} θ ζ c => ContinuousMap.ext fun t => by
      change Θ (t, point (P.map θ.op ζ) c) = Θ (t, point ζ (c.map θ))
      rw [point_map])
  have : Θ = fun p => (G p.2 : C(I, toTop.obj P)) p.1 := by
    funext ⟨t, z⟩
    obtain ⟨d, ζ, c, rfl⟩ := exists_point z
    exact (congrArg (fun f : C(I, toTop.obj P) => f t) (hG ζ c)).symm
  rw [this]
  exact ContinuousEval.continuous_eval.comp
    ((G.hom.continuous.comp continuous_snd).prodMk continuous_fst)

end Pair

include hg in
/-- **Pullbacks of Kan fibrations over a levelled base.** Let `q : F ⟶ B` be a Kan fibration to a
levelled simplicial set and `g : A ⟶ B` a map compatible with levellings of `A` and `B`. The
realization of the pullback of `q` and `g` is homotopy equivalent to the homotopy pullback of the
realizations of `q` and `g`, by a homotopy equivalence compatible with the projections. -/
theorem exists_homotopyEquiv_pathPullback [Fibration q] :
    ∃ e : ContinuousMap.HomotopyEquiv (toTop.obj (pullback q g))
        (pathPullback (toTop.map q) (toTop.map g)),
      ∀ z, pathPullbackPair (toTop.map q) (toTop.map g) (e z) =
        (toTop.map (pullback.fst q g) z, toTop.map (pullback.snd q g) z) := by
  let W := pathPullback (toTop.map q) (toTop.map g)
  let P : SSet.{u} := pullback q g
  have hv : Continuous fun w : W => w.1 := continuous_subtype_val
  let γ : C(W, C(I, toTop.obj B)) := ⟨fun w => w.1.2.2, hv.snd.snd⟩
  have hγ₀ (w : W) : γ w 0 = toTop.map q w.1.1 := w.2.1
  have hγ₁ (w : W) : γ w 1 = toTop.map g w.1.2.1 := w.2.2
  let x₀ : C(W, toTop.obj F) := ⟨fun w => L.liftTrunc q w.1.1 1,
    (continuous_eval_const (1 : I)).comp ((L.liftTrunc q).continuous.comp hv.fst)⟩
  obtain ⟨H, H0, Hq, Hc⟩ := exists_pathLift L q γ x₀ fun w => by
    rw [hγ₀]; exact L.map_liftTrunc q w.1.1 1
  -- The end point of the lift and the truncated point of `A` give a point of the pullback.
  have hend (w : W) : toTop.map q (H (w, 1)) = toTop.map g (M.truncMap w.1.2.1 1) := by
    rw [Hq, hγ₁, truncMap_app L M hg]
  choose e he₁ he₂ using fun w => exists_pair L M hg q (hend w)
  have hec : Continuous e := by
    refine continuous_of_fst L M hg q ?_ fun w₀ => ?_
    · simp only [he₁]
      exact H.continuous.comp (continuous_id.prodMk continuous_const)
    · obtain ⟨n, σ, hσ, h⟩ := exists_simplex_truncMap M w₀.1.2.1
      refine ⟨n, σ, hσ, ?_⟩
      simp only [he₂]
      exact hv.snd.fst.continuousAt.eventually h
  -- The inclusion of the pullback by constant paths.
  have hP (z : toTop.obj P) : toTop.map q (toTop.map (pullback.fst q g) z) =
      toTop.map g (toTop.map (pullback.snd q g) z) := by
    rw [← toTop.map_comp_apply, pullback.condition, toTop.map_comp_apply]
  let j : C(toTop.obj P, W) := ⟨fun z => ⟨(toTop.map (pullback.fst q g) z,
      toTop.map (pullback.snd q g) z,
      ContinuousMap.const I (toTop.map q (toTop.map (pullback.fst q g) z))), rfl, hP z⟩,
    Continuous.subtype_mk ((toTop.map _).hom.continuous.prodMk
      ((toTop.map _).hom.continuous.prodMk (ContinuousMap.continuous_const'.comp
        ((toTop.map q).hom.continuous.comp (toTop.map _).hom.continuous)))) _⟩
  -- The truncation homotopy.
  have hA : Continuous fun p : (I × W) × I => L.truncMap (γ p.1.2 p.2) p.1.1 :=
    ContinuousEval.continuous_eval.comp ((L.truncMap.continuous.comp
      (ContinuousEval.continuous_eval.comp ((γ.continuous.comp
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd))).prodMk
          (continuous_fst.comp continuous_fst))
  let A₂ : C(I × W, C(I, toTop.obj B)) := (⟨_, hA⟩ : C((I × W) × I, toTop.obj B)).curry
  let A₁ : C(I × W, toTop.obj F) := ⟨fun p => L.liftTrunc q p.2.1.1 p.1,
    ContinuousEval.continuous_eval.comp (((L.liftTrunc q).continuous.comp
      (hv.fst.comp continuous_snd)).prodMk continuous_fst)⟩
  let A₃ : C(I × W, toTop.obj A) := ⟨fun p => M.truncMap p.2.1.2.1 p.1,
    ContinuousEval.continuous_eval.comp ((M.truncMap.continuous.comp
      (hv.snd.fst.comp continuous_snd)).prodMk continuous_fst)⟩
  have mA (p : I × W) : (A₁ p, A₃ p, A₂ p) ∈ pathPullback (toTop.map q) (toTop.map g) := by
    refine ⟨?_, ?_⟩
    · change L.truncMap (γ p.2 0) p.1 = toTop.map q (L.liftTrunc q p.2.1.1 p.1)
      rw [L.map_liftTrunc, hγ₀]
    · change L.truncMap (γ p.2 1) p.1 = toTop.map g (M.truncMap p.2.1.2.1 p.1)
      rw [hγ₁, truncMap_app L M hg]
  let A' : C(I × W, W) :=
    ⟨fun p => ⟨_, mA p⟩, (A₁.continuous.prodMk (A₃.continuous.prodMk A₂.continuous)).subtype_mk _⟩
  -- Sliding the starting point along the path.
  have hB : Continuous fun p : (I × W) × I =>
      L.truncMap (γ p.1.2 (Set.Icc.convexComb p.1.1 1 p.2)) 1 :=
    (continuous_eval_const (1 : I)).comp (L.truncMap.continuous.comp
      (ContinuousEval.continuous_eval.comp ((γ.continuous.comp
        (continuous_snd.comp continuous_fst)).prodMk (Set.Icc.continuous_convexComb_prod.comp
          ((continuous_fst.comp continuous_fst).prodMk
            (continuous_const.prodMk continuous_snd))))))
  let B₂ : C(I × W, C(I, toTop.obj B)) := (⟨_, hB⟩ : C((I × W) × I, toTop.obj B)).curry
  let B₁ : C(I × W, toTop.obj F) := ⟨fun p => H (p.2, p.1),
    H.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  let B₃ : C(I × W, toTop.obj A) := ⟨fun p => M.truncMap p.2.1.2.1 1,
    (continuous_eval_const (1 : I)).comp (M.truncMap.continuous.comp
      (hv.snd.fst.comp continuous_snd))⟩
  have mB (p : I × W) : (B₁ p, B₃ p, B₂ p) ∈ pathPullback (toTop.map q) (toTop.map g) := by
    refine ⟨?_, ?_⟩
    · change L.truncMap (γ p.2 (Set.Icc.convexComb p.1 1 0)) 1 = toTop.map q (H (p.2, p.1))
      rw [Hq, Set.Icc.convexComb_zero]
    · change L.truncMap (γ p.2 (Set.Icc.convexComb p.1 1 1)) 1 =
        toTop.map g (M.truncMap p.2.1.2.1 1)
      rw [Set.Icc.convexComb_one, hγ₁, truncMap_app L M hg]
  let B' : C(I × W, W) :=
    ⟨fun p => ⟨_, mB p⟩, (B₁.continuous.prodMk (B₃.continuous.prodMk B₂.continuous)).subtype_mk _⟩
  have h01 (w : W) : A' (1, w) = B' (0, w) := by
    refine Subtype.ext (Prod.ext (H0 w).symm (Prod.ext rfl (ContinuousMap.ext fun s => ?_)))
    change L.truncMap (γ w s) 1 = L.truncMap (γ w (Set.Icc.convexComb 0 1 s)) 1
    rw [Set.Icc.convexComb_zero_one]
  let m : C(W, W) :=
    ⟨fun w => A' (1, w), A'.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have GA : (ContinuousMap.id W).Homotopic m :=
    ⟨{ toContinuousMap := A'
       map_zero_left := fun w => Subtype.ext (Prod.ext (L.liftTrunc_zero q w.1.1)
        (Prod.ext (M.truncMap_zero w.1.2.1) (ContinuousMap.ext fun s => L.truncMap_zero (γ w s))))
       map_one_left := fun w => rfl }⟩
  have GB : m.Homotopic (j.comp ⟨e, hec⟩) :=
    ⟨{ toContinuousMap := B'
       map_zero_left := fun w => (h01 w).symm
       map_one_left := fun w => by
        refine Subtype.ext (Prod.ext (he₁ w).symm (Prod.ext (he₂ w).symm
          (ContinuousMap.ext fun s => ?_)))
        change L.truncMap (γ w (Set.Icc.convexComb 1 1 s)) 1 =
          toTop.map q (toTop.map (pullback.fst q g) (e w))
        rw [Set.Icc.convexComb_eq, he₁, Hq] }⟩
  -- The truncation homotopy of the pullback.
  have hΘ (p : I × toTop.obj P) :
      toTop.map q (L.liftTrunc q (toTop.map (pullback.fst q g) p.2) p.1) =
        toTop.map g (M.truncMap (toTop.map (pullback.snd q g) p.2) p.1) := by
    rw [L.map_liftTrunc, hP, truncMap_app L M hg]
  choose Θ hΘ₁ hΘ₂ using fun p => exists_pair L M hg q (hΘ p)
  have GΘ : (ContinuousMap.id (toTop.obj P)).Homotopic ((⟨e, hec⟩ : C(W, _)).comp j) :=
    ⟨{ toContinuousMap := ⟨Θ, continuous_of_trunc L M hg q hΘ₁ hΘ₂⟩
       map_zero_left := fun z => pair_ext L M hg q
        ((hΘ₁ (0, z)).trans (L.liftTrunc_zero q _)) ((hΘ₂ (0, z)).trans (M.truncMap_zero _))
       map_one_left := fun z => pair_ext L M hg q
        ((hΘ₁ (1, z)).trans ((he₁ (j z)).trans (Hc (j z) (fun _ => rfl) 1)).symm)
        ((hΘ₂ (1, z)).trans (he₂ (j z)).symm) }⟩
  exact ⟨⟨j, ⟨e, hec⟩, GΘ.symm, (GA.trans GB).symm⟩, fun z => rfl⟩

end SSet.Levelling.Internal
