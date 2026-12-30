/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.PathLiftKan
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.LevelledCylinder

/-!
# Homotopy fibres of realized Kan fibrations and realization fibrations

The realization of a fibre of a Kan fibration, and more generally of a realization fibration, is
homotopy equivalent to the homotopy fibre of the realized map.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite Convexity Topology HomotopicalAlgebra

namespace SSet.Levelling

open Realization modelCategoryQuillen

local notation "I" => unitInterval

variable {B F : SSet.{u}} {L : Levelling B} {q : F ⟶ B} [Fibration q] {W : Type*}
  [TopologicalSpace W] {γ : C(W, C(I, toTop.obj B))}

/-- The lifts of the truncated paths at all natural times, in units of half the step size, obtained
from a lift at time zero. -/
private def stages (X₀ : Stage L q γ 0) : ∀ i, Stage L q γ i :=
  fun i => Nat.rec X₀ (fun _ X => X.next) i

/-- The clock on one unit of time. -/
private def clock (r : ℝ) : I := Set.projIcc 0 1 zero_le_one r

private lemma continuous_clock : Continuous clock := continuous_projIcc (h := zero_le_one' ℝ)

private lemma clock_of_nonpos {r : ℝ} (h : r ≤ 0) :
    clock r = 0 := Set.projIcc_of_le_left zero_le_one h

private lemma clock_one : clock 1 = 1 := Set.projIcc_right (h := zero_le_one' ℝ)

private lemma clock_coe {r : ℝ} (h : 0 ≤ r) (h' : r ≤ 1) : (clock r : ℝ) = r :=
  congrArg Subtype.val (Set.projIcc_of_mem (zero_le_one' ℝ) ⟨h, h'⟩)

/-- The lift at all times. -/
private def total (X₀ : Stage L q γ 0) (p : W × ℝ) : toTop.obj F :=
  (stages X₀ ⌊p.2⌋₊).lift (p.1, clock (p.2 - ⌊p.2⌋₊))

private lemma total_eq (X₀ : Stage L q γ 0) (i : ℕ) (w : W) {r : ℝ} (h : i = 0 ∨ (i : ℝ) ≤ r)
    (h' : r ≤ i + 1) : total X₀ (w, r) = (stages X₀ i).lift (w, clock (r - i)) := by
  rcases h'.eq_or_lt with rfl | h'
  · have e : ⌊(i : ℝ) + 1⌋₊ = i + 1 := by
      rw [← Nat.cast_one, ← Nat.cast_add, Nat.floor_natCast]
    change (stages X₀ ⌊(i : ℝ) + 1⌋₊).lift (w, clock ((i : ℝ) + 1 - ⌊(i : ℝ) + 1⌋₊)) = _
    rw [e, Nat.cast_add, Nat.cast_one, sub_self, add_sub_cancel_left, clock_of_nonpos le_rfl,
      clock_one, Stage.lift_zero]
    rfl
  · have e : ⌊r⌋₊ = i := by
      rcases h with rfl | h
      · exact Nat.floor_eq_zero.mpr (by simpa using h')
      · exact (Nat.floor_eq_iff ((Nat.cast_nonneg i).trans h)).mpr ⟨h, h'⟩
    change (stages X₀ ⌊r⌋₊).lift (w, clock (r - ⌊r⌋₊)) = _
    rw [e]

private lemma continuous_total (X₀ : Stage L q γ 0) : Continuous (total X₀) := by
  let C (i : ℕ) : Set (W × ℝ) := {p | (i = 0 ∨ (i : ℝ) ≤ p.2) ∧ p.2 ≤ i + 1}
  have hlf : LocallyFinite C := by
    intro p
    refine ⟨{p' | p'.2 < p.2 + 1}, (isOpen_lt continuous_snd continuous_const).mem_nhds
      (lt_add_one p.2), (Set.finite_Iic ⌈p.2 + 1⌉₊).subset ?_⟩
    rintro i ⟨p', ⟨h, -⟩, h'⟩
    rcases h with rfl | h
    · exact Nat.zero_le _
    · exact Nat.cast_le.mp (h.trans (h'.le.trans (Nat.le_ceil _)))
  have hcov : ⋃ i, C i = Set.univ := by
    refine Set.eq_univ_of_forall fun p => Set.mem_iUnion.mpr ⟨⌊p.2⌋₊, ?_,
      (Nat.lt_floor_add_one p.2).le⟩
    rcases le_total 0 p.2 with h | h
    · exact .inr (Nat.floor_le h)
    · exact .inl (Nat.floor_of_nonpos h)
  refine hlf.continuous hcov (fun i => ?_) fun i => ?_
  · refine IsClosed.and ?_ (isClosed_le continuous_snd continuous_const)
    exact IsClosed.union (s₁ := {_p : W × ℝ | i = 0}) isClosed_const
      (isClosed_le continuous_const continuous_snd)
  · have : ContinuousOn (fun p : W × ℝ => (stages X₀ i).lift (p.1, clock (p.2 - i))) (C i) :=
      ((stages X₀ i).lift.continuous.comp (continuous_fst.prodMk
        (continuous_clock.comp (continuous_snd.sub continuous_const)))).continuousOn
    exact this.congr fun p hp => total_eq X₀ i p.1 hp.1 hp.2

/-- **Lifting truncated paths.** Let `q` be a Kan fibration to a levelled simplicial set, `γ` a
continuous family of paths in the realization of the base, and `x₀` a continuous family of points of
the realization of the total space over the truncations at time one of the starting points of these
paths. The truncations at time one of the points of these paths have a continuous family of lifts
starting at `x₀`, and the lift is constant if the path is constant. -/
theorem exists_pathLift (L : Levelling B) (q : F ⟶ B) [Fibration q]
    (γ : C(W, C(I, toTop.obj B)))
    (x₀ : C(W, toTop.obj F)) (h₀ : ∀ w, toTop.map q (x₀ w) = L.truncMap (γ w 0) 1) :
    ∃ H : C(W × I, toTop.obj F), (∀ w, H (w, 0) = x₀ w) ∧
      (∀ w t, toTop.map q (H (w, t)) = L.truncMap (γ w t) 1) ∧
      ∀ w, (∀ t, γ w t = γ w 0) → ∀ t, H (w, t) = x₀ w := by
  have hext (w : W) (t : I) : ext γ w t = γ w t := congrArg (γ w) (Set.projIcc_val zero_le_one t)
  let X₀ : Stage L q γ 0 := ⟨x₀, fun w => by
    rw [h₀, unitPath, Nat.cast_zero, zero_mul]
    exact congrArg (fun z => L.truncMap z 1) (hext w 0).symm⟩
  let time : W × I → ℝ := fun p => (p.2 : ℝ) / (step L γ p.1 / 2)
  have hpos (w : W) : 0 < step L γ w / 2 := half_pos (step_pos L γ w)
  have htime : Continuous time := (continuous_subtype_val.comp continuous_snd).div
    (((step L γ).continuous.comp continuous_fst).div_const 2) fun p => (hpos p.1).ne'
  have hnn (p : W × I) : 0 ≤ time p := div_nonneg p.2.2.1 (hpos p.1).le
  have key (w : W) (t : I) : ∃ i : ℕ, total X₀ (w, time (w, t)) =
      (stages X₀ i).lift (w, clock (time (w, t) - i)) ∧
        (i : ℝ) + (clock (time (w, t) - i) : ℝ) = time (w, t) := by
    refine ⟨⌊time (w, t)⌋₊, rfl, ?_⟩
    rw [clock_coe (sub_nonneg.mpr (Nat.floor_le (hnn _)))
      (by linarith [Nat.lt_floor_add_one (time (w, t))])]
    ring
  refine ⟨⟨fun p => total X₀ (p.1, time p), (continuous_total X₀).comp
    (continuous_fst.prodMk htime)⟩, fun w => ?_, fun w t => ?_, fun w hw t => ?_⟩
  · change total X₀ (w, time (w, 0)) = _
    have : time (w, 0) = 0 := by simp [time]
    rw [this, total_eq X₀ 0 w (.inl rfl) (by norm_num), Nat.cast_zero, sub_zero,
      clock_of_nonpos le_rfl, Stage.lift_zero]
    rfl
  · obtain ⟨i, h1, h2⟩ := key w t
    change toTop.map q (total X₀ (w, time (w, t))) = _
    rw [h1, Stage.map_lift, h2]
    have : unitPath L γ w (time (w, t)) = γ w t := by
      rw [← hext, unitPath]
      congr 1
      exact div_mul_cancel₀ _ (hpos w).ne'
    rw [this]
  · obtain ⟨i, h1, -⟩ := key w t
    change total X₀ (w, time (w, t)) = _
    have hst (i : ℕ) : (stages X₀ i).1 w = x₀ w := by
      induction i with
      | zero => rfl
      | succ i ih => exact ((stages X₀ i).lift_of_const w hw 1).trans ih
    rw [h1, Stage.lift_of_const _ _ hw, hst]

open BasePullback in
/-- **Homotopy fibres of Kan fibrations over a levelled base.** -/
private theorem fiberComparison_of_levelling (L : Levelling B) (q : F ⟶ B) [Fibration q]
    (y : B.obj (op (.mk 0))) : FiberComparison q y := by
  let W := pathFiber (toTop.map q) (realizedVertex y)
  have hy : realizedVertex y = point y default := realizedVertex_eq_point y
  have hv : Continuous fun w : W => w.1 := continuous_subtype_val
  let γ : C(W, C(I, toTop.obj B)) := ⟨fun w => w.1.2, hv.snd⟩
  have hγ₀ (w : W) : γ w 0 = toTop.map q w.1.1 := w.2.1
  have hγ₁ (w : W) : γ w 1 = point y default := w.2.2.trans hy
  let x₀ : C(W, toTop.obj F) := ⟨fun w => L.liftTrunc q w.1.1 1,
    (continuous_eval_const (1 : I)).comp ((L.liftTrunc q).continuous.comp hv.fst)⟩
  obtain ⟨H, H0, Hq, Hc⟩ := exists_pathLift L q γ x₀ fun w => by
    rw [hγ₀]; exact L.map_liftTrunc q w.1.1 1
  -- The end point of the lift lies in the fibre.
  have hσ : StrictMono (L.lv y) := fun i j h =>
    absurd h (by rw [Subsingleton.elim (α := Fin 1) i j]; exact lt_irrefl _)
  have hend (w : W) : toTop.map q (H (w, 1)) = point y default := by
    rw [Hq, hγ₁, L.truncMap_vertex]
  have hemb := L.isEmbedding_fst q hσ
  choose e he using fun w => L.exists_fst_eq q (hend w)
  have hec : Continuous e := by
    rw [hemb.continuous_iff]
    have : (toTop.map (pullback.fst q (yonedaEquiv.symm y))) ∘ e = fun w => H (w, 1) := funext he
    rw [this]
    exact H.continuous.comp (continuous_id.prodMk continuous_const)
  -- The inclusion of the fibre.
  have hfib (x : toTop.obj (pullback q (yonedaEquiv.symm y))) :
      toTop.map q (toTop.map (pullback.fst q (yonedaEquiv.symm y)) x) = point y default := by
    rw [map_fst_eq]
    exact congrArg _ (Subsingleton.elim (α := StdSimplex ℝ (Fin 1)) _ _)
  have mj (x : toTop.obj (pullback q (yonedaEquiv.symm y))) :
      ((toTop.map (pullback.fst q (yonedaEquiv.symm y)) x,
        ContinuousMap.const I (point y default)) : toTop.obj F × C(I, toTop.obj B)) ∈
        pathFiber (toTop.map q) (realizedVertex y) := ⟨(hfib x).symm, hy.symm⟩
  let j : C(toTop.obj (pullback q (yonedaEquiv.symm y)), W) :=
    ⟨fun x => ⟨_, mj x⟩, Continuous.subtype_mk ((toTop.map _).hom.continuous.prodMk
      continuous_const) _⟩
  have hej : (⟨e, hec⟩ : C(W, _)).comp j = .id _ := by
    ext1 x
    apply hemb.injective
    change toTop.map _ (e (j x)) = toTop.map _ x
    rw [he, Hc (j x) (fun _ => rfl) 1]
    exact L.liftTrunc_of_vertex q (hfib x) 1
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
  have mA (p : I × W) : (A₁ p, A₂ p) ∈ pathFiber (toTop.map q) (realizedVertex y) := by
    refine ⟨?_, ?_⟩
    · change L.truncMap (γ p.2 0) p.1 = toTop.map q (L.liftTrunc q p.2.1.1 p.1)
      rw [L.map_liftTrunc, hγ₀]
    · change L.truncMap (γ p.2 1) p.1 = _
      rw [hγ₁, L.truncMap_vertex, hy]
  let A : C(I × W, W) := ⟨fun p => ⟨_, mA p⟩, (A₁.continuous.prodMk A₂.continuous).subtype_mk _⟩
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
  have mB (p : I × W) : (B₁ p, B₂ p) ∈ pathFiber (toTop.map q) (realizedVertex y) := by
    refine ⟨?_, ?_⟩
    · change L.truncMap (γ p.2 (Set.Icc.convexComb p.1 1 0)) 1 = toTop.map q (H (p.2, p.1))
      rw [Hq, Set.Icc.convexComb_zero]
    · change L.truncMap (γ p.2 (Set.Icc.convexComb p.1 1 1)) 1 = _
      rw [Set.Icc.convexComb_one, hγ₁, L.truncMap_vertex, hy]
  let B' : C(I × W, W) := ⟨fun p => ⟨_, mB p⟩, (B₁.continuous.prodMk B₂.continuous).subtype_mk _⟩
  have h01 (w : W) : A (1, w) = B' (0, w) := by
    refine Subtype.ext (Prod.ext (H0 w).symm (ContinuousMap.ext fun s => ?_))
    change L.truncMap (γ w s) 1 = L.truncMap (γ w (Set.Icc.convexComb 0 1 s)) 1
    rw [Set.Icc.convexComb_zero_one]
  let m : C(W, W) := ⟨fun w => A (1, w), A.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have GA : (ContinuousMap.id W).Homotopic m :=
    ⟨{ toContinuousMap := A
       map_zero_left := fun w => Subtype.ext (Prod.ext (L.liftTrunc_zero q w.1.1)
        (ContinuousMap.ext fun s => L.truncMap_zero (γ w s)))
       map_one_left := fun w => rfl }⟩
  have GB : m.Homotopic (j.comp ⟨e, hec⟩) :=
    ⟨{ toContinuousMap := B'
       map_zero_left := fun w => (h01 w).symm
       map_one_left := fun w => by
        refine Subtype.ext (Prod.ext (he w).symm (ContinuousMap.ext fun s => ?_))
        change L.truncMap (γ w (Set.Icc.convexComb 1 1 s)) 1 = point y default
        rw [Set.Icc.convexComb_eq, hγ₁, L.truncMap_vertex] }⟩
  exact .of_eq ⟨j, ⟨e, hec⟩, by rw [hej], (GA.trans GB).symm⟩ rfl

end SSet.Levelling

namespace SSet

open BasePullback modelCategoryQuillen
open scoped Simplicial

/-- The levelling of the levelled replacement of a simplicial set given by its levels. -/
def levelledLevelling (Y : SSet.{u}) : Levelling (levelled Y) where
  map := (levelled Y).ι ≫ CartesianMonoidalCategory.snd Y levels
  const {k} σ a b h hab := by
    refine Subtype.ext (Prod.ext (σ.2 a b h hab) (lev_ext fun j => ?_))
    change lev σ.1.2 (collapse a b hab j) = lev σ.1.2 j
    rw [collapse_apply]
    split_ifs with hj
    · exact le_antisymm (lev_mono _ hj.1) ((lev_mono _ hj.2).trans_eq h.symm)
    · rfl

/-- **Homotopy fibres of Kan fibrations.** Let `q : X ⟶ Y` be a Kan fibration and `y` a vertex of
`Y`. The realization of the fibre of `q` over `y` is homotopy equivalent to the homotopy fibre of
the realization of `q`, by a homotopy equivalence compatible up to homotopy with the maps to the
realization of `X`. -/
theorem fiberComparison_of_fibration {X Y : SSet.{u}} (q : X ⟶ Y) [Fibration q] (y : Y _⦋0⦌) :
    FiberComparison q y := by
  exact fiberComparison_of_levelled q y
    (Levelling.fiberComparison_of_levelling (levelledLevelling Y) _ _)

/-- **Homotopy fibres of realization fibrations.** Let `p : X ⟶ Y` be a map of simplicial sets such
that, for every simplex `σ` of `Y` and every vertex of `σ`, the inclusion of the part of `X` over
the vertex in the part over `σ` realizes to a homotopy equivalence. For every vertex `y` of `Y`, the
realization of the fibre of `p` over `y` is homotopy equivalent to the homotopy fibre of the
realization of `p`, by a homotopy equivalence compatible up to homotopy with the maps to the
realization of `X`. -/
theorem fiberComparison {X Y : SSet.{u}} (p : X ⟶ Y) (hp : IsRealizationFibration p)
    (y : Y _⦋0⦌) : FiberComparison p y := by
  obtain ⟨F, a, q, ha, hq, rfl⟩ := exists_factorization p
  obtain ⟨b, hb⟩ := fiberComparison_of_fibration q y
  obtain ⟨c, hc⟩ := hp.realizationEquiv_fiber q ha rfl (yonedaEquiv.symm y)
  have has := isStrongRetract_of_llp (llp_of_anodyne ha)
  obtain ⟨ea, hea⟩ := exists_homotopyEquiv_of_isStrongRetract has
  obtain ⟨E, hE⟩ := exists_homotopyEquiv_homotopyFiber_comp (toTop.map a) (toTop.map q)
    (realizedVertex y) has
  have h := exists_homotopyEquiv_of_comparison
    (toTop.map (pullback.fst (a ≫ q) (yonedaEquiv.symm y))).hom ea c b E
    (pathFiberFst (toTop.map a ≫ toTop.map q) (realizedVertex y))
    (pathFiberFst (toTop.map q) (realizedVertex y)) _
    (by ext x; exact (DFunLike.congr_fun hea _).trans (hE x).symm) hb
    (by
      rw [hc, hea, ← TopCat.hom_comp, ← TopCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp,
        pullback.lift_fst])
  unfold FiberComparison OverEquiv
  rw [Functor.map_comp]
  exact h

end SSet
