/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.PathStep

/-!
# Lifting truncated paths to a realized Kan fibration

Let `q : F ⟶ B` be a Kan fibration to a levelled simplicial set and `γ` a continuous family of paths
in the realization of `B`. A continuous lift of the truncations of the points of the paths at some
time extends continuously to a unit of time, for a suitable unit depending on the path.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite Convexity Topology HomotopicalAlgebra

namespace SSet.Levelling

open Realization modelCategoryQuillen

local notation "I" => unitInterval

variable {B F : SSet.{u}} (L : Levelling B) (q : F ⟶ B) [Fibration q] {W : Type*}
  [TopologicalSpace W] (γ : C(W, C(I, toTop.obj B)))

/-- A step size for the family of paths `γ`: a positive continuous function on the space of
parameters such that the level coordinates of a path at times closer than the step size are
close. -/
def step : C(W, ℝ) := (exists_step L γ).choose

/-- The step size is positive. -/
lemma step_pos (w : W) : 0 < step L γ w := (exists_step L γ).choose_spec.1 w

private lemma step_spec (w : W) (s s' : ℝ) (h : |s - s'| < step L γ w) :
    ‖L.coord (ext γ w s) - L.coord (ext γ w s')‖ ≤ ‖L.coord (ext γ w s')‖ / 2 - step L γ w :=
  (exists_step L γ).choose_spec.2 w s s' h

/-- The path `γ w` with time measured in units of half the step size, extended to all real times by
its ends. -/
def unitPath (w : W) (r : ℝ) : toTop.obj B := ext γ w (r * (step L γ w / 2))

private lemma continuous_unitPath : Continuous fun p : W × ℝ => unitPath L γ p.1 p.2 :=
  (continuous_ext γ).comp (continuous_fst.prodMk (continuous_snd.mul
    (((step L γ).continuous.comp continuous_fst).div_const 2)))

private lemma unitPath_close (w : W) {r r' : ℝ} (h : |r - r'| ≤ 1) :
    ‖L.coord (unitPath L γ w r) - L.coord (unitPath L γ w r')‖ ≤
      ‖L.coord (unitPath L γ w r')‖ / 2 - step L γ w := by
  have hpos := step_pos L γ w
  refine step_spec L γ w _ _ ?_
  rw [← sub_mul, abs_mul, abs_of_pos (half_pos hpos)]
  calc |r - r'| * (step L γ w / 2) ≤ 1 * (step L γ w / 2) := by gcongr
    _ < step L γ w := by linarith

/-- **Nearby truncated points lie in one simplex.** -/
private lemma exists_common_simplex (w₀ : W) (r₀ : ℝ) :
    ∃ (n : ℕ) (σ : B.obj (op (.mk n))) (hσ : StrictMono (L.lv σ)), ∀ᶠ w in 𝓝 w₀,
      unitPath L γ w r₀ ∈ L.star σ hσ ∧ ∀ r, r₀ ≤ r → r ≤ r₀ + 1 →
        ∃ b, L.truncMap (unitPath L γ w r) 1 = point σ b := by
  obtain ⟨n, σ, a, hσ, ha, e⟩ := L.exists_strict_point (unitPath L γ w₀ r₀)
  have hpos := step_pos L γ w₀
  have hcont : Continuous fun w => unitPath L γ w r₀ :=
    (continuous_unitPath L γ).comp (continuous_id.prodMk continuous_const)
  have h1 : ∀ᶠ w in 𝓝 w₀, unitPath L γ w r₀ ∈ L.star σ hσ :=
    hcont.continuousAt.eventually_mem ((L.isOpen_star σ hσ).mem_nhds
      (by rw [← e]; exact L.mem_star_self hσ ha))
  have h2 : ∀ᶠ w in 𝓝 w₀, ‖L.coord (unitPath L γ w r₀) - L.coord (unitPath L γ w₀ r₀)‖ <
      step L γ w₀ / 2 := by
    have hc : Continuous fun w =>
        ‖L.coord (unitPath L γ w r₀) - L.coord (unitPath L γ w₀ r₀)‖ :=
      ((L.coord.continuous.comp hcont).sub continuous_const).norm
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    rw [sub_self, norm_zero]; exact half_pos hpos
  have h3 : ∀ᶠ w in 𝓝 w₀, step L γ w₀ / 2 < step L γ w :=
    continuousAt_const.eventually_lt (step L γ).continuous.continuousAt (half_lt_self hpos)
  refine ⟨n, σ, hσ, ?_⟩
  filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
  refine ⟨hw1, fun r hr hr' => ?_⟩
  have hclose {t : ℝ} (ht : r₀ ≤ t) (ht' : t ≤ r) := unitPath_close L γ w (r := t) (r' := r)
    (abs_le.mpr ⟨by linarith, by linarith⟩)
  refine L.truncMap_mem hσ (η := step L γ w₀ / 2) hw1 (fun m hm => ?_) ?_ ?_
  · have h4 : L.coord (unitPath L γ w₀ r₀) m = 0 := by
      rw [← e, coord_point, vec_apply]
      refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hm ⟨i, h⟩
    have h5 := (L.coord (unitPath L γ w r₀) - L.coord (unitPath L γ w₀ r₀)).norm_coe_le_norm m
    rw [sub_apply, h4, sub_zero, Real.norm_eq_abs] at h5
    exact (le_abs_self _).trans_lt (h5.trans_lt hw2)
  · linarith [hclose le_rfl hr]
  · intro k ρ hρ hmem hbig
    let P : Set (toTop.obj B) := (fun t => unitPath L γ w t) '' Set.Icc r₀ r
    have hP : IsPreconnected P := isPreconnected_Icc.image _
      ((continuous_unitPath L γ).comp (continuous_const.prodMk continuous_id)).continuousOn
    refine L.subset_star_of_isPreconnected hρ hP ?_ ⟨_, ⟨r, ⟨hr, le_rfl⟩, rfl⟩, hmem⟩
      ⟨r₀, ⟨le_rfl, hr⟩, rfl⟩
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩ j
    have h5 := (L.coord (unitPath L γ w t) -
      L.coord (unitPath L γ w r)).norm_coe_le_norm (L.lv ρ j)
    rw [sub_apply, Real.norm_eq_abs] at h5
    have h6 := (abs_le.mp (h5.trans (hclose ht ht'))).1
    have h7 := step_pos L γ w
    have h8 := hbig j
    dsimp only at h6 h8 ⊢
    linarith

/-- A continuous lift to the realization of `F` of the truncations of the points of the paths `γ` at
time `i`, in units of half the step size. -/
def Stage (i : ℕ) : Type _ :=
  {X : C(W, toTop.obj F) // ∀ w, toTop.map q (X w) = L.truncMap (unitPath L γ w i) 1}

variable {L q γ}

omit [Fibration q] in
private lemma Stage.canSlide {i : ℕ} (X : Stage L q γ i) (w : W) {r : ℝ} (h : (i : ℝ) ≤ r)
    (h' : r ≤ i + 1) :
    CanSlide q L (unitPath L γ w i) (X.1 w) (L.truncMap (unitPath L γ w r) 1) := by
  obtain ⟨n, σ, hσ, he⟩ := exists_common_simplex L γ w i
  obtain ⟨h1, h2⟩ := he.self_of_nhds
  refine ⟨n, σ, hσ, h1, ?_, h2 r h h'⟩
  rw [X.2]; exact h2 i le_rfl (by linarith)

/-- The continuous lift of the truncated paths on the unit of time after `i` which starts at a given
lift at time `i`. -/
def Stage.lift {i : ℕ} (X : Stage L q γ i) : C(W × I, toTop.obj F) :=
  ⟨fun p => slide q L (unitPath L γ p.1 i) (X.1 p.1) (L.truncMap (unitPath L γ p.1 (i + p.2)) 1),
    by
      refine continuous_slide q L (X.1.continuous.comp continuous_fst) ?_ fun p₀ => ?_
      · refine (continuous_eval_const (1 : I)).comp (L.truncMap.continuous.comp
          ((continuous_unitPath L γ).comp (continuous_fst.prodMk (continuous_const.add
            (continuous_subtype_val.comp continuous_snd)))))
      · obtain ⟨n, σ, hσ, he⟩ := exists_common_simplex L γ p₀.1 i
        refine ⟨n, σ, hσ, ?_⟩
        filter_upwards [continuous_fst.continuousAt.eventually he] with p hp
        refine ⟨hp.1, ?_, hp.2 _ (by linarith [p.2.2.1]) (by linarith [p.2.2.2])⟩
        rw [X.2]; exact hp.2 i le_rfl (by linarith)⟩

/-- Let `q` be a Kan fibration to a levelled simplicial set. At time zero, the continuous lift
starting at a given lift is this lift. -/
lemma Stage.lift_zero {i : ℕ} (X : Stage L q γ i) (w : W) : X.lift (w, 0) = X.1 w := by
  change slide q L (unitPath L γ w i) (X.1 w)
    (L.truncMap (unitPath L γ w (i + ((0 : I) : ℝ))) 1) = _
  have h := X.canSlide w (r := i) le_rfl (by linarith)
  have e : (i : ℝ) + ((0 : I) : ℝ) = i := add_zero (i : ℝ)
  rw [e, ← X.2 w]
  rw [← X.2 w] at h
  exact slide_self q L h

/-- Let `q` be a Kan fibration to a levelled simplicial set. The continuous lift starting at a given
lift at time `i` lies over the path of truncated points on the unit of time after `i`. -/
lemma Stage.map_lift {i : ℕ} (X : Stage L q γ i) (w : W) (t : I) :
    toTop.map q (X.lift (w, t)) = L.truncMap (unitPath L γ w (i + t)) 1 :=
  map_slide q L (X.canSlide w (by linarith [t.2.1]) (by linarith [t.2.2]))

/-- The lift at time `i + 1` at the end of the unit of time starting with a given lift at time
`i`. -/
def Stage.next {i : ℕ} (X : Stage L q γ i) : Stage L q γ (i + 1) :=
  ⟨X.lift.comp ⟨fun w => (w, 1), continuous_id.prodMk continuous_const⟩, fun w => by
    refine (X.map_lift w 1).trans ?_
    have e : (i : ℝ) + ((1 : I) : ℝ) = ((i + 1 : ℕ) : ℝ) := (Nat.cast_succ i).symm
    rw [e]⟩

/-- Let `q` be a Kan fibration to a levelled simplicial set. For a constant path, the continuous
lift starting at a given lift is constant. -/
lemma Stage.lift_of_const {i : ℕ} (X : Stage L q γ i) (w : W) (h : ∀ s, γ w s = γ w 0) (t : I) :
    X.lift (w, t) = X.1 w := by
  have h' (r r' : ℝ) : unitPath L γ w r = unitPath L γ w r' := (h _).trans (h _).symm
  change slide q L _ (X.1 w) (L.truncMap (unitPath L γ w (i + (t : ℝ))) 1) = _
  have hc := X.canSlide w (r := i) le_rfl (by linarith)
  rw [h' (i + (t : ℝ)) i, ← X.2 w]
  rw [← X.2 w] at hc
  exact slide_self q L hc

end SSet.Levelling
