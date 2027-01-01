/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Closeness

/-!
# A continuous step size for families of paths in a levelled simplicial set

For a continuous family of paths in the realization of a levelled simplicial set, a continuous
positive function of the path bounds the times between which the level coordinates stay close.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite Convexity Topology

namespace SSet.Levelling

open Realization

local notation "I" => unitInterval

variable {B : SSet.{u}} (L : Levelling B) {W : Type*} [TopologicalSpace W]
  (γ : C(W, C(I, toTop.obj B)))

/-- The path `γ w` extended to all real times by its ends. -/
def ext (w : W) (s : ℝ) : toTop.obj B := γ w (Set.projIcc 0 1 zero_le_one s)

/-- The point `ext γ w s` depends continuously on the parameter `w` and on the time `s`. -/
lemma continuous_ext : Continuous fun p : W × ℝ => ext γ p.1 p.2 :=
  ContinuousEval.continuous_eval.comp ((γ.continuous.comp continuous_fst).prodMk
    ((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_snd))

/-- The quantity bounded below by the step size. -/
private def gap (w : W) (p : I × I) : ℝ :=
  max |(p.1 : ℝ) - p.2| (‖L.coord (γ w p.2)‖ / 2 - ‖L.coord (γ w p.1) - L.coord (γ w p.2)‖)

private lemma coord_norm_pos (z : toTop.obj B) : 0 < ‖L.coord z‖ := by
  obtain ⟨⟨k⟩, τ, b, rfl⟩ := exists_point z
  rw [coord_point]; exact vec_norm_pos _ _

private lemma continuous_gap : Continuous fun p : W × (I × I) => gap L γ p.1 p.2 := by
  have h1 : Continuous fun p : W × (I × I) => L.coord (γ p.1 p.2.1) :=
    L.coord.continuous.comp (ContinuousEval.continuous_eval.comp
      ((γ.continuous.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))
  have h2 : Continuous fun p : W × (I × I) => L.coord (γ p.1 p.2.2) :=
    L.coord.continuous.comp (ContinuousEval.continuous_eval.comp
      ((γ.continuous.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
  refine Continuous.max ?_ ((h2.norm.div_const 2).sub (h1.sub h2).norm)
  exact ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).abs

private lemma gap_pos (w : W) (p : I × I) : 0 < gap L γ w p := by
  by_cases h : p.1 = p.2
  · refine lt_max_of_lt_right ?_
    rw [h, sub_self, norm_zero, sub_zero]
    exact half_pos (L.coord_norm_pos _)
  · exact lt_max_of_lt_left (abs_pos.mpr (sub_ne_zero.mpr fun h' => h (Subtype.ext h')))

/-- **A continuous step size.** Let `γ` be a continuous family of paths in the realization of a
levelled simplicial set, parametrized by a space `W`. There is a positive continuous function `δ` on
`W` such that, for every `w` and all times `s` and `s'` closer than `δ w`, the distance between the
level coordinates of `γ w` at `s` and at `s'` is at most half the norm of those at `s'` minus
`δ w`. -/
lemma exists_step : ∃ δ : C(W, ℝ), (∀ w, 0 < δ w) ∧ ∀ w s s', |s - s'| < δ w →
    ‖L.coord (ext γ w s) - L.coord (ext γ w s')‖ ≤ ‖L.coord (ext γ w s')‖ / 2 - δ w := by
  let δ : W → ℝ := fun w => sInf (gap L γ w '' Set.univ)
  have hc : Continuous δ := isCompact_univ.continuous_sInf (continuous_gap L γ)
  have hmin (w : W) : ∃ p, δ w = gap L γ w p := by
    have hcw : Continuous (gap L γ w) :=
      (continuous_gap L γ).comp (continuous_const.prodMk continuous_id)
    obtain ⟨p, -, hp⟩ := isCompact_univ.exists_sInf_image_eq Set.univ_nonempty hcw.continuousOn
    exact ⟨p, hp⟩
  have hle (w : W) (p : I × I) : δ w ≤ gap L γ w p :=
    csInf_le ⟨0, by rintro _ ⟨p, -, rfl⟩; exact (gap_pos L γ w p).le⟩ ⟨p, trivial, rfl⟩
  refine ⟨⟨δ, hc⟩, fun w => ?_, fun w s s' h => ?_⟩
  · obtain ⟨p, hp⟩ := hmin w
    change 0 < δ w
    rw [hp]; exact gap_pos L γ w p
  · let p : I × I := (Set.projIcc 0 1 zero_le_one s, Set.projIcc 0 1 zero_le_one s')
    have h1 : |(p.1 : ℝ) - p.2| ≤ |s - s'| := Set.abs_projIcc_sub_projIcc zero_le_one
    have h2 := hle w p
    have h3 : δ w ≤ ‖L.coord (γ w p.2)‖ / 2 - ‖L.coord (γ w p.1) - L.coord (γ w p.2)‖ :=
      (le_max_iff.mp h2).resolve_left fun h' => absurd (h'.trans h1) (not_le.mpr h)
    change ‖L.coord (γ w p.1) - L.coord (γ w p.2)‖ ≤ ‖L.coord (γ w p.2)‖ / 2 - δ w
    linarith

end SSet.Levelling
