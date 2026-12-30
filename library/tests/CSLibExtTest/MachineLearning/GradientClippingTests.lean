/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GradientClipping
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Tests for clipping a gradient by value

* For $d = 1$, $c > 0$ and a nonzero gradient, the cosine of the angle between the gradient and its
  clipping is $1$.
* For $g = (3, 1)$ and $c = 1$, the clipping is $(1, 1)$, which differs from $g$, and the cosine of
  the angle between them is $2/\sqrt 5$, larger than $1/\sqrt 2$.
* For $c > 0$ and a nonzero gradient $g$, clipping by norm, $\min(1, c/\lVert g \rVert)\, g$, makes
  the angle $0$ with $g$.

The first and last examples assume $c > 0$ and a nonzero gradient; every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.GradientClipping

open InnerProductGeometry Cslib.MachineLearning.GradientClipping

/-- For $d = 1$, $c > 0$ and a nonzero gradient, the cosine of the angle between the gradient and
its clipping is $1$. -/
example {c : ℝ} (hc : 0 < c) {g : EuclideanSpace ℝ (Fin 1)} (hg : g ≠ 0) :
    Real.cos (angle g (clipValue c hc.le g)) = 1 :=
  (one_div_sqrt_le_cos_angle_clipValue hc hg).2.2 (by simp)

/-- For $g = (3, 1)$ and $c = 1$, the clipping is $(1, 1)$, which differs from $g$. -/
example : clipValue 1 zero_le_one (WithLp.toLp 2 ![3, 1] : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![1, 1] ∧
    clipValue 1 zero_le_one (WithLp.toLp 2 ![3, 1] : EuclideanSpace ℝ (Fin 2)) ≠
      WithLp.toLp 2 ![3, 1] := by
  refine ⟨PiLp.ext fun i => ?_, fun h => ?_⟩
  · fin_cases i <;> simp [clipValue, Set.coe_projIcc]
  · have := (clipValue_eq_self_iff zero_le_one _).1 h 0
    norm_num at this

/-- For $g = (3, 1)$ and $c = 1$, the cosine of the angle between $g$ and its clipping is
$2/\sqrt 5$, larger than $1/\sqrt 2$. -/
example : Real.cos (angle (WithLp.toLp 2 ![3, 1] : EuclideanSpace ℝ (Fin 2))
      (clipValue 1 zero_le_one (WithLp.toLp 2 ![3, 1]))) = 2 / √5 ∧
    1 / √2 < Real.cos (angle (WithLp.toLp 2 ![3, 1] : EuclideanSpace ℝ (Fin 2))
      (clipValue 1 zero_le_one (WithLp.toLp 2 ![3, 1]))) := by
  have hclip : clipValue 1 zero_le_one (WithLp.toLp 2 ![3, 1] : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![1, 1] := PiLp.ext fun i => by
    fin_cases i <;> simp [clipValue, Set.coe_projIcc]
  have hg : (WithLp.toLp 2 ![3, 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    norm_num at this
  have h2 := (one_div_sqrt_le_cos_angle_clipValue (c := 1) one_pos hg).2.1 (by simp)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h2
  refine ⟨?_, h2⟩
  rw [hclip, cos_angle, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, PiLp.inner_apply]
  simp only [Fin.sum_univ_two, Real.inner_apply, Real.norm_eq_abs, sq_abs]
  norm_num
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.sqrt_mul (by norm_num)]
  have h2pos : 0 < √2 := by positivity
  have h5pos : 0 < √5 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- For $c > 0$ and a nonzero gradient $g$, clipping by norm makes the angle $0$ with $g$. -/
example {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) :
    angle g (min 1 (c / ‖g‖) • g) = 0 := by
  rw [angle_smul_right_of_pos _ _ (lt_min one_pos (div_pos hc (norm_pos_iff.2 hg))),
    angle_self hg]

end CSLibExtTest.MachineLearning.GradientClipping
