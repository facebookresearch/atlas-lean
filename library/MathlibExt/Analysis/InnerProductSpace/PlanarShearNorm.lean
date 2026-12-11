/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean norm of a planar shear

For the map $(x,y)\mapsto(x+sy,y)$ the maximal stretching factor is
$(\sqrt{s^2+4}+|s|)/2$. For nonzero shear parameters the maximizing vectors form a single line.
-/

public section

open Real Matrix

namespace PlanarShearNorm

local notation "P" => EuclideanSpace ℝ (Fin 2)
local notation "M" => Matrix (Fin 2) (Fin 2) ℝ
private noncomputable abbrev op (A : M) : P →L[ℝ] P := A.toEuclideanLin.toContinuousLinearMap
private noncomputable abbrev S (s : ℝ) : M := !![1, s; 0, 1]
private noncomputable abbrev K (s : ℝ) := (sqrt (s ^ 2 + 4) + |s|) / 2
private noncomputable abbrev sign' (s : ℝ) : ℝ := if s < 0 then -1 else 1

private theorem norm_sq (v : P) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private theorem action_sq (A : M) (v : P) : ‖op A v‖ ^ 2 =
    (A 0 0 * v 0 + A 0 1 * v 1) ^ 2 + (A 1 0 * v 0 + A 1 1 * v 1) ^ 2 := by
  rw [norm_sq]
  change ((A *ᵥ v.ofLp) 0) ^ 2 + ((A *ᵥ v.ofLp) 1) ^ 2 = _
  simp only [mulVec, dotProduct, Fin.sum_univ_two]

private theorem k_pos (s : ℝ) : 0 < K s := by unfold K; positivity

private theorem k_quad (s : ℝ) : K s ^ 2 - |s| * K s - 1 = 0 := by
  unfold K; nlinarith [sq_sqrt (show 0 ≤ s ^ 2 + 4 by positivity), sq_abs s]

private theorem deficit (s : ℝ) (v : P) :
    K s * ((K s * ‖v‖) ^ 2 - ‖op (S s) v‖ ^ 2) = |s| * (K s * v 0 - sign' s * v 1) ^ 2 := by
  have h := k_quad s
  rw [mul_pow, norm_sq, action_sq]
  change K s * (K s ^ 2 * _ - ((1 * v 0 + s * v 1)^2 + (0 * v 0 + 1 * v 1)^2)) = _
  simp only [one_mul, zero_mul, zero_add]
  by_cases hs : s < 0
  · simp [sign', hs, abs_of_neg hs] at h ⊢
    linear_combination (K s * (v 0 ^ 2 + v 1 ^ 2) - s * v 1 ^ 2) * h
  · simp [sign', hs, abs_of_nonneg (le_of_not_gt hs)] at h ⊢
    linear_combination (K s * (v 0 ^ 2 + v 1 ^ 2) + s * v 1 ^ 2) * h

private theorem upper (s : ℝ) (v : P) : ‖op (S s) v‖ ≤ K s * ‖v‖ := by
  have h := deficit s v
  have nonneg : 0 ≤ K s * ((K s * ‖v‖) ^ 2 - ‖op (S s) v‖ ^ 2) := by rw [h]; positivity
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (k_pos s).le (norm_nonneg _))).mp
    (sub_nonneg.mp (nonneg_of_mul_nonneg_right nonneg (k_pos s)))

private theorem eq_iff (s : ℝ) (v : P) : ‖op (S s) v‖ = K s * ‖v‖ ↔
    s = 0 ∨ K s * v 0 = sign' s * v 1 := by
  have h := deficit s v
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (k_pos s).le (norm_nonneg _))]
  constructor
  · intro he; rw [he, sub_self, mul_zero] at h
    rcases mul_eq_zero.mp h.symm with hz | hz
    · exact Or.inl (abs_eq_zero.mp hz)
    · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp hz))
  · intro he
    have hz : |s| * (K s * v 0 - sign' s * v 1) ^ 2 = 0 := by
      rcases he with rfl | he
      · simp
      · rw [he, sub_self]; ring
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (h.trans hz)).resolve_left (k_pos s).ne')).symm

private theorem witness (s : ℝ) : ∃ v : P, v ≠ 0 ∧ ‖op (S s) v‖ = K s * ‖v‖ := by
  let v : P := WithLp.toLp 2 ![sign' s, K s]
  refine ⟨v, fun h => (k_pos s).ne' (congrArg (fun x : P => x 1) h), (eq_iff s v).mpr (Or.inr ?_)⟩
  change K s * sign' s = sign' s * K s
  ring

/-- **Euclidean operator norm of a planar shear.**
For real $s$, the linear map $(x,y)\mapsto(x+sy,y)$ on the Euclidean plane has operator norm
$(\sqrt{s^2+4}+|s|)/2$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.2, Exercise
8.2.5(c), p. 32, poses the unit-shear calculation. The explicit answer and the family of all
real shear parameters are derived here. -/
theorem opNorm_shear (s : ℝ) : ‖(!![1, s; 0, 1] : M).toEuclideanLin.toContinuousLinearMap‖ =
    (sqrt (s ^ 2 + 4) + |s|) / 2 := by
  refine le_antisymm ((op (S s)).opNorm_le_bound (k_pos s).le (upper s)) ?_
  obtain ⟨v, hv, he⟩ := witness s
  exact (le_of_mul_le_mul_right (he ▸ (op (S s)).le_opNorm v) (norm_pos_iff.mpr hv))

/-- **Vectors attaining the norm of a planar shear.**
Write $K=(\sqrt{s^2+4}+|s|)/2$ and $S(x,y)=(x+sy,y)$. Then $\|S v\|=\|S\|\|v\|$ exactly
when $s=0$ or $K v_1=\operatorname{sgn}(s)v_2$. Thus the identity attains its norm in every
direction, whereas every nonzero shear has one maximizing line, including the zero vector.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.2, Exercise
8.2.5(c), p. 32, asks only for the operator norm of the unit shear. The equality criterion and
the dependence on the shear parameter are derived here. -/
theorem norm_eq_iff (s : ℝ) (v : P) :
    let A := (!![1, s; 0, 1] : M).toEuclideanLin.toContinuousLinearMap
    ‖A v‖ = ‖A‖ * ‖v‖ ↔ s = 0 ∨ (sqrt (s ^ 2 + 4) + |s|) / 2 * v 0 =
      (if s < 0 then -1 else 1) * v 1 := by
  dsimp only; rw [opNorm_shear]; exact eq_iff s v

private theorem norm_from_squares (A : M) (k : ℝ) (hk : 0 ≤ k)
    (hu : ∀ v : P, ‖op A v‖ ^ 2 ≤ k ^ 2 * ‖v‖ ^ 2)
    (hz : ‖op A (WithLp.toLp 2 ![0, 1] : P)‖ ^ 2 = k ^ 2) : ‖op A‖ = k := by
  let z : P := WithLp.toLp 2 ![0, 1]
  have h1 : ‖z‖ = 1 := by
    have H := norm_sq z
    change ‖z‖ ^ 2 = (0 : ℝ) ^ 2 + 1 ^ 2 at H
    nlinarith [norm_nonneg z]
  have he : ‖op A z‖ = k := (sq_eq_sq₀ (norm_nonneg _) hk).mp hz
  refine le_antisymm ((op A).opNorm_le_bound hk fun v => ?_) ?_
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk (norm_nonneg _))).mp
    rw [mul_pow]; exact hu v
  · have H := (op A).le_opNorm z; rwa [he, h1, mul_one] at H

/-- **Four Euclidean operator norms in the plane.**
In the Euclidean plane the diagonal map $(x,y)\mapsto(x,2y)$ has norm $2$, the quarter-turn
$(x,y)\mapsto(y,-x)$ has norm $1$, the shear $(x,y)\mapsto(x+y,y)$ has norm $(1+\sqrt5)/2$,
and the map $(x,y)\mapsto(y,0)$ has norm $1$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.2, Exercise 8.2.5(a–d), p. 32. The four norm values are derived here. -/
theorem four_planar_norms :
    ‖(!![1, 0; 0, 2] : M).toEuclideanLin.toContinuousLinearMap‖ = 2 ∧
    ‖(!![0, 1; -1, 0] : M).toEuclideanLin.toContinuousLinearMap‖ = 1 ∧
    ‖(!![1, 1; 0, 1] : M).toEuclideanLin.toContinuousLinearMap‖ = (sqrt 5 + 1) / 2 ∧
    ‖(!![0, 1; 0, 0] : M).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply norm_from_squares _ _ (by norm_num)
    · intro v; rw [action_sq, norm_sq]; norm_num; nlinarith [sq_nonneg (v 0)]
    · rw [action_sq]; norm_num
  · apply norm_from_squares _ _ (by norm_num)
    · intro v; rw [action_sq, norm_sq]; norm_num; linarith
    · rw [action_sq]; norm_num
  · rw [opNorm_shear]; norm_num
  · apply norm_from_squares _ _ (by norm_num)
    · intro v; rw [action_sq, norm_sq]; norm_num; nlinarith [sq_nonneg (v 0)]
    · rw [action_sq]; norm_num

end PlanarShearNorm
