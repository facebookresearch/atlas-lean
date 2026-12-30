/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.AlternatingGradientPlay
public import MathlibExt.Analysis.Numerical.PeriodicYeeEnergy
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Tests for simultaneous and alternating gradient play

On the line with $A = B = 1$, the identity map, which satisfies the adjoint relation, the
alternating play with $\eta = 1$ from $(1, 0)$ visits $(1, 1)$, $(0, 1)$, $(-1, 0)$, $(-1, -1)$,
$(0, -1)$ and has period six; over one period the staggered sums of $x$ and of $y$ are $0$, and
$(0, 0)$ is the only equilibrium. The simultaneous play with $\eta = 1$ doubles the squared
distance to $(0, 0)$ at every step, so from $(1, 0)$ it is $2^T$. With $\eta = 2$, where
$|\eta| L < 2$ fails for $L = 1$, the alternating play from $(1, 0)$ is
$((-1)^{T} (2T + 1), (-1)^{T} (2T + 2))$ after $T + 1$ steps, so it is unbounded. With $A = 0$ and
$B = 0$ both plays stay where they start. For a continuous linear map between complete spaces its
adjoint and its operator norm satisfy the hypotheses of the bounds on alternating play. Finally the
energy identity of the periodic staggered leapfrog update is derived from the invariant of
alternating play.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.AlternatingGradientPlay

open MathlibExt.GameTheory.AlternatingGradientPlay Filter Finset

-- The identity map of the line, playing the roles of `A` and of `B`.
@[nolint docBlame]
abbrev one : ℝ →ₗ[ℝ] ℝ := LinearMap.id

-- On the line the identity map is its own adjoint.
theorem one_adjoint : ∀ x y : ℝ, inner ℝ x (one y) = inner ℝ (one x) y := fun _ _ => rfl

/-- On the line with `A = 1` and `η = 1`, the alternating play from `(1, 0)` visits
`(1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)` and is back at `(1, 0)` after six steps. -/
example :
    (alternatingStep one one 1)^[1] ((1 : ℝ), (0 : ℝ)) = (1, 1) ∧
    (alternatingStep one one 1)^[2] ((1 : ℝ), (0 : ℝ)) = (0, 1) ∧
    (alternatingStep one one 1)^[3] ((1 : ℝ), (0 : ℝ)) = (-1, 0) ∧
    (alternatingStep one one 1)^[4] ((1 : ℝ), (0 : ℝ)) = (-1, -1) ∧
    (alternatingStep one one 1)^[5] ((1 : ℝ), (0 : ℝ)) = (0, -1) ∧
    (alternatingStep one one 1)^[6] ((1 : ℝ), (0 : ℝ)) = (1, 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Function.iterate_succ_apply', alternatingStep]

/-- On the line with `A = 1` and `η = 1`, the alternating play from `(1, 0)` has period six. -/
example (T : ℕ) :
    (alternatingStep one one 1)^[T + 6] ((1 : ℝ), (0 : ℝ)) =
      (alternatingStep one one 1)^[T] ((1 : ℝ), (0 : ℝ)) := by
  have h6 : (alternatingStep one one 1)^[6] ((1 : ℝ), (0 : ℝ)) = (1, 0) := by
    norm_num [Function.iterate_succ_apply', alternatingStep]
  rw [Function.iterate_add_apply, h6]

/-- On the line with `A = 1` and `η = 1`, one simultaneous step doubles the squared distance to
`(0, 0)`, so from `(1, 0)` it is `2 ^ T` after `T` steps. -/
example (T : ℕ) :
    (∀ p : ℝ × ℝ, sqDist (simultaneousStep one one 1 p) = 2 * sqDist p) ∧
    sqDist ((simultaneousStep one one 1)^[T] ((1 : ℝ), (0 : ℝ))) = 2 ^ T := by
  have hstep : ∀ p : ℝ × ℝ, sqDist (simultaneousStep one one 1 p) = 2 * sqDist p := by
    intro p
    rw [(step_identities one_adjoint 1 p).1]
    simp only [sqDist, one, LinearMap.id_apply]
    ring
  refine ⟨hstep, ?_⟩
  induction T with
  | zero => simp [sqDist]
  | succ T ih => rw [Function.iterate_succ_apply', hstep, ih, pow_succ]; ring

-- The alternating play on the line with `A = 1` and `η = 2`, from `(1, 0)`.
@[nolint docBlame]
noncomputable def wide (T : ℕ) : ℝ × ℝ := (alternatingStep one one 2)^[T] (1, 0)

-- The closed form of that play after `T + 1` steps.
theorem wide_succ (T : ℕ) :
    wide (T + 1) = ((-1 : ℝ) ^ T * (2 * (T : ℝ) + 1), (-1 : ℝ) ^ T * (2 * (T : ℝ) + 2)) := by
  induction T with
  | zero => norm_num [wide, alternatingStep]
  | succ T ih =>
    have h : wide (T + 1 + 1) = alternatingStep one one 2 (wide (T + 1)) := by
      simp only [wide]
      rw [Function.iterate_succ_apply' _ (T + 1)]
    rw [h, ih]
    simp only [alternatingStep, one, LinearMap.id_apply, smul_eq_mul, Prod.mk.injEq]
    push_cast
    constructor <;> ring

/-- On the line with `A = 1` and `η = 2`, where `|η| L < 2` fails for `L = 1`, the alternating
play from `(1, 0)` is `(1, 2), (-3, -4), (5, 6), …` and is unbounded. -/
example :
    wide 1 = (1, 2) ∧ wide 2 = (-3, -4) ∧ wide 3 = (5, 6) ∧
    ∀ C : ℝ, ∃ T, C < sqDist (wide T) := by
  refine ⟨by norm_num [wide_succ 0], by norm_num [wide_succ 1], by norm_num [wide_succ 2],
    fun C => ?_⟩
  obtain ⟨T, hT⟩ := exists_nat_gt C
  refine ⟨T + 1, ?_⟩
  rw [wide_succ]
  have hsign : ((-1 : ℝ) ^ T) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  simp only [sqDist, Real.norm_eq_abs, sq_abs, mul_pow, hsign, one_mul]
  have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  nlinarith

/-- On the line with `A = B = 1` and `η = 1`, over one period of the alternating play from
`(1, 0)` the sum of `x` after the steps `1, …, 6` and the sum of `y` before them are `0`. -/
example :
    ∑ t ∈ range 6, ((alternatingStep one one 1)^[t + 1] ((1 : ℝ), (0 : ℝ))).1 = 0 ∧
    ∑ t ∈ range 6, ((alternatingStep one one 1)^[t] ((1 : ℝ), (0 : ℝ))).2 = 0 := by
  constructor <;>
    norm_num [sum_range_succ, Function.iterate_succ_apply', alternatingStep]

/-- On the line with `A = B = 1`, the only equilibrium, and the only saddle point of `x y`, is
`(0, 0)`. -/
example (x y : ℝ) :
    ((∀ x' : ℝ, inner ℝ x (one y) ≤ inner ℝ x' (one y)) ∧
      ∀ y' : ℝ, inner ℝ x (one y') ≤ inner ℝ x (one y)) ↔ x = 0 ∧ y = 0 := by
  rw [saddle_point_iff one_adjoint]
  simp only [one, LinearMap.id_apply]
  exact and_comm

/-- With `A = 0` and `B = 0` both plays stay where they start. -/
example {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (η : ℝ) (p : E × F) :
    simultaneousStep (0 : F →ₗ[ℝ] E) 0 η p = p ∧ alternatingStep (0 : F →ₗ[ℝ] E) 0 η p = p := by
  simp [simultaneousStep, alternatingStep]

/-- For a continuous linear map between complete real inner product spaces, its adjoint is a valid
`B` and its operator norm a valid `L`, so that the alternating play with `|η| ‖A‖ < 2` keeps
`(2 - |η| ‖A‖) / (2 + |η| ‖A‖)` and `(2 + |η| ‖A‖) / (2 - |η| ‖A‖)` times its first squared
distance to `(0, 0)` as bounds. -/
example {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (A : F →L[ℝ] E) (η : ℝ)
    (hη : |η| * ‖A‖ < 2) (p₀ : E × F) (T : ℕ) :
    (2 - |η| * ‖A‖) / (2 + |η| * ‖A‖) * sqDist p₀ ≤
        sqDist ((alternatingStep (A : F →ₗ[ℝ] E)
          ((ContinuousLinearMap.adjoint A : E →L[ℝ] F) : E →ₗ[ℝ] F) η)^[T] p₀) ∧
      sqDist ((alternatingStep (A : F →ₗ[ℝ] E)
          ((ContinuousLinearMap.adjoint A : E →L[ℝ] F) : E →ₗ[ℝ] F) η)^[T] p₀) ≤
        (2 + |η| * ‖A‖) / (2 - |η| * ‖A‖) * sqDist p₀ := by
  have hB : ∀ (x : E) (y : F), inner ℝ x ((A : F →ₗ[ℝ] E) y) =
      inner ℝ (((ContinuousLinearMap.adjoint A : E →L[ℝ] F) : E →ₗ[ℝ] F) x) y :=
    fun x y => (ContinuousLinearMap.adjoint_inner_left A y x).symm
  have hA : ∀ y : F, ‖(A : F →ₗ[ℝ] E) y‖ ≤ ‖A‖ * ‖y‖ := fun y => A.le_opNorm y
  exact (alternating_play_bounded hB (norm_nonneg A) hA η).2 hη p₀ T

open MathlibExt.Analysis.Numerical.PeriodicLeapfrogStencil
  MathlibExt.Analysis.Numerical.PeriodicYeeEnergy Matrix in
/-- The energy identity of the periodic staggered leapfrog update is a case of the invariant of
alternating play: with `x = v`, `y = u`, `η = 1`, `A = c dt D₊ᵀ` and `B = c dt D₊` on Euclidean
space, the grid energy is `h` times the invariant. -/
example {N : ℕ} (h c dt : ℝ) (u v : Fin N → ℝ) :
    yeeEnergy h c dt (leapfrogStep h c dt u v).1 (leapfrogStep h c dt u v).2 =
      yeeEnergy h c dt u v := by
  let A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (c * dt) • toEuclideanLin (dPlusMatrix (N := N) h)ᵀ
  let B : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (c * dt) • toEuclideanLin (dPlusMatrix (N := N) h)
  have hdot : ∀ a b : Fin N → ℝ,
      a ⬝ᵥ (dPlusMatrix h *ᵥ b) = ((dPlusMatrix h)ᵀ *ᵥ a) ⬝ᵥ b := fun a b => by
    rw [dotProduct_mulVec, mulVec_transpose]
  have hB : ∀ x y, inner ℝ x (A y) = inner ℝ (B x) y := by
    intro x y
    simp only [A, B, LinearMap.smul_apply, toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, WithLp.ofLp_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    rw [hdot]
  have hw : ∀ a b : Fin N → ℝ, weightedInner h a b = h * (a ⬝ᵥ b) := fun _ _ => rfl
  have hnorm : ∀ w : Fin N → ℝ, ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin N))‖ ^ 2 = w ⬝ᵥ w :=
    fun w => by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial]
  have henergy : ∀ a b : Fin N → ℝ, yeeEnergy h c dt a b =
      h * turnInvariant A 1 (WithLp.toLp 2 b, WithLp.toLp 2 a) := by
    intro a b
    have e2 : inner ℝ (WithLp.toLp 2 b : EuclideanSpace ℝ (Fin N)) (A (WithLp.toLp 2 a)) =
        c * dt * (((dPlusMatrix h)ᵀ *ᵥ a) ⬝ᵥ b) := by
      simp only [A, LinearMap.smul_apply, real_inner_smul_right, toLpLin_apply,
        EuclideanSpace.inner_toLp_toLp, star_trivial]
    simp only [turnInvariant, hnorm, e2, yeeEnergy, weightedNormSq, hw, scaledForwardDifference,
      dotProduct_smul, smul_eq_mul, ← dPlusMatrix_mulVec, hdot]
    ring
  have hstep : alternatingStep A B 1 (WithLp.toLp 2 v, WithLp.toLp 2 u) =
      (WithLp.toLp 2 (leapfrogStep h c dt u v).2, WithLp.toLp 2 (leapfrogStep h c dt u v).1) := by
    simp only [alternatingStep, leapfrogStep, A, B, one_smul, LinearMap.smul_apply, toLpLin_apply,
      dPlusAdjoint, ← dPlusMatrix_mulVec, WithLp.toLp_sub, WithLp.toLp_add, WithLp.toLp_smul,
      WithLp.ofLp_sub, WithLp.ofLp_smul]
  rw [henergy, henergy, ← hstep, (step_identities hB 1 _).2]

end MathlibExtTest.GameTheory.AlternatingGradientPlay
