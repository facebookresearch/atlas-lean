/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.RiccatiObserver
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

open Matrix Set Filter MathlibExt.Analysis.Control.RiccatiObserver
open scoped Topology

namespace MathlibExtTest.Analysis.Control.RiccatiObserver

/-- Real `1 × 1` matrices. -/
abbrev M1 := Matrix (Fin 1) (Fin 1) ℝ

/-- Real vectors with one coordinate. -/
abbrev V1 := Fin 1 → ℝ

/-! ### The definitions on scalar examples -/

/-- `estimate L z y = z + L y`: `1 + 2 * 3 = 7`. -/
example : estimate (2 : M1) (fun _ => 1) (fun _ => 3) = fun _ => 7 := by
  ext i
  simp [estimate, ofNat_mulVec]
  norm_num

/-- `observerArgument H C K L z y = H x̂ + K (y - C x̂)` with `x̂ = z + L y`: for `H = 2`, `C = 1`,
`K = 3`, `L = 0`, `z = 1` and `y = 5`, `x̂ = 1` and `v = 2 * 1 + 3 * (5 - 1) = 14`. -/
example : observerArgument (2 : M1) (1 : M1) (3 : M1) (0 : M1) (fun _ => 1) (fun _ => 5) =
    fun _ => 14 := by
  ext i
  simp [observerArgument, estimate, ofNat_mulVec]
  norm_num

/-- The observer field `M z + (M L + J) y + N G f(v)`: for `A = -1`, `C = G = H = J = 1`,
`L = K = 0` and `f = 0` it is `-2 z + y`, as `M = -2`, `M L + J = 1` and `N = 1`. -/
example (y z : V1) :
    field (-1 : M1) (1 : M1) (1 : M1) (1 : M1) (1 : M1) (0 : M1) (0 : M1)
      (fun _ : V1 => (0 : V1)) y z = -(2 : ℝ) • z + y := by
  ext i
  simp [field, sub_mulVec, neg_mulVec]
  ring

/-- The Riccati matrix of the scalar example below: `M = -2` and `N = 1`, so
`Mᵀ P + P M + P N G Gᵀ Nᵀ P + ℓ² (H - K C)ᵀ (H - K C) = -2 - 2 + 1 + 1 = -2` for `P = ℓ = 1`. -/
theorem riccatiMatrix_example :
    riccatiMatrix (-1 : M1) (1 : M1) (1 : M1) (1 : M1) (1 : M1) (0 : M1) (0 : M1) (1 : M1) 1
      ((1 : ℝ) ^ 2 • 1) = -2 := by
  rw [riccatiMatrix_one_smul_one]
  simp only [one_pow, one_smul, Matrix.zero_mul, sub_zero, Matrix.mul_one, Matrix.one_mul,
    transpose_sub, transpose_neg, transpose_one]
  norm_num

/-! ### Non-vacuity: a solution to which Theorem 1 applies

The scalar system `ẋ = -x` (`A = -1`, `G = H = C = 1`, `f = 0`) with the observer gains `J = 1`,
`L = K = 0`, Lyapunov matrix `P = 1` and `ℓ = 1`. Its solution `x(t) = e^{-t}` and the observer
solution `z(t) = e^{-t} - e^{-2t}` (`ż = -2 z + y`) satisfy every hypothesis of Theorem 1; the
error is `e(t) = e^{-2t}`. -/

/-- The Riccati inequality of the example holds. -/
theorem neg_riccatiMatrix_example_posDef :
    (-riccatiMatrix (-1 : M1) (1 : M1) (1 : M1) (1 : M1) (1 : M1) (0 : M1) (0 : M1) (1 : M1) 1
      ((1 : ℝ) ^ 2 • 1)).PosDef := by
  rw [riccatiMatrix_example, neg_neg, ← one_add_one_eq_two]
  exact PosDef.one.add PosDef.one

/-- `x(t) = e^{-t}` solves `ẋ = -x`. -/
theorem isIntegralCurveOn_example_state :
    IsIntegralCurveOn (fun t (_ : Fin 1) => Real.exp (-t))
      (fun _ ξ => (-1 : M1) *ᵥ ξ + (1 : M1) *ᵥ (fun _ : V1 => (0 : V1)) ((1 : M1) *ᵥ ξ))
      (Ici 0) := by
  intro t _
  refine hasDerivWithinAt_pi.2 fun i => ?_
  have h := (hasDerivAt_neg' t).exp.hasDerivWithinAt (s := Ici 0)
  simpa [neg_mulVec] using h

/-- `z(t) = e^{-t} - e^{-2t}` solves the observer equation `ż = -2 z + y` with `y = x`. -/
theorem isIntegralCurveOn_example_observer :
    IsIntegralCurveOn (fun t (_ : Fin 1) => Real.exp (-t) - Real.exp (-2 * t))
      (fun t => field (-1 : M1) (1 : M1) (1 : M1) (1 : M1) (1 : M1) (0 : M1) (0 : M1)
        (fun _ : V1 => (0 : V1)) ((1 : M1) *ᵥ fun _ => Real.exp (-t)))
      (Ici 0) := by
  intro t _
  refine hasDerivWithinAt_pi.2 fun i => ?_
  have h₁ := (hasDerivAt_neg' t).exp
  have h₂ := ((hasDerivAt_id' t).const_mul (-2)).exp
  have h := (h₁.sub h₂).hasDerivWithinAt (s := Ici 0)
  convert h using 1
  simp [field, sub_mulVec, neg_mulVec]
  ring

/-- Theorem 1 applies to the example: the error `e(t) = x(t) - x̂(t)` tends to `0`. -/
example : Tendsto (fun t => (fun (_ : Fin 1) => Real.exp (-t)) -
      estimate (0 : M1) (fun _ => Real.exp (-t) - Real.exp (-2 * t))
        ((1 : M1) *ᵥ fun _ => Real.exp (-t))) atTop (𝓝 0) :=
  (riccati_inequality_observer (-1 : M1) (1 : M1) (1 : M1) (1 : M1)
    (fun _ : V1 => (0 : V1))).2.2.2.2.1 1 0 0 1 1 _ _ PosSemidef.one
    neg_riccatiMatrix_example_posDef
    isIntegralCurveOn_example_state isIntegralCurveOn_example_observer
    (fun t _ => by simpa [dotProduct] using mul_self_nonneg _)

/-! ### Corollary 1.1 on the example -/

/-- From the Riccati inequality of the example, Corollary 1.1 gives a solution of the two linear
matrix inequalities. -/
example : ∃ (P Q : M1) (K : M1) (R S : M1), P.PosDef ∧ Q.PosDef ∧
    (-fromBlocks (P * (-1) - R * 1 * (-1) - S * 1 + (P * (-1) - R * 1 * (-1) - S * 1)ᵀ + Q)
      ((P - R * 1) * (1 : M1)) ((1 : M1)ᵀ * (P - R * 1)ᵀ) (-1 : M1)).PosDef ∧
    (-fromBlocks (-Q) ((1 : M1) - K * 1)ᵀ ((1 : M1) - K * 1)
      (-(((1 : ℝ) ^ 2)⁻¹ • (1 : M1)))).PosSemidef :=
  (exists_neg_riccatiMatrix_one_smul_one_posDef_iff (-1 : M1) (1 : M1) (1 : M1) (1 : M1)
    one_ne_zero).1 ⟨1, 1, 0, 0, PosDef.one, neg_riccatiMatrix_example_posDef⟩

/-! ### The bound (13) from Lipschitz continuity, and its limits -/

/-- A nonlinear instance of the hypothesis of `lipschitz_bound_of_mem`: the sine is `1`-Lipschitz,
so with `H = 1` the squared Lipschitz bound holds on all of `ℝ`. -/
example : ∀ a ∈ (univ : Set V1), ∀ b ∈ (univ : Set V1),
    ((fun w : V1 => fun i => Real.sin (w i)) ((1 : M1) *ᵥ a) -
        (fun w : V1 => fun i => Real.sin (w i)) ((1 : M1) *ᵥ b)) ⬝ᵥ
      ((fun w : V1 => fun i => Real.sin (w i)) ((1 : M1) *ᵥ a) -
        (fun w : V1 => fun i => Real.sin (w i)) ((1 : M1) *ᵥ b)) ≤
    (1 : ℝ) ^ 2 * (((1 : M1) *ᵥ (a - b)) ⬝ᵥ ((1 : M1) *ᵥ (a - b))) := by
  intro a _ b _
  simp only [one_mulVec, one_pow, one_mul, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Pi.sub_apply]
  have h := Real.abs_sin_sub_sin_le (a 0) (b 0)
  have h' := mul_self_le_mul_self (abs_nonneg _) h
  rwa [abs_mul_abs_self, abs_mul_abs_self] at h'

/-- The nonlinearity `f(w) = w²` of the next example. -/
def square (w : V1) : V1 := fun i => w i ^ 2

/-- The observer's argument `v` in the next example. -/
def vEx : V1 := observerArgument (1 : M1) (1 : M1) (3 : M1) (0 : M1) 0 ((1 : M1) *ᵥ fun _ => 1)

/-- Lipschitz continuity on `X` alone does not give (13) once `v` leaves `H(X)`: `f(w) = w²` is
`2`-Lipschitz on `X = [0, 1]` (with `H = 1`), but for `x = 1 ∈ X`, `z = 0`, `L = 0`, `C = 1`
and `K = 3` the observer's argument is `v = 3 ∉ X`, and
`‖f(x) - f(v)‖² = 64 > 16 = 2² ‖(H - K C) e‖²`. -/
example :
    (∀ a ∈ {w : V1 | 0 ≤ w 0 ∧ w 0 ≤ 1}, ∀ b ∈ {w : V1 | 0 ≤ w 0 ∧ w 0 ≤ 1},
      (square ((1 : M1) *ᵥ a) - square ((1 : M1) *ᵥ b)) ⬝ᵥ
          (square ((1 : M1) *ᵥ a) - square ((1 : M1) *ᵥ b)) ≤
        (2 : ℝ) ^ 2 * (((1 : M1) *ᵥ (a - b)) ⬝ᵥ ((1 : M1) *ᵥ (a - b)))) ∧
    vEx = (fun _ => 3) ∧
    ¬ (square ((1 : M1) *ᵥ fun _ => 1) - square vEx) ⬝ᵥ
        (square ((1 : M1) *ᵥ fun _ => 1) - square vEx) ≤
      (2 : ℝ) ^ 2 *
        ((((1 : M1) - (3 : M1) * (1 : M1)) *ᵥ
            ((fun _ => 1) - estimate (0 : M1) 0 ((1 : M1) *ᵥ fun _ => 1))) ⬝ᵥ
          (((1 : M1) - (3 : M1) * (1 : M1)) *ᵥ
            ((fun _ => 1) - estimate (0 : M1) 0 ((1 : M1) *ᵥ fun _ => 1)))) := by
  have hv : vEx = fun _ => 3 := by
    ext i
    simp [vEx, observerArgument, estimate, ofNat_mulVec]
  refine ⟨fun a ha b hb => ?_, hv, ?_⟩
  · simp only [mem_ofPred_eq] at ha hb
    simp only [square, one_mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.sub_apply]
    have hs : (a 0 + b 0) ^ 2 ≤ 4 := by nlinarith
    have hfac : (a 0 ^ 2 - b 0 ^ 2) * (a 0 ^ 2 - b 0 ^ 2) =
        (a 0 + b 0) ^ 2 * ((a 0 - b 0) * (a 0 - b 0)) := by ring
    rw [hfac]
    nlinarith [mul_self_nonneg (a 0 - b 0)]
  · rw [hv]
    simp [square, estimate, dotProduct, sub_mulVec, ofNat_mulVec]
    norm_num

end MathlibExtTest.Analysis.Control.RiccatiObserver
