/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.ContDiffTaylorAlgebra

import Mathlib.Algebra.Algebra.Pi
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TaylorIntegral

/-!
# Smooth Taylor remainders and powers of the coordinate ideal

For a function on real Euclidean space, expand the integral Taylor remainder in the ordered
coordinate directions. The coefficient of each product of `k+1` coordinate increments is the
integral of the `(k+1)`st derivative on the corresponding coordinate vectors. Parametric
integration preserves the differentiability of these coefficients. In particular the remainder
of a smooth function lies in the `(k+1)`st power of the ideal of smooth coordinate increments.
-/

public section

open scoped ContDiff Interval
open MvPolynomial

noncomputable section

namespace ContDiffTaylor

variable {n k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

private def remainderIntegrand (f : E → ℝ) (x : E) (u : Fin (k + 1) → Fin n)
    (y : E) (t : ℝ) : ℝ :=
  (1 - t) ^ k * iteratedFDeriv ℝ (k + 1) f (x + t • (y - x))
    (fun j ↦ EuclideanSpace.single (u j) 1)

private theorem contDiff_remainderIntegrand {q : ℕ∞} {f : E → ℝ}
    (hf : ContDiff ℝ ((q : WithTop ℕ∞) + (↑(k + 1 : ℕ) : WithTop ℕ∞)) f)
    (x : E) (u : Fin (k + 1) → Fin n) :
    ContDiff ℝ q (fun p : E × ℝ ↦ remainderIntegrand f x u p.1 p.2) := by
  let ev := ContinuousMultilinearMap.apply (𝕜 := ℝ) (F := ℝ) (fun _ : Fin (k + 1) ↦ E)
    (fun j ↦ EuclideanSpace.single (u j) (1 : ℝ))
  have hd := hf.iteratedFDeriv_right' (m := (q : WithTop ℕ∞)) (i := k + 1)
  have hs : ContDiff ℝ q (fun p : E × ℝ ↦ x + p.2 • (p.1 - x)) := by fun_prop
  have hv := ev.contDiff.comp (hd.comp hs)
  exact (by fun_prop : ContDiff ℝ q (fun p : E × ℝ ↦ (1 - p.2) ^ k)).mul hv

/-- For an ordered word `u : Fin (k + 1) → Fin n`, `remainderCoeff k f x u y` is
$$
\frac{1}{k!}\int_0^1 (1-t)^k\,
  D^{k+1}f\bigl(x+t\cdot(y-x)\bigr)\bigl((e_{u(j)})_{j\in\mathrm{Fin}(k+1)}\bigr)\,dt.
$$
Here $D^{k+1}f$ denotes the `(k+1)`st iterated Fréchet derivative, and $e_i$ is the $i$th
unit coordinate vector. -/
def remainderCoeff (k : ℕ) (f : E → ℝ) (x : E) (u : Fin (k + 1) → Fin n)
    (y : E) : ℝ :=
  (k.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, remainderIntegrand f x u y t

/-- For `q` finite or `∞`, the integral coefficient of each ordered coordinate product in the
order-`k` Taylor remainder is `C^q` if the function is `C^(q+k+1)` on real Euclidean space. -/
theorem contDiff_remainderCoeff {q : ℕ∞} {f : E → ℝ}
    (hf : ContDiff ℝ ((q : WithTop ℕ∞) + (↑(k + 1 : ℕ) : WithTop ℕ∞)) f)
    (x : E) (u : Fin (k + 1) → Fin n) : ContDiff ℝ q (remainderCoeff k f x u) :=
  contDiff_const.mul (contDiff_remainderIntegrand hf x u).parametric_intervalIntegral

/-- For a `C^(k+1)` real function on Euclidean space, subtracting the Taylor polynomial evaluated
at `y-x` gives the sum of the products of `k+1` coordinate increments with the integral
remainder coefficients. The identity holds for all base points `x` and evaluation points `y`. -/
theorem sub_eval_polynomial_eq_sum {f : E → ℝ}
    (hf : ContDiff ℝ (↑(k + 1 : ℕ) : WithTop ℕ∞) f) (x y : E) :
    f y - eval (fun i ↦ (y - x) i) (polynomial k f x) =
      ∑ u : Fin (k + 1) → Fin n, remainderCoeff k f x u y * ∏ j, (y - x) (u j) := by
  have h := map_add_eq_sum_add_integral_iteratedFDeriv (x := x) (y := y - x) (n := k)
    (fun _ _ ↦ hf.contDiffAt)
  have hxy : x + (y - x) = y := by abel
  rw [hxy] at h
  rw [eval_polynomial]
  simp only [smul_eq_mul] at h
  rw [h, add_sub_cancel_left]
  have heq : (fun t : ℝ ↦ (1 - t) ^ k *
      iteratedFDeriv ℝ (k + 1) f (x + t • (y - x)) (fun _ ↦ y - x)) =
      fun t ↦ ∑ u : Fin (k + 1) → Fin n,
        remainderIntegrand f x u y t * ∏ j, (y - x) (u j) := by
    funext t
    rw [diagonal_eq_sum, Finset.mul_sum]
    simp only [remainderIntegrand, mul_assoc]
  rw [heq, intervalIntegral.integral_finsetSum]
  · simp only [Finset.mul_sum, intervalIntegral.integral_mul_const, remainderCoeff, mul_assoc]
  · intro u _
    have hf' : ContDiff ℝ ((↑(0 : ℕ∞) : WithTop ℕ∞) + (↑(k + 1 : ℕ) : WithTop ℕ∞)) f := by
      simpa using hf
    have hcont : Continuous (remainderIntegrand f x u y) :=
      (contDiff_remainderIntegrand hf' x u).continuous.comp
        (continuous_const.prodMk continuous_id)
    exact (hcont.mul continuous_const).intervalIntegrable _ _

/-- The real subalgebra of all globally `C^∞` scalar functions on a real normed space, with
pointwise operations. -/
@[expose] def smoothFunctions (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Subalgebra ℝ (V → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    change ContDiff ℝ ∞ (fun v ↦ f v + g v)
    exact hf.add hg
  mul_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    change ContDiff ℝ ∞ (fun v ↦ f v * g v)
    exact hf.mul hg
  algebraMap_mem' c := by
    change ContDiff ℝ ∞ (fun _ : V ↦ c)
    exact contDiff_const

/-- The smooth function given by subtracting the `i`th coordinate of `x` from the `i`th
coordinate of the input vector. -/
@[expose] def increment (x : E) (i : Fin n) : smoothFunctions E :=
  ⟨fun y ↦ (y - x) i, by
    change ContDiff ℝ ∞ (fun y : E ↦ (y - x) i)
    let p : E →L[ℝ] ℝ := EuclideanSpace.proj i
    exact p.contDiff.comp
      (contDiff_id.sub contDiff_const : ContDiff ℝ ∞ (fun y : E ↦ y - x))⟩

/-- The ideal in the real algebra of globally smooth functions generated by the coordinate
increments at `x`. -/
def coordinateIdeal (x : E) : Ideal (smoothFunctions E) :=
  Ideal.span (Set.range (increment x))

/-- In the real algebra of smooth functions on Euclidean space, the difference between `f`
and its order-`k` Taylor polynomial in the coordinate increments lies in the `(k+1)`st power
of the ideal generated by those increments. -/
theorem sub_aeval_polynomial_mem_pow (k : ℕ) (f : smoothFunctions E) (x : E) :
    f - aeval (increment x) (polynomial k f x) ∈ coordinateIdeal x ^ (k + 1) := by
  have hf : ContDiff ℝ ∞ (f : E → ℝ) := by
    have h := f.property
    change ContDiff ℝ ∞ (f : E → ℝ) at h
    exact h
  have hf' : ContDiff ℝ ((↑(⊤ : ℕ∞) : WithTop ℕ∞) + (↑(k + 1 : ℕ) : WithTop ℕ∞))
      (f : E → ℝ) := by
    simpa only [← WithTop.coe_natCast, ← WithTop.coe_add, top_add] using hf
  let g (u : Fin (k + 1) → Fin n) : smoothFunctions E :=
    ⟨remainderCoeff k f x u, contDiff_remainderCoeff hf' x u⟩
  have heq : f - aeval (increment x) (polynomial k f x) =
      ∑ u : Fin (k + 1) → Fin n, g u * ∏ j, increment x (u j) := by
    apply Subtype.ext
    funext y
    let ev := (Pi.evalAlgHom ℝ (fun _ : E ↦ ℝ) y).comp (smoothFunctions E).val
    change ev (f - aeval (increment x) (polynomial k f x)) =
      ev (∑ u : Fin (k + 1) → Fin n, g u * ∏ j, increment x (u j))
    simp only [map_sub, comp_aeval_apply, map_sum, map_mul, map_prod, aeval_eq_eval]
    change (f : E → ℝ) y - eval (fun i ↦ (y - x) i) (polynomial k f x) =
      ∑ u : Fin (k + 1) → Fin n, remainderCoeff k f x u y * ∏ j, (y - x) (u j)
    exact sub_eval_polynomial_eq_sum (k := k) (hf.of_le (by simp)) x y
  rw [heq]
  apply Ideal.sum_mem
  intro u _
  apply Ideal.mul_mem_left
  have hp := Ideal.prod_mem_prod (s := (Finset.univ : Finset (Fin (k + 1))))
    (I := fun _ ↦ coordinateIdeal x) (x := fun j ↦ increment x (u j))
    (by intro j _; exact Ideal.mem_span_range_self)
  simpa using hp

end ContDiffTaylor
