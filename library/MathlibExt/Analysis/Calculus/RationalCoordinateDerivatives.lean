/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Calculus.HigherPartials
public import MathlibExt.Analysis.Calculus.MvPolynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Coordinate derivatives of a rational function

Off the denominator's zero set, differentiating a quotient with denominator $q^m$ requires
only one more power of $q$. Iteration produces one polynomial numerator for each ordered list
of coordinate derivatives, valid at all points where the original quotient is defined.
-/

public section

open Set MvPolynomial MetaMathlibExt Filter
open scoped Topology

namespace RationalCoordinateDerivatives

variable {n : ℕ}
local notation "P" => MvPolynomial (Fin n) ℝ

private theorem axis (p : P) (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ => eval (x + t • Pi.single i (1 : ℝ)) p) (eval x (pderiv i p)) 0 := by
  have H := (hasFDerivAt_eval p x).hasLineDerivAt (Pi.single i (1 : ℝ))
  simpa [HasLineDerivAt, sum_apply, Pi.single_apply, apply_ite] using H

/-- **Coordinate quotient rule with one additional denominator factor.**
At any $x$ with $q(x)\ne0$, the $i$th coordinate derivative of $p/q^{m+1}$ has denominator
$q(x)^{m+2}$ and numerator given by evaluating $q\,\partial_i p-(m+1)p\,\partial_i q$ at $x$.
Here $p,q$ are real multivariate polynomials and $m$ is a natural number.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.4, Exercise
8.4.7, p. 50, asks for continuous differentiability. The polynomial numerator and the specified
denominator power are derived here. -/
theorem partialDeriv_div_pow (p q : P) (m : ℕ) (i : Fin n) {x : Fin n → ℝ} (hx : eval x q ≠ 0) :
    partialDeriv (fun y => eval y p / eval y q ^ (m + 1)) i x =
      eval x (q * pderiv i p - C (m + 1 : ℝ) * p * pderiv i q) / eval x q ^ (m + 2) := by
  have H := (axis p x i).fun_div ((axis q x i).fun_pow (m + 1)) (by simpa using hx)
  rw [partialDeriv_spec, H.deriv]
  simp only [zero_smul, add_zero, map_sub, map_mul, eval_C, Nat.add_one_sub_one, Nat.cast_add,
    Nat.cast_one, pow_succ]
  field_simp [hx, pow_ne_zero m hx]

private theorem partial_congr {F G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (i : Fin n)
    (he : (fun t : ℝ => F (x + t • Pi.single i (1 : ℝ))) =ᶠ[𝓝 0]
      fun t : ℝ => G (x + t • Pi.single i (1 : ℝ))) :
    partialDeriv F i x = partialDeriv G i x := by
  rw [partialDeriv_spec, partialDeriv_spec]
  exact he.deriv_eq

/-- **Polynomial numerator for every ordered coordinate derivative of a rational function.**
For each list of $k$ coordinate indices there is a polynomial $N$ such that, at every point with
$q(x)\ne0$, the corresponding iterated coordinate partial of $p/q$ equals $N(x)/q(x)^{k+1}$.
The leftmost index acts last. The list may be empty or contain repeated indices.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.4, Exercise
8.4.7, p. 50, poses the first-order regularity problem. The rational representation to all
orders with a uniform polynomial numerator and prescribed denominator power is derived here. -/
theorem exists_numerator (p q : P) (indices : List (Fin n)) :
    ∃ N : P, ∀ x : Fin n → ℝ, eval x q ≠ 0 →
      indices.foldr (fun i g => partialDeriv g i) (fun y => eval y p / eval y q) x =
        eval x N / eval x q ^ (indices.length + 1) := by
  induction indices with
  | nil => exact ⟨p, fun _ _ => by simp⟩
  | cons i l ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨q * pderiv i N - C (l.length + 1 : ℝ) * N * pderiv i q, fun x hx => ?_⟩
    have he : l.foldr (fun j g => partialDeriv g j) (fun y => eval y p / eval y q) =ᶠ[𝓝 x]
        (fun y => eval y N / eval y q ^ (l.length + 1)) := by
      filter_upwards [(hasFDerivAt_eval q x).continuousAt.eventually_ne hx] with y hy using hN y hy
    have hl : Tendsto (fun t : ℝ => x + t • Pi.single i (1 : ℝ)) (𝓝 0) (𝓝 x) := by
      have : Continuous (fun t : ℝ => x + t • Pi.single i (1 : ℝ)) := by fun_prop
      simpa using this.tendsto 0
    rw [List.foldr_cons,
      partial_congr (G := fun y => eval y N / eval y q ^ (l.length + 1)) i (he.comp_tendsto hl)]
    exact partialDeriv_div_pow N q l.length i hx

end RationalCoordinateDerivatives
