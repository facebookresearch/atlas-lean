/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PowerSeries.KaluzaCoefficientBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closure properties of positive log-convex sequences

Encode a sequence as the coefficients of a formal power series. All operations below act on
coefficients, so the product is pointwise and does not involve convolution.
-/

open MathlibExt.Algebra.PowerSeries.KaluzaCoefficientBoundsWanted (HasPositiveLogConvexCoefficients)

namespace PowerSeries

private theorem logConvex_mk_iff (a : ℕ → ℝ) :
    HasPositiveLogConvexCoefficients (mk a) ↔
      (∀ n, 0 < a n) ∧ ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2) := by
  constructor
  · intro h
    exact ⟨fun n => by simpa using h.coeff_pos n, fun n => by simpa using h.sq_coeff_succ_le n⟩
  · rintro ⟨hp, hl⟩
    simp only [HasPositiveLogConvexCoefficients, coeff_mk]
    exact ⟨hp 0, fun n => ⟨hp _, hl n⟩⟩

variable {a b : ℕ → ℝ}

/-- **Pointwise products of positive log-convex sequences.**
If $a,b$ are strictly positive log-convex real sequences indexed from zero, then the sequence
$p_n=a_nb_n$ is strictly positive and satisfies $p_n^2\le p_{n-1}p_{n+1}$ for all $n\ge 1$.

See also Á. Baricz, J. Vesti and M. Vuorinen, On Kaluza’s sign criterion for reciprocal power
series, Annales UMCS, Sectio A (Mathematica) 65 (2011), no. 2 (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem hasPositiveLogConvexCoefficients_mk_mul
    (ha : HasPositiveLogConvexCoefficients (mk a)) (hb : HasPositiveLogConvexCoefficients (mk b)) :
    HasPositiveLogConvexCoefficients (mk fun n => a n * b n) := by
  obtain ⟨pa, la⟩ := (logConvex_mk_iff a).mp ha
  obtain ⟨pb, lb⟩ := (logConvex_mk_iff b).mp hb
  refine (logConvex_mk_iff _).mpr ⟨fun n => mul_pos (pa n) (pb n), fun n => ?_⟩
  rw [mul_pow, mul_mul_mul_comm (a n)]
  exact mul_le_mul (la n) (lb n) (sq_nonneg _) (mul_pos (pa _) (pa _)).le

/-- **Positive scaling of a log-convex sequence.**
For a strictly positive log-convex real sequence $a$ indexed from zero and a real $c>0$, the
sequence $u_n=ca_n$ is strictly positive and satisfies $u_n^2\le u_{n-1}u_{n+1}$ for $n\ge 1$.

See also Á. Baricz, J. Vesti and M. Vuorinen, On Kaluza’s sign criterion for reciprocal power
series, Annales UMCS, Sectio A (Mathematica) 65 (2011), no. 2 (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem hasPositiveLogConvexCoefficients_mk_smul
    (ha : HasPositiveLogConvexCoefficients (mk a)) {c : ℝ} (hc : 0 < c) :
    HasPositiveLogConvexCoefficients (mk fun n => c * a n) :=
  hasPositiveLogConvexCoefficients_mk_mul (a := fun _ => c)
    ((logConvex_mk_iff _).mpr ⟨fun _ => hc, fun _ => (sq c).le⟩) ha

/-- **Sums of positive log-convex sequences.**
If $a,b$ are strictly positive log-convex real sequences indexed from zero, then the sequence
$s_n=a_n+b_n$ is strictly positive and satisfies $s_n^2\le s_{n-1}s_{n+1}$ for all $n\ge 1$.

See also Á. Baricz, J. Vesti and M. Vuorinen, On Kaluza’s sign criterion for reciprocal power
series, Annales UMCS, Sectio A (Mathematica) 65 (2011), no. 2 (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem hasPositiveLogConvexCoefficients_mk_add
    (ha : HasPositiveLogConvexCoefficients (mk a)) (hb : HasPositiveLogConvexCoefficients (mk b)) :
    HasPositiveLogConvexCoefficients (mk fun n => a n + b n) := by
  obtain ⟨pa, la⟩ := (logConvex_mk_iff a).mp ha
  obtain ⟨pb, lb⟩ := (logConvex_mk_iff b).mp hb
  refine (logConvex_mk_iff _).mpr ⟨fun n => add_pos (pa n) (pb n), fun n => ?_⟩
  -- Bound the mixed term by the two cross products using the square of their difference.
  have cross : 2 * a (n + 1) * b (n + 1) ≤ a n * b (n + 2) + b n * a (n + 2) := by
    apply le_of_sq_le_sq _ (add_pos (mul_pos (pa _) (pb _)) (mul_pos (pb _) (pa _))).le
    have h := mul_le_mul (la n) (lb n) (sq_nonneg _) (mul_pos (pa _) (pa _)).le
    nlinarith only [h, sq_nonneg (a n * b (n + 2) - b n * a (n + 2))]
  nlinarith only [la n, lb n, cross]

end PowerSeries
