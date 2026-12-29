/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.List.Sublists
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrals of products of cosines with integer frequencies

For real numbers $x_1, \dots, x_n$, the product $\cos x_1 \cdots \cos x_n$ is the average, over
the $2^n$ sets $S \subseteq \{1, \dots, n\}$, of
$\cos(\sum_{j \in S} x_j - \sum_{j \notin S} x_j)$ (`prod_map_cos_eq_sum_sublists`), by induction
on $n$ from $2 \cos x \cos y = \cos(x - y) + \cos(x + y)$. Over a full period, $\cos(k\theta)$
integrates to $2\pi$ for the integer $k = 0$ and to $0$ for every other integer $k$. So for
integers $a_1, \dots, a_n$, the integral of
$\prod_j \cos(a_j\theta)$ over $[0, 2\pi]$ is $2\pi \cdot 2^{-n}$ times the number of sets $S$
with $\sum_{j \in S} a_j = \sum_{j \notin S} a_j$ (`integral_prod_map_cos_intCast_mul`), and it is
nonzero exactly when such a set exists (`integral_prod_map_cos_intCast_mul_ne_zero_iff`).

The numbers form a list, and the sets $S$ of positions are its sublists (`List.sublists` has one
sublist for each set of positions kept, so that equal entries at different positions are told
apart).
-/

public section

namespace MetaMathlibExt

open Real

-- The integral of `cos (k θ)` over a full period: `2π` for `k = 0` and `0` for every other
-- integer `k`. It is a case of `CableTimeDependent.integral_cosMode_mul_cosMode` in `Domains`,
-- which `MathlibExt` cannot import.
private theorem integral_cos_intCast_mul (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, cos ((k : ℝ) * θ) = if k = 0 then 2 * π else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hk', integral_cos, mul_zero,
      sin_zero, sub_zero]
    have h : sin (k * (2 * π)) = 0 := by
      rw [show (k : ℝ) * (2 * π) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring]
      exact sin_int_mul_pi _
    simp [h]

-- The product formula over `List.sublists'`, whose recursion splits off the first entry.
private theorem prod_map_cos_eq_sum_sublists' (l : List ℝ) :
    (l.map cos).prod = (l.sublists'.map fun s => cos (2 * s.sum - l.sum)).sum / 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hpair : (l.sublists'.map fun s => cos (2 * s.sum - (a + l.sum))).sum +
        (l.sublists'.map fun s => cos (2 * (a + s.sum) - (a + l.sum))).sum =
          2 * cos a * (l.sublists'.map fun s => cos (2 * s.sum - l.sum)).sum := by
      rw [← List.sum_map_add, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
      have h := two_mul_cos_mul_cos (2 * s.sum - l.sum) a
      rw [show 2 * s.sum - (a + l.sum) = 2 * s.sum - l.sum - a by ring,
        show 2 * (a + s.sum) - (a + l.sum) = 2 * s.sum - l.sum + a by ring]
      linarith
    rw [List.map_cons, List.prod_cons, ih, List.sublists'_cons, List.map_append, List.sum_append,
      List.map_map, List.sum_cons, List.length_cons]
    simp only [Function.comp_def, List.sum_cons]
    rw [hpair, pow_succ]
    field_simp

/-- **Product of cosines as an average over sets of positions.** For every list
$(x_1, \dots, x_n)$ of real numbers, $n \ge 0$,

$$\prod_{j=1}^n \cos x_j = \frac{1}{2^n} \sum_{S \subseteq \{1, \dots, n\}}
\cos\Bigl(\sum_{j \in S} x_j - \sum_{j \notin S} x_j\Bigr).$$

Source: derived here. -/
theorem prod_map_cos_eq_sum_sublists (l : List ℝ) :
    (l.map cos).prod = (l.sublists.map fun s => cos (2 * s.sum - l.sum)).sum / 2 ^ l.length := by
  rw [prod_map_cos_eq_sum_sublists', ((List.sublists_perm_sublists' l).map _).sum_eq]

-- Integrating a list of cosines with integer frequencies term by term.
private theorem integral_sum_map_cos_intCast_mul {α : Type*} (k : α → ℤ) (L : List α) :
    ∫ θ in (0 : ℝ)..2 * π, (L.map fun x => cos ((k x : ℝ) * θ)).sum =
      2 * π * L.countP fun x => k x = 0 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hc : Continuous fun θ : ℝ => cos ((k x : ℝ) * θ) := by fun_prop
    have hs : Continuous fun θ : ℝ => (L.map fun x => cos ((k x : ℝ) * θ)).sum :=
      continuous_list_sum L fun y _ => by fun_prop
    simp only [List.map_cons, List.sum_cons]
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _), ih,
      integral_cos_intCast_mul, List.countP_cons]
    by_cases h : k x = 0
    · simp only [h, ↓reduceIte, decide_true]
      push_cast
      ring
    · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true]
      push_cast
      ring

/-- **Integral over a full period of a product of cosines with integer frequencies.** For every
list $(a_1, \dots, a_n)$ of integers, $n \ge 0$,

$$\int_0^{2\pi} \prod_{j=1}^n \cos(a_j\theta)\,d\theta = \frac{2\pi N}{2^n},$$

where $N$ is the number of sets $S \subseteq \{1, \dots, n\}$ with
$\sum_{j \in S} a_j = \sum_{j \notin S} a_j$.

Source: derived here. -/
theorem integral_prod_map_cos_intCast_mul (l : List ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, (l.map fun a : ℤ => cos ((a : ℝ) * θ)).prod =
      2 * π * (l.sublists.countP fun s => 2 * s.sum = l.sum) / 2 ^ l.length := by
  have h (θ : ℝ) : (l.map fun a : ℤ => cos ((a : ℝ) * θ)).prod =
      (l.sublists.map fun s => cos (((2 * s.sum - l.sum : ℤ) : ℝ) * θ)).sum / 2 ^ l.length := by
    have hl := prod_map_cos_eq_sum_sublists (l.map fun a : ℤ => (a : ℝ) * θ)
    rw [List.map_map, List.sublists_map, List.map_map, List.length_map] at hl
    rw [show (fun a : ℤ => cos ((a : ℝ) * θ)) = cos ∘ fun a : ℤ => (a : ℝ) * θ from rfl, hl]
    congr 2
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply, List.sum_map_mul_right, ← Int.cast_list_sum]
    push_cast
    ring_nf
  simp_rw [h]
  rw [intervalIntegral.integral_div, integral_sum_map_cos_intCast_mul]
  congr 3
  exact List.countP_congr fun s _ => by simp [sub_eq_zero]

/-- **When a product of cosines with integer frequencies has nonzero integral.** For every list
$(a_1, \dots, a_n)$ of integers, $n \ge 0$,
$\int_0^{2\pi} \prod_{j=1}^n \cos(a_j\theta)\,d\theta \neq 0$ if and only if there is a set
$S \subseteq \{1, \dots, n\}$ with $\sum_{j \in S} a_j = \sum_{j \notin S} a_j$.

Source: derived here. -/
theorem integral_prod_map_cos_intCast_mul_ne_zero_iff (l : List ℤ) :
    (∫ θ in (0 : ℝ)..2 * π, (l.map fun a : ℤ => cos ((a : ℝ) * θ)).prod) ≠ 0 ↔
      ∃ s : List ℤ, s.Sublist l ∧ 2 * s.sum = l.sum := by
  rw [integral_prod_map_cos_intCast_mul]
  have hpi : (2 : ℝ) * π ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ l.length ≠ 0 := by positivity
  rw [ne_eq, div_eq_zero_iff, not_or, mul_eq_zero, not_or, Nat.cast_eq_zero, and_iff_right hpi,
    and_iff_left h2, ← ne_eq, ← Nat.pos_iff_ne_zero, List.countP_pos_iff]
  simp only [List.mem_sublists, decide_eq_true_eq]

end MetaMathlibExt
