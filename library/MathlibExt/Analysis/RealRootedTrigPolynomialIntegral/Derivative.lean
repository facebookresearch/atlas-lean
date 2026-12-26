/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The derivative bound for polynomials with zeros on the unit circle

Write `A = z P′` and `B = n P − A`. The real part of each summand of `A / P` is
less than one half when the root is farther from the origin than `z`. At equal
radii the real part is one half, provided `z` is not the root itself.

On the unit circle `A` and `B` have equal modulus when every root is on the circle.
If `‖B(z)‖ > n / 2`, subtract `2 B(z) / n` from the polynomial. By the maximum
modulus principle its new roots all lie outside the closed disk. The strict
inequality applied to the shifted polynomial gives `‖A(z)‖ < ‖−B(z)‖`, a contradiction.
This proves the case of the Lax inequality needed for the pointwise bound.

## References

[E. B. Saff and T. Sheil-Small, *Coefficient and integral mean estimates for
algebraic and trigonometric polynomials with restricted zeros*, J. London Math. Soc.
(2) 9 (1974), 16–22, (Theorem 1, proof of (7))][saffSheilSmall1974].
-/

public section

noncomputable section

open Polynomial Metric Set

namespace MathlibExt.Analysis.RealRootedTrigPolynomialIntegral

variable {P : ℂ[X]} {z a : ℂ}

private lemma norm_gap (x : ℂ) (r : ℝ) :
    ‖(r : ℂ) - x‖ ^ 2 - ‖x‖ ^ 2 = r * (r - 2 * x.re) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma closer (x : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖x‖ < ‖(r : ℂ) - x‖ ↔ 2 * x.re < r := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_pos, norm_gap,
    mul_pos_iff_of_pos_left hr, sub_pos]

private lemma equidistant (x : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖x‖ = ‖(r : ℂ) - x‖ ↔ 2 * x.re = r := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), eq_comm, ← sub_eq_zero,
    norm_gap, mul_eq_zero, or_iff_right hr.ne', sub_eq_zero, eq_comm]

private lemma root_fraction (hz : z ≠ a) :
    1 - z * (1 / (z - a)) = -a / (z - a) := by
  have hn := sub_ne_zero.mpr hz
  field_simp
  ring

private lemma root_lt (hz : ‖z‖ < ‖a‖) : 2 * (z * (1 / (z - a))).re < 1 := by
  have hn : z ≠ a := fun h => hz.ne (congrArg norm h)
  rw [← closer _ zero_lt_one, Complex.ofReal_one, root_fraction hn, mul_one_div,
    norm_div, norm_div, norm_neg]
  exact div_lt_div_of_pos_right hz (norm_pos_iff.mpr (sub_ne_zero.mpr hn))

private lemma root_eq (hz : ‖z‖ = ‖a‖) (hn : z ≠ a) :
    2 * (z * (1 / (z - a))).re = 1 := by
  rw [← equidistant _ zero_lt_one, Complex.ofReal_one, root_fraction hn, mul_one_div,
    norm_div, norm_div, norm_neg, hz]

private lemma sum_lt (s : Multiset ℂ) (hs : ∀ a ∈ s, ‖z‖ < ‖a‖) :
    2 * (z * (s.map fun a => 1 / (z - a)).sum).re ≤ s.card ∧
    (0 < s.card → 2 * (z * (s.map fun a => 1 / (z - a)).sum).re < s.card) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha := root_lt (hs a (Multiset.mem_cons_self _ _))
    have hl := (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)).1
    rw [Multiset.map_cons, Multiset.sum_cons, mul_add, Complex.add_re, mul_add,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_comm (s.card : ℝ)]
    have h := add_lt_add_of_lt_of_le ha hl
    exact ⟨h.le, fun _ => h⟩

private lemma sum_eq (s : Multiset ℂ) (hs : ∀ a ∈ s, ‖z‖ = ‖a‖)
    (hn : ∀ a ∈ s, z ≠ a) :
    2 * (z * (s.map fun a => 1 / (z - a)).sum).re = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha := root_eq (hs a (Multiset.mem_cons_self _ _)) (hn a (Multiset.mem_cons_self _ _))
    have hl := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
      (fun b hb => hn b (Multiset.mem_cons_of_mem hb))
    rw [Multiset.map_cons, Multiset.sum_cons, mul_add, Complex.add_re, mul_add,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one, ha, hl, add_comm]

private lemma reflected_ratio (P : ℂ[X]) (z : ℂ) (h : P.eval z ≠ 0) :
    ((P.natDegree : ℝ) : ℂ) - z * P.derivative.eval z / P.eval z =
      (P.natDegree * P.eval z - z * P.derivative.eval z) / P.eval z := by
  rw [sub_div, mul_div_cancel_right₀ _ h]
  norm_cast

/-- If every root of a positive-degree polynomial lies strictly outside the
circle of radius `‖z‖`, the reflected derivative is strictly larger in modulus.
Derived here by summing the real parts of the logarithmic derivative terms. -/
theorem radial_lt (hn : 0 < P.natDegree)
    (hroots : ∀ a : ℂ, P.eval a = 0 → ‖z‖ < ‖a‖) :
    ‖z * P.derivative.eval z‖ < ‖P.natDegree * P.eval z - z * P.derivative.eval z‖ := by
  have hz : P.eval z ≠ 0 := fun h => (lt_irrefl _) (hroots z h)
  have hs := IsAlgClosed.splits P
  have hcard := hs.natDegree_eq_card_roots
  have h := (sum_lt P.roots (z := z)
    (fun a ha => hroots a (isRoot_of_mem_roots ha))).2 (hcard ▸ hn)
  rw [← hcard, ← hs.eval_derivative_div_eval_of_ne_zero hz, ← mul_div_assoc,
    ← closer _ (Nat.cast_pos.mpr hn), reflected_ratio P z hz, norm_div, norm_div,
    div_lt_div_iff_of_pos_right (norm_pos_iff.mpr hz)] at h
  exact h

/-- For a positive-degree polynomial whose roots all have unit modulus,
the two parts of the reflected derivative identity have equal norm on the
unit circle, including at multiple roots. Derived here by the logarithmic
derivative identity away from the roots and direct evaluation at the roots. -/
theorem radial_eq (hn : 0 < P.natDegree)
    (hroots : ∀ a : ℂ, P.eval a = 0 → ‖a‖ = 1) (hz : ‖z‖ = 1) :
    ‖z * P.derivative.eval z‖ = ‖P.natDegree * P.eval z - z * P.derivative.eval z‖ := by
  by_cases hp : P.eval z = 0
  · rw [hp, mul_zero, zero_sub, norm_neg]
  have hs := IsAlgClosed.splits P
  have h := sum_eq P.roots (z := z)
    (fun a ha => hz.trans (hroots a (isRoot_of_mem_roots ha)).symm)
    (fun a ha h => hp (h.symm ▸ (show P.eval a = 0 from isRoot_of_mem_roots ha)))
  rw [← hs.natDegree_eq_card_roots, ← hs.eval_derivative_div_eval_of_ne_zero hp,
    ← mul_div_assoc, ← equidistant _ (Nat.cast_pos.mpr hn), reflected_ratio P z hp,
    norm_div, norm_div] at h
  exact (div_left_inj₀ (norm_ne_zero_iff.mpr hp)).mp h

private lemma disk_max (P : ℂ[X]) (hmax : ∀ a : ℂ, ‖a‖ = 1 → ‖P.eval a‖ ≤ 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖P.eval z‖ ≤ 1 := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0 : ℂ)) (r := 1)) P.differentiable.diffContOnCl
  · rw [frontier_ball (0 : ℂ) one_ne_zero]
    intro a ha
    exact hmax a (by simpa [mem_sphere] using ha)
  · rw [closure_ball (0 : ℂ) one_ne_zero]
    simpa [mem_closedBall] using hz

/-- For a positive-degree polynomial bounded by one on the unit circle and
having all roots on that circle, the reflected derivative has norm at most
half the degree there. Derived here by shifting the constant coefficient.
This gives the derivative bound used in the pointwise comparison.

Source: [E. B. Saff and T. Sheil-Small, *Coefficient and integral mean estimates for
algebraic and trigonometric polynomials with restricted zeros*, J. London Math. Soc.
(2) 9 (1974), 16–22, (Theorem 1, proof of (7))][saffSheilSmall1974]. -/
theorem reflected_bound (hn : 0 < P.natDegree)
    (hroots : ∀ a : ℂ, P.eval a = 0 → ‖a‖ = 1)
    (hmax : ∀ a : ℂ, ‖a‖ = 1 → ‖P.eval a‖ ≤ 1) (hz : ‖z‖ = 1) :
    ‖P.natDegree * P.eval z - z * P.derivative.eval z‖ ≤ (P.natDegree : ℝ) / 2 := by
  by_contra! h
  let B := (P.natDegree : ℂ) * P.eval z - z * P.derivative.eval z
  let d := 2 * B / P.natDegree
  have hn' : 0 < (P.natDegree : ℝ) := Nat.cast_pos.mpr hn
  have hd : 1 < ‖d‖ := by
    unfold d B
    rw [norm_div, norm_mul, Complex.norm_natCast, lt_div_iff₀ hn']
    norm_num
    linarith only [h]
  have hout (a : ℂ) (ha : (P - C d).eval a = 0) : ‖z‖ < ‖a‖ := by
    rw [eval_sub, eval_C, sub_eq_zero] at ha
    rw [hz]
    exact lt_of_not_ge fun hle => hd.not_ge (ha ▸ disk_max P hmax a hle)
  have hlt := radial_lt (P := P - C d) (by rwa [natDegree_sub_C]) hout
  rw [natDegree_sub_C, derivative_sub, derivative_C, sub_zero, eval_sub, eval_C] at hlt
  have he : P.natDegree * (P.eval z - d) - z * P.derivative.eval z = -B := by
    have hn'' : (P.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    unfold d B
    field_simp
    ring
  rw [he, norm_neg, radial_eq hn hroots hz] at hlt
  exact (lt_irrefl ‖B‖) hlt

end MathlibExt.Analysis.RealRootedTrigPolynomialIntegral
