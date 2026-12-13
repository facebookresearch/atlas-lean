/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Two certified period intervals for the first curve of conductor twenty-four -/

namespace MetaMathlibExt
open Finset

private noncomputable def pair (a b : ℝ) (n : ℕ) : ℝ × ℝ :=
  Nat.rec (a, b) (fun _ z ↦ ((z.1 + z.2) / 2, Real.sqrt (z.1 * z.2))) n

private noncomputable def agm (a b : ℝ) : ℝ :=
  sInf (Set.range (fun n : ℕ ↦ (pair a b n).1))

private theorem chain {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) (n : ℕ) :
    0 ≤ (pair a b n).2 ∧ (pair a b n).2 ≤ (pair a b n).1 := by
  induction n with
  | zero => exact ⟨hb, h⟩
  | succ n ih =>
    change
      0 ≤ Real.sqrt ((pair a b n).1 * (pair a b n).2) ∧
        Real.sqrt ((pair a b n).1 * (pair a b n).2) ≤ ((pair a b n).1 + (pair a b n).2) / 2;
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by linarith [ih.1, ih.2], ?_⟩⟩;
    nlinarith [sq_nonneg ((pair a b n).1 - (pair a b n).2)]

private theorem lower {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) :
    Monotone (fun n ↦ (pair a b n).2) := by
  apply monotone_nat_of_le_succ; intro n
  change (pair a b n).2 ≤ Real.sqrt ((pair a b n).1 * (pair a b n).2);
  apply Real.le_sqrt_of_sq_le; have t := chain hb h n;
  nlinarith [mul_nonneg t.1 (sub_nonneg.mpr t.2)]

private theorem upper {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) :
    Antitone (fun n ↦ (pair a b n).1) := by
  apply antitone_nat_of_succ_le; intro n
  change ((pair a b n).1 + (pair a b n).2) / 2 ≤ (pair a b n).1; linarith [(chain hb h n).2]

private theorem bracket {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) (n : ℕ) :
    (pair a b n).2 ≤ agm a b ∧ agm a b ≤ (pair a b n).1 := by
  have lo (i j : ℕ) : (pair a b i).2 ≤ (pair a b j).1 :=
    (lower hb h (le_max_left i j)).trans
      (((chain hb h (max i j)).2).trans (upper hb h (le_max_right i j)))
  exact
    ⟨le_csInf (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact lo n k),
      csInf_le ⟨(pair a b 0).2, by rintro _ ⟨k, rfl⟩; exact lo 0 k⟩ ⟨n, rfl⟩⟩

private theorem boxStep {a b al ah bl bh A B C D : ℝ} (s : al ≤ a ∧ a ≤ ah ∧ bl ≤ b ∧ b ≤ bh)
    (hp : 0 ≤ al ∧ 0 ≤ bl) (arith : A ≤ (al + bl) / 2 ∧ (ah + bh) / 2 ≤ B)
    (geom : C ^ 2 ≤ al * bl ∧ ah * bh ≤ D ^ 2 ∧ 0 ≤ D) :
    A ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ B ∧ C ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ D := by
  obtain ⟨l, u, l', u'⟩ := s;
  refine
    ⟨by linarith [arith.1], by linarith [arith.2], Real.le_sqrt_of_sq_le (geom.1.trans ?_),
      Real.sqrt_le_iff.mpr ⟨geom.2.2, le_trans ?_ geom.2.1⟩⟩
  · exact mul_le_mul l l' hp.2 (hp.1.trans l)
  · exact mul_le_mul u u' (hp.2.trans l') (hp.1.trans (l.trans u))

private theorem bound0 :
    2156515647499 / 10 ^ 12 < Real.pi / agm 2 1 ∧
      Real.pi / agm 2 1 < 2156515647500 / 10 ^ 12 := by
  have z0 :
    2000000000000000000 / 1000000000000000000 ≤ (pair 2 1 0).1 ∧
      (pair 2 1 0).1 ≤ 2000000000000000000 / 1000000000000000000 ∧
        1000000000000000000 / 1000000000000000000 ≤ (pair 2 1 0).2 ∧
          (pair 2 1 0).2 ≤ 1000000000000000000 / 1000000000000000000 := by
    change _ ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ _ ∧ _ ≤ 1 ∧ 1 ≤ _
    norm_num
  have z1 :
    1500000000000000000 / 1000000000000000000 ≤ (pair 2 1 1).1 ∧
      (pair 2 1 1).1 ≤ 1500000000000000000 / 1000000000000000000 ∧
        1414213562373095048 / 1000000000000000000 ≤ (pair 2 1 1).2 ∧
          (pair 2 1 1).2 ≤ 1414213562373095049 / 1000000000000000000 :=
    boxStep z0 (by norm_num) (by norm_num) (by norm_num)
  have z2 :
    1457106781186547524 / 1000000000000000000 ≤ (pair 2 1 2).1 ∧
      (pair 2 1 2).1 ≤ 1457106781186547525 / 1000000000000000000 ∧
        1456475315121970260 / 1000000000000000000 ≤ (pair 2 1 2).2 ∧
          (pair 2 1 2).2 ≤ 1456475315121970261 / 1000000000000000000 :=
    boxStep z1 (by norm_num) (by norm_num) (by norm_num)
  have z3 :
    1456791048154258892 / 1000000000000000000 ≤ (pair 2 1 3).1 ∧
      (pair 2 1 3).1 ≤ 1456791048154258893 / 1000000000000000000 ∧
        1456791013939554945 / 1000000000000000000 ≤ (pair 2 1 3).2 ∧
          (pair 2 1 3).2 ≤ 1456791013939554947 / 1000000000000000000 :=
    boxStep z2 (by norm_num) (by norm_num) (by norm_num)
  have z4 :
    1456791031046906918 / 1000000000000000000 ≤ (pair 2 1 4).1 ∧
      (pair 2 1 4).1 ≤ 1456791031046906920 / 1000000000000000000 ∧
        1456791031046906818 / 1000000000000000000 ≤ (pair 2 1 4).2 ∧
          (pair 2 1 4).2 ≤ 1456791031046906820 / 1000000000000000000 :=
    boxStep z3 (by norm_num) (by norm_num) (by norm_num)
  have z5 :
    1456791031046906868 / 1000000000000000000 ≤ (pair 2 1 5).1 ∧
      (pair 2 1 5).1 ≤ 1456791031046906870 / 1000000000000000000 ∧
        1456791031046906867 / 1000000000000000000 ≤ (pair 2 1 5).2 ∧
          (pair 2 1 5).2 ≤ 1456791031046906870 / 1000000000000000000 :=
    boxStep z4 (by norm_num) (by norm_num) (by norm_num)
  have z := bracket (a := 2) (b := 1) (by positivity) (by norm_num) 5
  have l := z5.2.2.1.trans z.1; have u := z.2.trans z5.2.1;
  have h : 0 < agm 2 1 := lt_of_lt_of_le (by norm_num) l
  constructor
  · apply (lt_div_iff₀ h).mpr; linarith [Real.pi_gt_d20]
  · apply (div_lt_iff₀ h).mpr; linarith [Real.pi_lt_d20]

private theorem bound1 :
    1685750354812 / 10 ^ 12 < Real.pi / agm 2 (Real.sqrt 3) ∧
      Real.pi / agm 2 (Real.sqrt 3) < 1685750354813 / 10 ^ 12 := by
  have z0 :
    2000000000000000000 / 1000000000000000000 ≤ (pair 2 (Real.sqrt 3) 0).1 ∧
      (pair 2 (Real.sqrt 3) 0).1 ≤ 2000000000000000000 / 1000000000000000000 ∧
        1732050807568877293 / 1000000000000000000 ≤ (pair 2 (Real.sqrt 3) 0).2 ∧
          (pair 2 (Real.sqrt 3) 0).2 ≤ 1732050807568877294 / 1000000000000000000 := by
    change _ ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ _ ∧ _ ≤ (Real.sqrt 3) ∧ (Real.sqrt 3) ≤ _
    refine
      ⟨by norm_num, by norm_num, Real.le_sqrt_of_sq_le (by norm_num),
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  have z1 :
    1866025403784438646 / 1000000000000000000 ≤ (pair 2 (Real.sqrt 3) 1).1 ∧
      (pair 2 (Real.sqrt 3) 1).1 ≤ 1866025403784438647 / 1000000000000000000 ∧
        1861209718204199197 / 1000000000000000000 ≤ (pair 2 (Real.sqrt 3) 1).2 ∧
          (pair 2 (Real.sqrt 3) 1).2 ≤ 1861209718204199199 / 1000000000000000000 :=
    boxStep z0 (by norm_num) (by norm_num) (by norm_num)
  have z2 :
    1863617560994318921 / 1000000000000000000 ≤ (pair 2 (Real.sqrt 3) 2).1 ∧
      (pair 2 (Real.sqrt 3) 2).1 ≤ 1863617560994318923 / 1000000000000000000 ∧
        1863616005495636451 / 1000000000000000000 ≤ (pair 2 (Real.sqrt 3) 2).2 ∧
          (pair 2 (Real.sqrt 3) 2).2 ≤ 1863616005495636454 / 1000000000000000000 :=
    boxStep z1 (by norm_num) (by norm_num) (by norm_num)
  have z3 :
    1863616783244977686 / 1000000000000000000 ≤ (pair 2 (Real.sqrt 3) 3).1 ∧
      (pair 2 (Real.sqrt 3) 3).1 ≤ 1863616783244977689 / 1000000000000000000 ∧
        1863616783244815395 / 1000000000000000000 ≤ (pair 2 (Real.sqrt 3) 3).2 ∧
          (pair 2 (Real.sqrt 3) 3).2 ≤ 1863616783244815399 / 1000000000000000000 :=
    boxStep z2 (by norm_num) (by norm_num) (by norm_num)
  have z4 :
    1863616783244896540 / 1000000000000000000 ≤ (pair 2 (Real.sqrt 3) 4).1 ∧
      (pair 2 (Real.sqrt 3) 4).1 ≤ 1863616783244896544 / 1000000000000000000 ∧
        1863616783244896540 / 1000000000000000000 ≤ (pair 2 (Real.sqrt 3) 4).2 ∧
          (pair 2 (Real.sqrt 3) 4).2 ≤ 1863616783244896544 / 1000000000000000000 :=
    boxStep z3 (by norm_num) (by norm_num) (by norm_num)
  have z5 :
    1863616783244896540 / 1000000000000000000 ≤ (pair 2 (Real.sqrt 3) 5).1 ∧
      (pair 2 (Real.sqrt 3) 5).1 ≤ 1863616783244896544 / 1000000000000000000 ∧
        1863616783244896540 / 1000000000000000000 ≤ (pair 2 (Real.sqrt 3) 5).2 ∧
          (pair 2 (Real.sqrt 3) 5).2 ≤ 1863616783244896544 / 1000000000000000000 :=
    boxStep z4 (by norm_num) (by norm_num) (by norm_num)
  have z :=
    bracket (a := 2) (b := (Real.sqrt 3)) (by positivity)
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) 5
  have l := z5.2.2.1.trans z.1; have u := z.2.trans z5.2.1;
  have h : 0 < agm 2 (Real.sqrt 3) := lt_of_lt_of_le (by norm_num) l
  constructor
  · apply (lt_div_iff₀ h).mpr; linarith [Real.pi_gt_d20]
  · apply (div_lt_iff₀ h).mpr; linarith [Real.pi_lt_d20]

/-- **Two certified period intervals for the first curve of conductor twenty-four**

The curve $y^2=x^3-x^2-4x+4$ has roots $-2,1,2$ on the real axis at $y=0$.
Assume the AGM identification of its periods: the positive real period is
$L=\pi/\operatorname{AGM}(2,1)$ and the positive imaginary period is
$iM=i\pi/\operatorname{AGM}(2,\sqrt3)$. Then
$2156515647499<10^{12}L<2156515647500$ and $1685750354812<10^{12}M<1685750354813$.
Here the AGM is the infimum of the arithmetic coordinates from repeated arithmetic
and geometric averaging. Five steps, with outward rational bounds at each square root,
confine each period length to an interval of width $10^{-12}$.

Source: J. E. Cremona, [Algorithms for Modular Elliptic Curves](https://johncremona.github.io/book/fulltext/chapter3.pdf#page=36),
second edition, §3.7, (3.7.1), pp. 97–98, and Table 1, 24A1, p. 111.
The rational enclosures are derived here. -/
public theorem two_certified_period_intervals_for_the_first_curve_of_conductor_twenty_four :
    let pair (a b : ℝ) (n : ℕ) : ℝ × ℝ :=
      Nat.rec (a, b) (fun _ z ↦ ((z.1 + z.2) / 2, Real.sqrt (z.1 * z.2))) n
    let agm (a b : ℝ) : ℝ := sInf (Set.range (fun n : ℕ ↦ (pair a b n).1))
    (∀ x : ℝ, x ^ 3 - x ^ 2 - 4 * x + 4 = (x + 2) * (x - 1) * (x - 2)) ∧
      ∀ L M : ℝ,
        L = Real.pi / agm 2 1 →
          M = Real.pi / agm 2 (Real.sqrt 3) →
            2156515647499 / 10 ^ 12 < L ∧
              L < 2156515647500 / 10 ^ 12 ∧
                1685750354812 / 10 ^ 12 < M ∧ M < 1685750354813 / 10 ^ 12 := by
  intro pair agm
  refine ⟨fun x ↦ by ring, ?_⟩
  rintro L M rfl rfl; exact ⟨bound0.1, bound0.2, bound1.1, bound1.2⟩

end MetaMathlibExt
