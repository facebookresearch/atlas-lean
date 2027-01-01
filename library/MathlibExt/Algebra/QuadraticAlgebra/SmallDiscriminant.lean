/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euclidean division in small imaginary quadratic orders

Round the imaginary coefficient of the quotient to the nearest integer, then round the
real coefficient after correcting for the cross term in the norm. The error has norm
at most `(4 + |D|) / 16` times the norm of the divisor, where `D = b² + 4a`.

## References

* F. Lemmermeyer, *The Euclidean Algorithm in Algebraic Number Fields*, updated survey,
  §3, Propositions 3.1–3.2, p. 7.
  <https://maths.dur.ac.uk/users/alexander.stasinski/Student%20projects/2024-2025/Lemmermeyer.pdf>
-/

namespace QuadraticAlgebra.SmallDiscriminant

variable {a b : ℤ}
local notation "Q" => QuadraticAlgebra ℤ a b

private lemma four_mul_norm (z : Q) : 4 * z.norm =
    (2 * z.re + b * z.im) ^ 2 + (-(b ^ 2 + 4 * a)) * z.im ^ 2 := by
  rw [norm_def]
  ring

private lemma norm_nonneg_of_neg_discr (h : 0 ≤ -(b ^ 2 + 4 * a)) (z : Q) : 0 ≤ z.norm := by
  nlinarith [four_mul_norm z, sq_nonneg (2 * z.re + b * z.im), mul_nonneg h (sq_nonneg z.im)]

private lemma norm_pos_of_neg_discr (h : 0 < -(b ^ 2 + 4 * a)) (z : Q) (hz : z ≠ 0) :
    0 < z.norm := by
  by_contra! hn
  have hn' := le_antisymm hn (norm_nonneg_of_neg_discr h.le z)
  have hi : z.im = 0 := by
    by_contra hzi
    nlinarith [four_mul_norm z, sq_nonneg (2 * z.re + b * z.im), mul_pos h (sq_pos_of_ne_zero hzi)]
  have hr := four_mul_norm z
  rw [hi, hn'] at hr
  apply hz
  ext
  · change z.re = 0
    nlinarith [sq_nonneg z.re]
  · exact hi

private lemma nearest (v d : ℤ)
    (hd : 0 < d) : ∃ q : ℤ, -d ≤ 2 * (v - d * q) ∧ 2 * (v - d * q) ≤ d := by
  let q := (2 * v + d) / (2 * d)
  have ha := Int.emod_add_mul_ediv (2 * v + d) (2 * d)
  have hm := Int.emod_nonneg (2 * v + d) (show 2 * d ≠ 0 by omega)
  have hl := Int.emod_lt_of_pos (2 * v + d) (show 0 < 2 * d by omega)
  use q; dsimp [q]; constructor <;> linarith

/-- **Norm-Euclidean division for small imaginary quadratic discriminants.** In the order
$\mathbb Z[t]/(t^2-bt-a)$, assume $-11\le b^2+4a<0$. For any elements $x$ and $y$ with $y\ne0$,
there is an element $q$ such that $N(x-yq)<N(y)$.

Source: F. Lemmermeyer, *The Euclidean Algorithm in Algebraic Number Fields*, updated survey,
§3, Proposition 3.1, p. 7,
<https://maths.dur.ac.uk/users/alexander.stasinski/Student%20projects/2024-2025/Lemmermeyer.pdf>.
The source gives the classification for rings of integers: the imaginary quadratic rings of
integers that are norm-Euclidean are those of field discriminant $-3$, $-4$, $-7$, $-8$ and $-11$.
All five cases are expressed here in the coordinates of any such quadratic presentation (the only
values of $b^2+4a$ in this range); the cases $-3$, $-4$ and $-7$ alone, that is
$-7\le b^2+4a<0$, are a special case. -/
public theorem exists_norm_sub_mul_lt (h : 0 < -(b ^ 2 + 4 * a))
    (h7 : -(b ^ 2 + 4 * a) ≤ 11) (x y : Q) (hy : y ≠ 0) :
    ∃ q : Q, (x - y * q).norm < y.norm := by
  let d := y.norm
  have hd : 0 < d := norm_pos_of_neg_discr h y hy
  let z := x * star y
  obtain ⟨s, hs1, hs2⟩ := nearest z.im d hd
  let v := z.im - d * s
  obtain ⟨r, hr1, hr2⟩ := nearest (2 * z.re + b * v) (2 * d) (by omega)
  let u := z.re - d * r
  let q : Q := ⟨r, s⟩
  let e : Q := z - (d : Q) * q
  have hre : e.re = u := by
    simp only [e, q, re_sub, re_mul, re_intCast, im_intCast, Int.cast_id]; ring
  have him : e.im = v := by
    simp only [e, q, im_sub, im_mul, re_intCast, im_intCast, Int.cast_id]; ring
  have heq : e = (x - y * q) * star y := by
    have hn : (d : Q) = y * star y := by exact algebraMap_norm_eq_mul_star y
    dsimp only [e, z]; rw [hn]; ring
  have hbound : -d ≤ 2 * u + b * v ∧ 2 * u + b * v ≤ d := by
    dsimp only [u]; constructor <;> linarith
  have hsq : (2 * u + b * v) ^ 2 ≤ d ^ 2 := by
    nlinarith [mul_nonneg (by linarith [hbound.1] :
        0 ≤ d + (2 * u + b * v)) (by linarith [hbound.2] : 0 ≤ d - (2 * u + b * v))]
  have hv : 4 * v ^ 2 ≤ d ^ 2 := by
    change -d ≤ 2 * v at hs1; change 2 * v ≤ d at hs2
    nlinarith [mul_nonneg (by linarith : 0 ≤ d + 2 * v) (by linarith : 0 ≤ d - 2 * v)]
  have he := four_mul_norm e
  rw [hre, him] at he
  have he' : e.norm < d ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h7 (sq_nonneg v), sq_pos_of_pos hd]
  rw [heq, map_mul, QuadraticAlgebra.norm_star] at he'
  refine ⟨q, ?_⟩; change (x - y * q).norm < d; change (x - y * q).norm * d < d ^ 2 at he'
  exact lt_of_mul_lt_mul_right (by simpa [pow_two] using he') hd.le

/-- **Norm-Euclidean structure for small imaginary quadratic discriminants.** If
$-11\le b^2+4a<0$, the norm gives $\mathbb Z[t]/(t^2-bt-a)$ a Euclidean domain structure.
This structure is not a global instance.

Source: F. Lemmermeyer, *The Euclidean Algorithm in Algebraic Number Fields*, updated survey,
§3, Proposition 3.1, p. 7,
<https://maths.dur.ac.uk/users/alexander.stasinski/Student%20projects/2024-2025/Lemmermeyer.pdf>.
The source gives the classification for rings of integers: the imaginary quadratic rings of
integers that are norm-Euclidean are those of field discriminant $-3$, $-4$, $-7$, $-8$ and $-11$.
All five cases are expressed here in the coordinates of any such quadratic presentation (the only
values of $b^2+4a$ in this range); the cases $-3$, $-4$ and $-7$ alone, that is
$-7\le b^2+4a<0$, are a special case. -/
@[expose, implicit_reducible] public noncomputable def euclideanDomain (h : 0 < -(b ^ 2 + 4 * a))
    (h7 : -(b ^ 2 + 4 * a) ≤ 11) : EuclideanDomain Q := by
  classical
  let div (x y : Q) := if hy : y = 0 then 0 else (exists_norm_sub_mul_lt h h7 x y hy).choose
  exact { (inferInstance : CommRing Q), (inferInstance : Nontrivial Q) with
    quotient := div
    remainder := fun x y => x - y * div x y
    quotient_zero := by simp [div]
    quotient_mul_add_remainder_eq := fun x y => by ring
    r := fun x y => x.norm.toNat < y.norm.toNat
    r_wellFounded := (measure (fun x : Q => x.norm.toNat)).wf
    remainder_lt := fun x {y} hy => by
      dsimp only [div]
      rw [dite_eq_right hy]
      exact (Int.toNat_lt_toNat (norm_pos_of_neg_discr h y hy)).2
        (exists_norm_sub_mul_lt h h7 x y hy).choose_spec
    mul_left_not_lt := fun x {y} hy => by
      simp only [map_mul, not_lt]; apply Int.toNat_le_toNat
      have hy₁ : 0 ≤ y.norm - 1 := by have := norm_pos_of_neg_discr h y hy; omega
      nlinarith [mul_nonneg (norm_nonneg_of_neg_discr h.le x) hy₁] }
end QuadraticAlgebra.SmallDiscriminant
