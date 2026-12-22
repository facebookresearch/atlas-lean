/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.Degree

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Projective numerator degrees for Manin's proof

This file isolates the characteristic-free commutative algebra used to recover the numerator
degrees of two rational functions from primitive projective product and sum coordinates.
It also collects the bounds on the degrees `RatFunc.intDegree` of sums, products and powers
of rational functions that both proofs use.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.EllipticCurve.ManinProjectiveDegree

noncomputable section

open Polynomial

universe u

variable {K : Type u} [Field K]

private local instance : DecidableEq K := Classical.decEq K
private local instance : DecidableEq K[X] := Classical.decEq K[X]

/-- **Primitive triple of polynomials.** Let $K$ be a field. Polynomials $a, b, c \in K[X]$
form a primitive triple when they generate the unit ideal of $K[X]$, that is, when there are
$u, v, w \in K[X]$ with $ua + vb + wc = 1$. -/
def PrimitiveTriple (a b c : K[X]) : Prop :=
  ∃ u v w : K[X], u * a + v * b + w * c = 1

private lemma common_dvd_isUnit_of_isCoprime {p a b : K[X]}
    (hab : IsCoprime a b) (hpa : p ∣ a) (hpb : p ∣ b) : IsUnit p := by
  rcases hpa with ⟨a', ha⟩
  rcases hpb with ⟨b', hb⟩
  rcases hab with ⟨u, v, huv⟩
  refine isUnit_iff_exists_inv.mpr ⟨u * a' + v * b', ?_⟩
  calc
    p * (u * a' + v * b') = u * (p * a') + v * (p * b') := by ring
    _ = 1 := by rw [← ha, ← hb, huv]

private lemma gcd_three_isUnit_of_no_common_irreducible {a b c : K[X]}
    (hc : c ≠ 0)
    (h : ∀ p : K[X], Irreducible p → p ∣ a → p ∣ b → p ∣ c → False) :
    IsUnit (EuclideanDomain.gcd a (EuclideanDomain.gcd b c)) := by
  by_contra hunit
  have hg0 : EuclideanDomain.gcd a (EuclideanDomain.gcd b c) ≠ 0 := by
    simp only [ne_eq, EuclideanDomain.gcd_eq_zero_iff]
    tauto
  obtain ⟨p, hp, hpg⟩ := WfDvdMonoid.exists_irreducible_factor hunit hg0
  apply h p hp
  · exact hpg.trans (EuclideanDomain.gcd_dvd_left _ _)
  · exact hpg.trans ((EuclideanDomain.gcd_dvd_right _ _).trans
      (EuclideanDomain.gcd_dvd_left _ _))
  · exact hpg.trans ((EuclideanDomain.gcd_dvd_right _ _).trans
      (EuclideanDomain.gcd_dvd_right _ _))

/-- **Polynomials with no common irreducible factor form a primitive triple.** Let $K$ be a
field and let $a, b, c \in K[X]$ with $c \neq 0$. If no irreducible polynomial in $K[X]$
divides all of $a$, $b$ and $c$, then $a, b, c$ form a primitive triple: there are
$u, v, w \in K[X]$ with $ua + vb + wc = 1$. -/
theorem primitiveTriple_of_no_common_irreducible {a b c : K[X]}
    (hc : c ≠ 0)
    (h : ∀ p : K[X], Irreducible p → p ∣ a → p ∣ b → p ∣ c → False) :
    PrimitiveTriple a b c := by
  have hgcd := gcd_three_isUnit_of_no_common_irreducible hc h
  rcases isUnit_iff_exists_inv.mp hgcd with ⟨z, hz⟩
  refine ⟨EuclideanDomain.gcdA a (EuclideanDomain.gcd b c) * z,
    EuclideanDomain.gcdA b c *
      EuclideanDomain.gcdB a (EuclideanDomain.gcd b c) * z,
    EuclideanDomain.gcdB b c *
      EuclideanDomain.gcdB a (EuclideanDomain.gcd b c) * z, ?_⟩
  rw [← hz]
  rw [EuclideanDomain.gcd_eq_gcd_ab a (EuclideanDomain.gcd b c),
    EuclideanDomain.gcd_eq_gcd_ab b c]
  ring

private lemma primitiveTriple_linearCombination {a b c : K[X]}
    (h : PrimitiveTriple a b c) :
    ∃ u v w : K[X], u * a + v * b + w * c = 1 := by
  exact h

private lemma dvd_of_primitiveTriple {a b c p x : K[X]}
    (h : PrimitiveTriple a b c)
    (ha : p ∣ x * a) (hb : p ∣ x * b) (hc : p ∣ x * c) : p ∣ x := by
  obtain ⟨u, v, w, huv⟩ := primitiveTriple_linearCombination h
  have hdvd : p ∣ u * (x * a) + v * (x * b) + w * (x * c) :=
    ((ha.mul_left u).add (hb.mul_left v)).add (hc.mul_left w)
  have heq : u * (x * a) + v * (x * b) + w * (x * c) = x := by
    calc
      u * (x * a) + v * (x * b) + w * (x * c) =
          x * (u * a + v * b + w * c) := by ring
      _ = x := by rw [huv, mul_one]
  rwa [heq] at hdvd

private lemma primitive_numeratorTriple {a b c d : K[X]}
    (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (hb : b ≠ 0) (hd : d ≠ 0) :
    PrimitiveTriple (a * c) (a * d + b * c) (b * d) := by
  apply primitiveTriple_of_no_common_irreducible (mul_ne_zero hb hd)
  intro p hp hpac hpsum hpbd
  have hprime := hp.prime
  rcases hprime.dvd_mul.mp hpac with hpa | hpc
  · rcases hprime.dvd_mul.mp hpbd with hpb | hpd
    · exact hp.not_isUnit (common_dvd_isUnit_of_isCoprime hab hpa hpb)
    · have hpad : p ∣ a * d := hpa.mul_right d
      have hpbc : p ∣ b * c := by
        have hdvd := hpsum.sub hpad
        have heq : (a * d + b * c) - a * d = b * c := by ring
        rwa [heq] at hdvd
      rcases hprime.dvd_mul.mp hpbc with hpb | hpc
      · exact hp.not_isUnit (common_dvd_isUnit_of_isCoprime hab hpa hpb)
      · exact hp.not_isUnit (common_dvd_isUnit_of_isCoprime hcd hpc hpd)
  · rcases hprime.dvd_mul.mp hpbd with hpb | hpd
    · have hpbc : p ∣ b * c := hpb.mul_right c
      have hpad : p ∣ a * d := by
        have hdvd := hpsum.sub hpbc
        have heq : (a * d + b * c) - b * c = a * d := by ring
        rwa [heq] at hdvd
      rcases hprime.dvd_mul.mp hpad with hpa | hpd
      · exact hp.not_isUnit (common_dvd_isUnit_of_isCoprime hab hpa hpb)
      · exact hp.not_isUnit (common_dvd_isUnit_of_isCoprime hcd hpc hpd)
    · exact hp.not_isUnit (common_dvd_isUnit_of_isCoprime hcd hpc hpd)

private lemma ratFunc_num_denom_mul (x y : RatFunc K) :
    algebraMap K[X] (RatFunc K) (x.num * y.num) /
        algebraMap K[X] (RatFunc K) (x.denom * y.denom) = x * y := by
  rw [map_mul, map_mul, ← div_mul_div_comm]
  rw [RatFunc.num_div_denom, RatFunc.num_div_denom]

private lemma ratFunc_num_denom_add (x y : RatFunc K) :
    algebraMap K[X] (RatFunc K)
          (x.num * y.denom + x.denom * y.num) /
        algebraMap K[X] (RatFunc K) (x.denom * y.denom) = x + y := by
  rw [map_add, map_mul, map_mul, map_mul]
  calc
    _ = algebraMap K[X] (RatFunc K) x.num /
          algebraMap K[X] (RatFunc K) x.denom +
        algebraMap K[X] (RatFunc K) y.num /
          algebraMap K[X] (RatFunc K) y.denom := by
      field_simp [RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x),
        RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero y)]
    _ = x + y := by
      rw [RatFunc.num_div_denom, RatFunc.num_div_denom]

/-- **A cross-multiplied fraction denominator divides.** Let $K$ be a field, let
$u, v, h \in K[X]$ form a primitive triple and let $A, B, C \in K[X]$ satisfy $Ah = uC$ and
$Bh = vC$. Then $h \mid C$. -/
private lemma dvd_of_primitiveTriple_cross {u v h A B C : K[X]}
    (hp : PrimitiveTriple u v h) (h0 : A * h = u * C) (h1 : B * h = v * C) : h ∣ C := by
  apply dvd_of_primitiveTriple hp
  · exact ⟨A, by rw [mul_comm C u, ← h0, mul_comm A h]⟩
  · exact ⟨B, by rw [mul_comm C v, ← h1, mul_comm B h]⟩
  · exact ⟨C, mul_comm C h⟩

/-- **Numerator degrees from a primitive presentation of product and sum.** Let $K$ be a field,
let $u, v, h \in K[X]$ form a primitive triple with $h \neq 0$, and let $x, y \in K(X)$ be
nonzero rational functions with $u/h = xy$ and $v/h = x + y$ in $K(X)$. Then
$\deg u = \deg \operatorname{num}(x) + \deg \operatorname{num}(y)$, where $\operatorname{num}$
denotes the numerator of a rational function written in lowest terms. -/
theorem projective_first_natDegree {u v h : K[X]}
    (hprimitive : PrimitiveTriple u v h)
    (hh : h ≠ 0) {x y : RatFunc K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hprod : algebraMap K[X] (RatFunc K) u /
      algebraMap K[X] (RatFunc K) h = x * y)
    (hsum : algebraMap K[X] (RatFunc K) v /
      algebraMap K[X] (RatFunc K) h = x + y) :
    u.natDegree = x.num.natDegree + y.num.natDegree := by
  let a := x.num
  let b := x.denom
  let c := y.num
  let d := y.denom
  have ha : a ≠ 0 := RatFunc.num_ne_zero hx
  have hb : b ≠ 0 := RatFunc.denom_ne_zero x
  have hc : c ≠ 0 := RatFunc.num_ne_zero hy
  have hd : d ≠ 0 := RatFunc.denom_ne_zero y
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  have hcross0 : (a * c) * h = u * (b * d) :=
    (RatFunc.mk_eq_mk hbd hh).mp
      (by rw [RatFunc.mk_eq_div, RatFunc.mk_eq_div, ratFunc_num_denom_mul, hprod])
  have hcross1 : (a * d + b * c) * h = v * (b * d) :=
    (RatFunc.mk_eq_mk hbd hh).mp
      (by rw [RatFunc.mk_eq_div, RatFunc.mk_eq_div, ratFunc_num_denom_add, hsum])
  have hnumPrimitive :
      PrimitiveTriple (a * c) (a * d + b * c) (b * d) :=
    primitive_numeratorTriple (RatFunc.isCoprime_num_denom x)
      (RatFunc.isCoprime_num_denom y) hb hd
  have hh_dvd_bd : h ∣ b * d :=
    dvd_of_primitiveTriple_cross hprimitive hcross0 hcross1
  have hbd_dvd_h : b * d ∣ h :=
    dvd_of_primitiveTriple_cross hnumPrimitive hcross0.symm hcross1.symm
  have hdegreeH : h.natDegree = (b * d).natDegree := by
    have hdegree := Polynomial.degree_eq_degree_of_associated
      (associated_of_dvd_dvd hh_dvd_bd hbd_dvd_h)
    rw [degree_eq_natDegree hh, degree_eq_natDegree hbd] at hdegree
    exact WithBot.coe_eq_coe.mp hdegree
  have hu : u ≠ 0 := by
    intro hu
    rw [hu, zero_mul] at hcross0
    exact mul_ne_zero (mul_ne_zero ha hc) hh hcross0
  have hdegreeCross := congrArg Polynomial.natDegree hcross0
  rw [Polynomial.natDegree_mul (mul_ne_zero ha hc) hh,
    Polynomial.natDegree_mul hu hbd,
    Polynomial.natDegree_mul ha hc,
    Polynomial.natDegree_mul hb hd] at hdegreeCross
  rw [Polynomial.natDegree_mul hb hd] at hdegreeH
  dsimp only [a, b, c, d] at hdegreeCross hdegreeH ⊢
  omega

/-! ### Degrees of rational functions -/

/-- A rational function whose numerator has larger degree than its denominator is nonzero. -/
theorem ratFunc_ne_zero_of_num_degree_gt {r : RatFunc K}
    (hdegree : r.denom.natDegree < r.num.natDegree) : r ≠ 0 := by
  intro hzero
  rw [hzero] at hdegree
  simp at hdegree

/-- The degree of a power of a nonzero rational function: `(x ^ n).intDegree = n * x.intDegree`. -/
theorem intDegree_pow {x : RatFunc K} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n).intDegree = (n : ℤ) * x.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hx) hx, ih]
      push_cast
      ring

/-- The powers of a rational function of nonpositive degree have nonpositive degree. -/
theorem intDegree_pow_le_zero {x : RatFunc K} (hx : x.intDegree ≤ 0) (n : ℕ) :
    (x ^ n).intDegree ≤ 0 := by
  by_cases hx0 : x = 0
  · cases n <;> simp [hx0]
  rw [intDegree_pow hx0]
  exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hx

/-- For `0 ≤ m`, a sum of two rational functions of degree at most `m` has degree at most `m`. -/
theorem intDegree_add_le_of_le {x y : RatFunc K} {m : ℤ}
    (hm : 0 ≤ m) (hx : x.intDegree ≤ m) (hy : y.intDegree ≤ m) :
    (x + y).intDegree ≤ m := by
  by_cases hxy : x + y = 0
  · simp [hxy, hm]
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  exact (RatFunc.intDegree_add_le hxy).trans (max_le hx hy)

/-- For `0 ≤ m + n`, a product of rational functions of degrees at most `m` and `n` has degree at
most `m + n`. -/
theorem intDegree_mul_le_of_le {x y : RatFunc K} {m n : ℤ}
    (hmn : 0 ≤ m + n) (hx : x.intDegree ≤ m) (hy : y.intDegree ≤ n) :
    (x * y).intDegree ≤ m + n := by
  by_cases hx0 : x = 0
  · simp [hx0, hmn]
  by_cases hy0 : y = 0
  · simp [hy0, hmn]
  rw [RatFunc.intDegree_mul hx0 hy0]
  exact add_le_add hx hy

end

end MathlibExt.AlgebraicGeometry.EllipticCurve.ManinProjectiveDegree
