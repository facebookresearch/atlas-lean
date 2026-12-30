/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Proper hypergeometric terms

A function `F(n, k)` of a natural number `n` and an integer `k` is a proper hypergeometric term
if it is a polynomial times a ratio of factorials of integer-linear forms in `(n, k)` times a
power `ξ ^ k`. A `ProperHypergeometricForm` holds the data of such an expression, and
`IsProperHypergeometricTerm F` says that `F` has one. The constant terms of the linear forms may
be any elements of the field; `offsetFactorial` defines the factorials that then occur.

`IsProperHypergeometricTerm.isBivariateHypergeometricTerm` proves that every proper
hypergeometric term is hypergeometric in both variables. The function `1 / (n² + k² + 1)` is
hypergeometric in both variables but not proper. The proofs are derived here. For hypergeometric
terms in one variable, see `MathlibExt/Combinatorics/Enumerative/HypergeometricTerm.lean`.

In a bivariate polynomial `P : K[X][Y]`, the inner variable `X` stands for `n` and the outer
variable `Y` for `k`, so `P.natDegree` is the degree in `k`.

## References

* [M. Petkovšek, H. S. Wilf and D. Zeilberger, *A = B*
  (§4.4, (4.4.1), p. 64)][petkovsek1996ab] (not read; unverified).
* [M. Kauers and P. Paule, *The Concrete Tetrahedron*
  (§5.5)][kauers2011concrete] (not read; unverified).
-/

@[expose] public section

open Polynomial
open scoped Polynomial.Bivariate Nat

namespace MetaMathlibExt

variable {K : Type*} [Field K]

/-! ### Factorials with an offset in the field -/

open Classical in
/-- The factorial $(c + m)!$ for an element $c$ of a field $K$ and an integer $m$, used when $K$
has characteristic zero.

* If $c + m$ is a natural number $j$, the value is the ordinary factorial $j!$.
* If $c + m$ is a negative integer, the factorial has a pole and the value is $0$ by
  convention. Its inverse in $K$ is then $0$ as well, which is the rule $1 / (-j-1)! = 0$ for
  natural numbers $j$.
* If $c + m$ is not an integer, the value is the Gamma ratio
  $\Gamma(c + m + 1) / \Gamma(c + 1)$, written with rising factorials so that it makes sense
  in $K$: it is $(c + 1)(c + 2) \cdots (c + m)$ for $m \ge 0$, and the inverse of
  $(c + m + 1)(c + m + 2) \cdots c$ for $m < 0$.

The formula makes sense in every field, but only in characteristic zero does $c + m$ determine
the natural number $j$. -/
noncomputable def offsetFactorial (c : K) (m : ℤ) : K :=
  if h : ∃ j : ℕ, c + m = j then (h.choose ! : K)
  else if ∃ j : ℕ, c + m = -(j + 1) then 0
  else (ascPochhammer K m.toNat).eval (c + 1) / (ascPochhammer K (-m).toNat).eval (c + m + 1)

/-- Let $K$ be a field of characteristic zero, $c \in K$ and $m$ an integer. If $c + m$ is the
natural number $j$, then the factorial $(c + m)!$ of `offsetFactorial` is $j!$. -/
theorem offsetFactorial_of_eq_natCast [CharZero K] {c : K} {m : ℤ} {j : ℕ} (h : c + m = j) :
    offsetFactorial c m = (j ! : K) := by
  have hex : ∃ i : ℕ, c + m = i := ⟨j, h⟩
  have hj : hex.choose = j := Nat.cast_injective (R := K) (hex.choose_spec.symm.trans h)
  rw [offsetFactorial, dite_eq_left hex, hj]

/-- Let $K$ be a field of characteristic zero, $c \in K$ and $m$ an integer. If $c + m$ is the
negative integer $-(j + 1)$ for a natural number $j$, then the factorial $(c + m)!$ of
`offsetFactorial` is $0$ by convention. -/
theorem offsetFactorial_of_eq_neg [CharZero K] {c : K} {m : ℤ} {j : ℕ}
    (h : c + m = -(j + 1)) : offsetFactorial c m = 0 := by
  have hex : ¬ ∃ i : ℕ, c + m = i := by
    rintro ⟨i, hi⟩
    have h0 : ((i + (j + 1) : ℕ) : K) = 0 := by
      push_cast
      linear_combination h - hi
    exact absurd (Nat.cast_eq_zero.mp h0) (by omega)
  rw [offsetFactorial, dite_eq_right hex, ite_eq_left ⟨j, h⟩]

/-- Let $K$ be a field of characteristic zero. For integers $z$ and $m$, the factorial
$(z + m)!$ of `offsetFactorial` is the ordinary factorial if $z + m \ge 0$, and $0$ by
convention if $z + m < 0$. -/
theorem offsetFactorial_intCast [CharZero K] (z m : ℤ) :
    offsetFactorial (z : K) m = if 0 ≤ z + m then ((z + m).toNat ! : K) else 0 := by
  split_ifs with h
  · refine offsetFactorial_of_eq_natCast ?_
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h, Int.cast_add]
  · refine offsetFactorial_of_eq_neg (j := (-(z + m) - 1).toNat) ?_
    have hj : (((-(z + m) - 1).toNat : ℤ) : K) = ((-(z + m) - 1 : ℤ) : K) := by
      rw [Int.toNat_of_nonneg (by omega)]
    rw [← Int.cast_natCast, hj]
    push_cast
    ring

private theorem offsetFactorial_add_one [CharZero K] {c : K} {m : ℤ}
    (h : ∀ j : ℕ, c + m ≠ -(j + 1)) :
    offsetFactorial c (m + 1) = (c + m + 1) * offsetFactorial c m := by
  by_cases hex : ∃ j : ℕ, c + m = j
  · obtain ⟨j, hj⟩ := hex
    rw [offsetFactorial_of_eq_natCast hj, offsetFactorial_of_eq_natCast (j := j + 1)
      (by push_cast; linear_combination hj), Nat.factorial_succ, hj]
    push_cast
    ring
  · have hex' : ¬ ∃ j : ℕ, c + ((m + 1 : ℤ) : K) = j := by
      rintro ⟨j, hj⟩
      push_cast at hj
      cases j with
      | zero => exact h 0 (by push_cast at hj ⊢; linear_combination hj)
      | succ i => exact hex ⟨i, by push_cast at hj; linear_combination hj⟩
    have hneg : ¬ ∃ j : ℕ, c + m = -(j + 1) := by simpa using h
    have hneg' : ¬ ∃ j : ℕ, c + ((m + 1 : ℤ) : K) = -(j + 1) := by
      rintro ⟨j, hj⟩
      exact h (j + 1) (by push_cast at hj ⊢; linear_combination hj)
    have hx : c + m + 1 ≠ 0 := fun hz ↦ h 0 (by push_cast; linear_combination hz)
    rw [offsetFactorial, offsetFactorial, dite_eq_right hex, dite_eq_right hex',
      ite_eq_right hneg, ite_eq_right hneg']
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      have h1 : ((i : ℤ) + 1).toNat = i + 1 := by omega
      have h2 : (-((i : ℤ) + 1)).toNat = 0 := by omega
      have h3 : (-(i : ℤ)).toNat = 0 := by omega
      simp only [h1, h2, h3, Int.toNat_natCast, ascPochhammer_succ_eval, ascPochhammer_zero,
        eval_one, div_one, Int.cast_natCast]
      ring
    · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m - 1 by omega)
      have h1 : (-m).toNat = i + 1 := by omega
      have h2 : (-(m + 1)).toNat = i := by omega
      have h3 : m.toNat = 0 := by omega
      have h4 : (m + 1).toNat = 0 := by omega
      have h5 : (ascPochhammer K (i + 1)).eval (c + m + 1) =
          (c + m + 1) * (ascPochhammer K i).eval (c + ((m + 1 : ℤ) : K) + 1) := by
        rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp]
        push_cast
        simp [add_assoc]
      rw [h1, h2, h3, h4, h5, ascPochhammer_zero, eval_one, ← div_div, mul_div_assoc',
        mul_one_div_cancel hx]

private theorem offsetFactorial_add_natCast [CharZero K] {c : K} {m : ℤ}
    (h : ∀ j : ℕ, c + m ≠ -(j + 1)) (i : ℕ) :
    offsetFactorial c (m + i) = (ascPochhammer K i).eval (c + m + 1) * offsetFactorial c m := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi : ∀ j : ℕ, c + ((m + i : ℤ) : K) ≠ -(j + 1) := by
      intro j hj
      exact h (i + j) (by push_cast at hj ⊢; linear_combination hj)
    rw [Nat.cast_succ, ← add_assoc, offsetFactorial_add_one hi, ih, ascPochhammer_succ_eval]
    push_cast
    ring

private theorem inv_offsetFactorial [CharZero K] (c : K) (m : ℤ) (i : ℕ) :
    (offsetFactorial c m)⁻¹ =
      (ascPochhammer K i).eval (c + m + 1) * (offsetFactorial c (m + i))⁻¹ := by
  by_cases h : ∃ j : ℕ, c + m = -(j + 1)
  · obtain ⟨j, hj⟩ := h
    rw [offsetFactorial_of_eq_neg hj, inv_zero, eq_comm, mul_eq_zero]
    rcases lt_or_ge j i with hji | hij
    · exact Or.inl ((ascPochhammer_eval_eq_zero_iff i _).mpr
        ⟨j, hji, by rw [hj]; ring⟩)
    · refine Or.inr (inv_eq_zero.mpr (offsetFactorial_of_eq_neg (j := j - i) ?_))
      push_cast [Nat.cast_sub hij]
      linear_combination hj
  · have h' : ∀ j : ℕ, c + m ≠ -(j + 1) := by simpa using h
    have hne : (ascPochhammer K i).eval (c + m + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, _, hj⟩
      exact h' j (by rw [hj]; ring)
    rw [offsetFactorial_add_natCast h', mul_inv, mul_inv_cancel_left₀ hne]

private theorem offsetFactorial_shift [CharZero K] {c : K} {m s : ℤ}
    (h : ∀ j : ℕ, c + m ≠ -(j + 1)) (h' : ∀ j : ℕ, c + ((m + s : ℤ) : K) ≠ -(j + 1)) :
    (ascPochhammer K (-s).toNat).eval (c + m + s + 1) * offsetFactorial c (m + s) =
      (ascPochhammer K s.toNat).eval (c + m + 1) * offsetFactorial c m := by
  rcases le_total 0 s with hs | hs
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    simp [offsetFactorial_add_natCast h i]
  · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hs)
    have h1 := offsetFactorial_add_natCast h' i
    have h2 : m + s + (i : ℤ) = m := by omega
    have h3 : s.toNat = 0 := by omega
    rw [h2] at h1
    rw [hi, h1, h3, Int.toNat_natCast, ascPochhammer_zero, eval_one, one_mul, Int.cast_add,
      ← add_assoc]

private theorem inv_offsetFactorial_shift [CharZero K] (c : K) (m s : ℤ) :
    (ascPochhammer K s.toNat).eval (c + m + 1) * (offsetFactorial c (m + s))⁻¹ =
      (ascPochhammer K (-s).toNat).eval (c + m + s + 1) * (offsetFactorial c m)⁻¹ := by
  rcases le_total 0 s with hs | hs
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    simp [inv_offsetFactorial c m i]
  · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hs)
    have h1 := inv_offsetFactorial c (m + s) i
    have h2 : m + s + (i : ℤ) = m := by omega
    have h3 : s.toNat = 0 := by omega
    rw [h2] at h1
    rw [hi, h1, h3, Int.toNat_natCast, ascPochhammer_zero, eval_one, one_mul, Int.cast_add,
      ← add_assoc]

/-! ### Proper hypergeometric forms -/

/-- An integer-linear form $a n + b k + c$ in two variables $n$ and $k$: the slopes $a$ and $b$
are integers, and the constant term $c$ is an element of a type $K$. -/
structure IntegerLinearForm (K : Type*) where
  /-- The integer slope $a$ in the variable $n$. -/
  nSlope : ℤ
  /-- The integer slope $b$ in the variable $k$. -/
  kSlope : ℤ
  /-- The constant term $c$. -/
  offset : K

/-- For an integer-linear form $a n + b k + c$, a natural number $n$ and an integer $k$, the
integer $a n + b k$. -/
def IntegerLinearForm.slopePart (L : IntegerLinearForm K) (n : ℕ) (k : ℤ) : ℤ :=
  L.nSlope * n + L.kSlope * k

/-- The data of an expression

$$
P(n, k)\, \frac{\prod_i (a_i n + b_i k + c_i)!}{\prod_j (a'_j n + b'_j k + c'_j)!}\, \xi^k
$$

over a field $K$: a polynomial $P$ in two variables over $K$, a finite list of integer-linear
forms $a_i n + b_i k + c_i$ for the numerator, a finite list of integer-linear forms
$a'_j n + b'_j k + c'_j$ for the denominator, and a nonzero element $\xi$ of $K$. The slopes
are integers and the constant terms are elements of $K$. -/
structure ProperHypergeometricForm (K : Type*) [Field K] where
  /-- The polynomial $P(n, k)$; its inner variable `X` is $n$ and its outer variable `Y` is
  $k$. -/
  poly : K[X][Y]
  /-- The integer-linear forms whose factorials are multiplied in the numerator. -/
  numerator : List (IntegerLinearForm K)
  /-- The integer-linear forms whose factorials are multiplied in the denominator. -/
  denominator : List (IntegerLinearForm K)
  /-- The nonzero base $\xi$ of the exponential factor $\xi^k$. -/
  base : Kˣ

namespace ProperHypergeometricForm

/-- Let $T$ be an expression
$P(n, k) \prod_i (a_i n + b_i k + c_i)! / \prod_j (a'_j n + b'_j k + c'_j)! \cdot \xi^k$ over a
field $K$. It is **well-defined** at a natural number $n$ and an integer $k$ if no argument
$a_i n + b_i k + c_i$ in the numerator is a negative integer. -/
def WellDefinedAt (T : ProperHypergeometricForm K) (n : ℕ) (k : ℤ) : Prop :=
  ∀ L ∈ T.numerator, ∀ j : ℕ, L.offset + (L.slopePart n k : K) ≠ -(j + 1)

/-- Let $T$ be an expression
$P(n, k) \prod_i (a_i n + b_i k + c_i)! / \prod_j (a'_j n + b'_j k + c'_j)! \cdot \xi^k$ over a
field $K$. This is its value at a natural number $n$ and an integer $k$, with the factorials of
`offsetFactorial` and the convention $x / 0 = 0$. In characteristic zero the value is therefore
$0$ if some argument in the denominator is a negative integer. The value is meaningful only
where $T$ is well-defined. -/
noncomputable def eval (T : ProperHypergeometricForm K) (n : ℕ) (k : ℤ) : K :=
  T.poly.evalEval (n : K) (k : K) *
    ((T.numerator.map fun L ↦ offsetFactorial L.offset (L.slopePart n k)).prod /
      (T.denominator.map fun L ↦ offsetFactorial L.offset (L.slopePart n k)).prod) *
    (T.base : K) ^ k

/-- Let $T$ be an expression
$P(n, k) \prod_i (a_i n + b_i k + c_i)! / \prod_j (a'_j n + b'_j k + c'_j)! \cdot \xi^k$ over a
field of characteristic zero. If some argument $a'_j n + b'_j k + c'_j$ in the denominator is a
negative integer at $(n, k)$, then the value of $T$ at $(n, k)$ is $0$. -/
theorem eval_eq_zero [CharZero K] (T : ProperHypergeometricForm K) {n : ℕ} {k : ℤ}
    {L : IntegerLinearForm K} (hL : L ∈ T.denominator) {j : ℕ}
    (h : L.offset + (L.slopePart n k : K) = -(j + 1)) : T.eval n k = 0 := by
  have h0 : (T.denominator.map fun L ↦ offsetFactorial L.offset (L.slopePart n k)).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨L, hL, offsetFactorial_of_eq_neg h⟩)
  simp [eval, h0]

end ProperHypergeometricForm

/-- Let $K$ be a field of characteristic zero, and let $F$ be a function with values in $K$ on a
set $D$ of pairs $(n, k)$ of a natural number $n$ and an integer $k$. Then $F$ is a
**proper hypergeometric term** if it can be written on $D$ in the form

$$
F(n, k) =
P(n, k)\, \frac{\prod_i (a_i n + b_i k + c_i)!}{\prod_j (a'_j n + b'_j k + c'_j)!}\, \xi^k,
$$

where $P$ is a polynomial in two variables over $K$, both products are finite, the slopes
$a_i, b_i, a'_j, b'_j$ are integers, the constant terms $c_i, c'_j$ are elements of $K$, and
$\xi$ is a nonzero element of $K$.

For every $(n, k)$ in $D$ this requires that the right-hand side is well-defined, which means
that no argument $a_i n + b_i k + c_i$ in the numerator is a negative integer, and that
$F(n, k)$ is its value. The value is $0$ if some argument in the denominator is a negative
integer. If $D$ is empty, the condition holds trivially.

The factorial of a natural number is the ordinary one, so integer constant terms give ratios of
ordinary factorials. If $c$ is not an integer and $m$ is an integer, then $(c + m)!$ stands for
the Gamma ratio $\Gamma(c + m + 1) / \Gamma(c + 1)$, which is a rising factorial or the inverse
of one. It differs from $\Gamma(c + m + 1)$ by a factor that does not depend on $(n, k)$, and
$P$ can absorb this factor.

The condition itself makes sense in any characteristic. We retain `_hchar` to match the
characteristic-zero setting, where distinct natural numbers stay distinct in $K$.

Source: [M. Petkovšek, H. S. Wilf and D. Zeilberger, *A = B*
(§4.4, (4.4.1), p. 64)][petkovsek1996ab] (not read; unverified). -/
def IsProperHypergeometricTerm [_hchar : CharZero K] {D : Set (ℕ × ℤ)} (F : D → K) : Prop :=
  ∃ T : ProperHypergeometricForm K, ∀ x : D,
    T.WellDefinedAt x.val.1 x.val.2 ∧ F x = T.eval x.val.1 x.val.2

/-! ### Terms that are hypergeometric in both variables -/

/-- Let $K$ be a field of characteristic zero, and let $F$ be a function with values in $K$ on a
set $D$ of pairs $(n, k)$ of a natural number $n$ and an integer $k$. Then $F$ is
**hypergeometric in both variables** if its shift ratios $F(n+1, k) / F(n, k)$ and
$F(n, k+1) / F(n, k)$ are given by rational functions in $K(n, k)$.

For the shift of $n$ this means that there are polynomials $A$ and $B$ in two variables over
$K$, with $B \ne 0$, such that whenever $(n, k)$ and $(n+1, k)$ both lie in $D$,

$$
B(n, k)\, F(n+1, k) = A(n, k)\, F(n, k),
$$

and $B(n, k) \ne 0$ if $F(n, k) \ne 0$. So the ratio is $A(n, k) / B(n, k)$ wherever
$F(n, k) \ne 0$, and the equation still makes sense where $F(n, k) = 0$. For the shift of $k$
the same is required of $(n, k)$ and $(n, k+1)$, with polynomials of its own.

The condition itself makes sense in any characteristic. We retain `_hchar` to match the
characteristic-zero setting, where distinct natural numbers stay distinct in $K$. -/
def IsBivariateHypergeometricTerm [_hchar : CharZero K] {D : Set (ℕ × ℤ)} (F : D → K) : Prop :=
  (∃ A B : K[X][Y], B ≠ 0 ∧
    ∀ (n : ℕ) (k : ℤ) (h : (n, k) ∈ D) (h' : (n + 1, k) ∈ D),
      (F ⟨(n, k), h⟩ ≠ 0 → B.evalEval (n : K) (k : K) ≠ 0) ∧
        B.evalEval (n : K) (k : K) * F ⟨(n + 1, k), h'⟩ =
          A.evalEval (n : K) (k : K) * F ⟨(n, k), h⟩) ∧
  (∃ A B : K[X][Y], B ≠ 0 ∧
    ∀ (n : ℕ) (k : ℤ) (h : (n, k) ∈ D) (h' : (n, k + 1) ∈ D),
      (F ⟨(n, k), h⟩ ≠ 0 → B.evalEval (n : K) (k : K) ≠ 0) ∧
        B.evalEval (n : K) (k : K) * F ⟨(n, k + 1), h'⟩ =
          A.evalEval (n : K) (k : K) * F ⟨(n, k), h⟩)

section Shift

variable {A : Type*} [CommRing A] [Algebra K A]

private theorem map_ascPochhammer_eval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (i : ℕ) (r : R) :
    f ((ascPochhammer R i).eval r) = (ascPochhammer S i).eval (f r) := by
  rw [ascPochhammer_eval₂ f, eval₂_at_apply]

private theorem algHom_aevalAeval {B : Type*} [CommRing B] [Algebra K B] (f : A →ₐ[K] B)
    (x y : A) (P : K[X][Y]) :
    f (aevalAeval x y P) = aevalAeval (f x) (f y) P := by
  have h : f.comp (aevalAeval x y) = aevalAeval (f x) (f y) :=
    (aevalAevalEquiv K B).symm.injective (by simp)
  exact congr($h P)

private noncomputable def linPoly (L : IntegerLinearForm K) : K[X][Y] :=
  C (C (L.nSlope : K) * X) + C (C (L.kSlope : K)) * Y + C (C L.offset)

private theorem aevalAeval_linPoly (x y : A) (L : IntegerLinearForm K) :
    aevalAeval x y (linPoly L) = L.nSlope * x + L.kSlope * y + algebraMap K A L.offset := by
  simp [linPoly]

private noncomputable def upPoly (s : ℤ) (L : IntegerLinearForm K) : K[X][Y] :=
  (ascPochhammer K[X][Y] s.toNat).eval (linPoly L + 1)

private noncomputable def downPoly (s : ℤ) (L : IntegerLinearForm K) : K[X][Y] :=
  (ascPochhammer K[X][Y] (-s).toNat).eval (linPoly L + (s : K[X][Y]) + 1)

private theorem aevalAeval_upPoly (x y : A) (s : ℤ) (L : IntegerLinearForm K) :
    aevalAeval x y (upPoly s L) =
      (ascPochhammer A s.toNat).eval (aevalAeval x y (linPoly L) + 1) := by
  have h := map_ascPochhammer_eval (aevalAeval (R := K) x y).toRingHom s.toNat (linPoly L + 1)
  simpa [upPoly] using h

private theorem aevalAeval_downPoly (x y : A) (s : ℤ) (L : IntegerLinearForm K) :
    aevalAeval x y (downPoly s L) =
      (ascPochhammer A (-s).toNat).eval (aevalAeval x y (linPoly L) + s + 1) := by
  have h := map_ascPochhammer_eval (aevalAeval (R := K) x y).toRingHom (-s).toNat
    (linPoly L + (s : K[X][Y]) + 1)
  simpa [downPoly] using h

/-- The change $a p + b q$ of $a n + b k$ for an integer-linear form $a n + b k + c$ when
$(n, k)$ moves by $(p, q)$, for natural numbers $p$ and $q$. -/
private def step (p q : ℕ) (L : IntegerLinearForm K) : ℤ :=
  L.nSlope * p + L.kSlope * q

/-- The product of the linear factors in the denominator of $T(n + p, k + q) / T(n, k)$, for an
expression $T$ and natural numbers $p$ and $q$. -/
private noncomputable def denFactors (T : ProperHypergeometricForm K) (p q : ℕ) : K[X][Y] :=
  (T.numerator.map fun L ↦ downPoly (step p q L) L).prod *
    (T.denominator.map fun L ↦ upPoly (step p q L) L).prod

/-- The product of the linear factors in the numerator of $T(n + p, k + q) / T(n, k)$, for an
expression $T$ and natural numbers $p$ and $q$. -/
private noncomputable def numFactors (T : ProperHypergeometricForm K) (p q : ℕ) : K[X][Y] :=
  (T.numerator.map fun L ↦ upPoly (step p q L) L).prod *
    (T.denominator.map fun L ↦ downPoly (step p q L) L).prod

/-- The polynomial $P(n + p, k + q)$ for a polynomial $P$ and natural numbers $p$ and $q$. -/
private noncomputable def shiftPoly (p q : ℕ) (P : K[X][Y]) : K[X][Y] :=
  aevalAeval (C X + (p : K[X][Y])) (Y + (q : K[X][Y])) P

private theorem aevalAeval_shiftPoly (x y : A) (p q : ℕ) (P : K[X][Y]) :
    aevalAeval x y (shiftPoly p q P) = aevalAeval (x + p) (y + q) P := by
  rw [shiftPoly, algHom_aevalAeval]
  simp

private theorem aevalAeval_linPoly_natCast (n : ℕ) (k : ℤ) (L : IntegerLinearForm K) :
    aevalAeval (n : K) (k : K) (linPoly L) = L.offset + (L.slopePart n k : K) := by
  rw [aevalAeval_linPoly, IntegerLinearForm.slopePart]
  simp
  ring

omit [Field K] in
private theorem slopePart_add (L : IntegerLinearForm K) (p q n : ℕ) (k : ℤ) :
    L.slopePart (n + p) (k + q) = L.slopePart n k + step p q L := by
  simp only [IntegerLinearForm.slopePart, step]
  push_cast
  ring

variable [CharZero K]

/-- Let $T$ be an expression with polynomial $P$ and base $\xi$ over a field of characteristic
zero, and let $n, p, q$ be natural numbers and $k$ an integer. Suppose that $T$ is well-defined
at $(n, k)$ and at $(n + p, k + q)$. With `denFactors T p q` and `numFactors T p q` taken at
$(n, k)$, $P(n, k)$ times `denFactors` times $T(n + p, k + q)$ is
$\xi^q P(n + p, k + q)$ times `numFactors` times $T(n, k)$. -/
private theorem shift_eval (T : ProperHypergeometricForm K) (p q n : ℕ) (k : ℤ)
    (h : T.WellDefinedAt n k) (h' : T.WellDefinedAt (n + p) (k + q)) :
    aevalAeval (n : K) (k : K) (T.poly * denFactors T p q) * T.eval (n + p) (k + q) =
      aevalAeval (n : K) (k : K) (C (C ((T.base : K) ^ q)) * shiftPoly p q T.poly *
        numFactors T p q) * T.eval n k := by
  have hN : aevalAeval (n : K) (k : K) (T.numerator.map fun L ↦ downPoly (step p q L) L).prod *
        (T.numerator.map fun L ↦ offsetFactorial L.offset (L.slopePart (n + p) (k + q))).prod =
      aevalAeval (n : K) (k : K) (T.numerator.map fun L ↦ upPoly (step p q L) L).prod *
        (T.numerator.map fun L ↦ offsetFactorial L.offset (L.slopePart n k)).prod := by
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map, ← List.prod_map_mul,
      ← List.prod_map_mul]
    refine congrArg List.prod (List.map_congr_left fun L hL ↦ ?_)
    have h1 := h' L hL
    rw [slopePart_add] at h1
    simp only [Function.comp_apply, aevalAeval_upPoly, aevalAeval_downPoly,
      aevalAeval_linPoly_natCast, slopePart_add]
    exact offsetFactorial_shift (h L hL) h1
  have hD : aevalAeval (n : K) (k : K) (T.denominator.map fun L ↦ upPoly (step p q L) L).prod *
        ((T.denominator.map fun L ↦
          offsetFactorial L.offset (L.slopePart (n + p) (k + q))).prod)⁻¹ =
      aevalAeval (n : K) (k : K) (T.denominator.map fun L ↦ downPoly (step p q L) L).prod *
        ((T.denominator.map fun L ↦ offsetFactorial L.offset (L.slopePart n k)).prod)⁻¹ := by
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map, List.prod_inv, List.prod_inv,
      List.map_map, List.map_map, ← List.prod_map_mul, ← List.prod_map_mul]
    refine congrArg List.prod (List.map_congr_left fun L hL ↦ ?_)
    simp only [Function.comp_apply, aevalAeval_upPoly, aevalAeval_downPoly,
      aevalAeval_linPoly_natCast, slopePart_add]
    exact inv_offsetFactorial_shift _ _ _
  have hP : aevalAeval (n : K) (k : K) (shiftPoly p q T.poly) =
      T.poly.evalEval ((n + p : ℕ) : K) ((k + q : ℤ) : K) := by
    rw [aevalAeval_shiftPoly, coe_aevalAeval_eq_evalEval]
    push_cast
    rfl
  have hB : aevalAeval (n : K) (k : K) (C (C ((T.base : K) ^ q)) : K[X][Y]) =
      (T.base : K) ^ q := by
    simp
  have hz : (T.base : K) ^ (k + q) = (T.base : K) ^ q * (T.base : K) ^ k := by
    rw [zpow_add₀ T.base.ne_zero, zpow_natCast, mul_comm]
  rw [ProperHypergeometricForm.eval, ProperHypergeometricForm.eval, hz, denFactors, numFactors,
    map_mul, map_mul, map_mul, map_mul, map_mul, hP, hB, div_eq_mul_inv, div_eq_mul_inv,
    coe_aevalAeval_eq_evalEval]
  rw [coe_aevalAeval_eq_evalEval] at hN hD
  linear_combination (T.poly.evalEval (n : K) (k : K)) *
    (T.poly.evalEval ((n + p : ℕ) : K) ((k + q : ℤ) : K)) * (T.base : K) ^ q *
    (T.base : K) ^ k * (congr($hN * $hD))

private theorem denFactors_eval_ne_zero (T : ProperHypergeometricForm K) (p q n : ℕ) (k : ℤ)
    (h' : T.WellDefinedAt (n + p) (k + q)) (hne : T.eval n k ≠ 0) :
    aevalAeval (n : K) (k : K) (T.poly * denFactors T p q) ≠ 0 := by
  have hP : aevalAeval (n : K) (k : K) T.poly ≠ 0 := by
    intro h0
    rw [coe_aevalAeval_eq_evalEval] at h0
    simp [ProperHypergeometricForm.eval, h0] at hne
  rw [denFactors, map_mul, map_mul, map_list_prod, map_list_prod, List.map_map, List.map_map]
  refine mul_ne_zero hP (mul_ne_zero (List.prod_ne_zero ?_) (List.prod_ne_zero ?_))
  · rw [List.mem_map]
    rintro ⟨L, hL, h0⟩
    rw [Function.comp_apply, aevalAeval_downPoly, aevalAeval_linPoly_natCast,
      ascPochhammer_eval_eq_zero_iff] at h0
    obtain ⟨j, _, hj⟩ := h0
    refine h' L hL j ?_
    rw [slopePart_add, Int.cast_add]
    linear_combination hj
  · rw [List.mem_map]
    rintro ⟨L, hL, h0⟩
    rw [Function.comp_apply, aevalAeval_upPoly, aevalAeval_linPoly_natCast,
      ascPochhammer_eval_eq_zero_iff] at h0
    obtain ⟨j, _, hj⟩ := h0
    exact hne (T.eval_eq_zero hL (j := j) (by linear_combination hj))

/-- Let $K$ be a field of characteristic zero, $A$ a domain that is a $K$-algebra, and
$x, y \in A$. Let $T$ be an expression over $K$ and let $p$ and $q$ be natural numbers. Suppose
that $a x + b y + c \ne 0$ for all $c \in K$ and all integers $a, b$ with $a p + b q \ne 0$. Then
`denFactors T p q` does not vanish at $(x, y)$. -/
private theorem denFactors_ne_zero_of [IsDomain A] (T : ProperHypergeometricForm K) (p q : ℕ)
    (x y : A) (h : ∀ (a b : ℤ) (c : K), a * p + b * q ≠ 0 →
      (a : A) * x + b * y + algebraMap K A c ≠ 0) :
    aevalAeval x y (denFactors T p q) ≠ 0 := by
  have : CharZero A := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K A)
  rw [denFactors, map_mul, map_list_prod, map_list_prod, List.map_map, List.map_map]
  refine mul_ne_zero (List.prod_ne_zero ?_) (List.prod_ne_zero ?_)
  · rw [List.mem_map]
    rintro ⟨L, hL, h0⟩
    rw [Function.comp_apply, aevalAeval_downPoly, aevalAeval_linPoly,
      ascPochhammer_eval_eq_zero_iff] at h0
    obtain ⟨j, hjs, hj⟩ := h0
    refine h L.nSlope L.kSlope (L.offset + step p q L + 1 + j) ?_ ?_
    · change step p q L ≠ 0
      omega
    · simp only [map_add, map_intCast, map_natCast, map_one]
      linear_combination hj
  · rw [List.mem_map]
    rintro ⟨L, hL, h0⟩
    rw [Function.comp_apply, aevalAeval_upPoly, aevalAeval_linPoly,
      ascPochhammer_eval_eq_zero_iff] at h0
    obtain ⟨j, hjs, hj⟩ := h0
    refine h L.nSlope L.kSlope (L.offset + 1 + j) ?_ ?_
    · change step p q L ≠ 0
      omega
    · simp only [map_add, map_natCast, map_one]
      linear_combination hj

private theorem denFactors_ne_zero (T : ProperHypergeometricForm K) (p q : ℕ) :
    denFactors T p q ≠ 0 := by
  have h := denFactors_ne_zero_of T p q (C X : K[X][Y]) Y ?_
  · exact fun h0 ↦ h (by rw [h0, map_zero])
  · intro a b c hab h0
    have h1 := congrArg (fun P : K[X][Y] ↦ P.evalEval 0 0) h0
    have h2 := congrArg (fun P : K[X][Y] ↦ P.evalEval 1 0) h0
    have h3 := congrArg (fun P : K[X][Y] ↦ P.evalEval 0 1) h0
    simp only [evalEval_add, evalEval_mul, evalEval_intCast, evalEval_C, evalEval_X, eval_X,
      evalEval_zero, IsScalarTower.algebraMap_apply K K[X] K[X][Y], algebraMap_eq, eval_C, mul_zero,
      mul_one, zero_add, add_zero] at h1 h2 h3
    rw [h1, add_zero, Int.cast_eq_zero] at h2 h3
    simp [h2, h3] at hab

private theorem exists_shift_ratio {D : Set (ℕ × ℤ)} {F : D → K}
    (h : IsProperHypergeometricTerm F) (p q : ℕ) :
    ∃ A B : K[X][Y], B ≠ 0 ∧
      ∀ (n : ℕ) (k : ℤ) (h : (n, k) ∈ D) (h' : (n + p, k + (q : ℤ)) ∈ D),
        (F ⟨(n, k), h⟩ ≠ 0 → B.evalEval (n : K) (k : K) ≠ 0) ∧
          B.evalEval (n : K) (k : K) * F ⟨(n + p, k + (q : ℤ)), h'⟩ =
            A.evalEval (n : K) (k : K) * F ⟨(n, k), h⟩ := by
  obtain ⟨T, hT⟩ := h
  by_cases hP : T.poly = 0
  · have hF : ∀ x, F x = 0 := by
      intro x
      simp [(hT x).2, ProperHypergeometricForm.eval, hP]
    exact ⟨0, 1, one_ne_zero, fun n k h h' ↦ by simp [hF]⟩
  · refine ⟨C (C ((T.base : K) ^ q)) * shiftPoly p q T.poly * numFactors T p q,
      T.poly * denFactors T p q, mul_ne_zero hP (denFactors_ne_zero T p q),
      fun n k h h' ↦ ⟨fun hF ↦ ?_, ?_⟩⟩
    · rw [(hT _).2] at hF
      have := denFactors_eval_ne_zero T p q n k (hT ⟨_, h'⟩).1 hF
      rwa [coe_aevalAeval_eq_evalEval] at this
    · rw [(hT _).2, (hT _).2]
      have := shift_eval T p q n k (hT ⟨_, h⟩).1 (hT ⟨_, h'⟩).1
      rwa [coe_aevalAeval_eq_evalEval] at this

end Shift

variable [CharZero K] {D : Set (ℕ × ℤ)} {F : D → K}

/-- Let $K$ be a field of characteristic zero. Every proper hypergeometric term $F(n, k)$ with
values in $K$, on a set of pairs of a natural number $n$ and an integer $k$, is hypergeometric in
both variables: its shift ratios $F(n+1, k) / F(n, k)$ and $F(n, k+1) / F(n, k)$ are given by
rational functions in $K(n, k)$. The proof is derived here. -/
theorem IsProperHypergeometricTerm.isBivariateHypergeometricTerm
    (h : IsProperHypergeometricTerm F) : IsBivariateHypergeometricTerm F := by
  constructor
  · simpa using exists_shift_ratio h 1 0
  · simpa using exists_shift_ratio h 0 1

/-! ### A term that is not proper -/

private theorem eq_zero_of_evalEval_natCast {P : K[X][Y]}
    (h : ∀ n k : ℕ, P.evalEval (n : K) (k : K) = 0) : P = 0 := by
  have hinf : (Set.range ((↑) : ℕ → K)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  have h1 (n : ℕ) : P.map (evalRingHom (n : K)) = 0 := by
    refine eq_zero_of_infinite_isRoot _ (hinf.mono ?_)
    rintro _ ⟨k, rfl⟩
    exact (map_evalRingHom_eval _ _ _).trans (h n k)
  have h2 (i : ℕ) : P.coeff i = 0 := by
    refine eq_zero_of_infinite_isRoot _ (hinf.mono ?_)
    rintro _ ⟨n, rfl⟩
    simpa using congrArg (fun p : K[X] ↦ p.coeff i) (h1 n)
  ext i j
  simp [h2 i]

/-- Let $K$ be a field of characteristic zero and $A$ a commutative ring that contains $K[X]$, with
the $K$-algebra structure this gives. If $\alpha \in A$ satisfies $\alpha^2 = -(X^2 + 1)$, then
$a \alpha + b X + c \ne 0$ for all integers $a \ne 0$ and $b$ and all $c \in K$. -/
private theorem linear_ne_zero {A : Type*} [CommRing A] [Algebra K[X] A]
    [Algebra K A] [IsScalarTower K K[X] A] [FaithfulSMul K[X] A] {α : A}
    (hα : α ^ 2 = -(algebraMap K[X] A X ^ 2 + 1)) {a : ℤ} (ha : a ≠ 0) (b : ℤ) (c : K) :
    (a : A) * α + b * algebraMap K[X] A X + algebraMap K A c ≠ 0 := by
  intro h0
  have h1 : algebraMap K[X] A
      ((a : K[X]) ^ 2 * (X ^ 2 + 1) + ((b : K[X]) * X + C c) ^ 2) = 0 := by
    simp only [map_add, map_mul, map_pow, map_intCast, map_one]
    rw [← algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    linear_combination ((a : A) ^ 2) * hα +
      (b * algebraMap K[X] A X + algebraMap K A c - a * α) * h0
  have h2 := (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] A)).mp h1
  have h3 : ((a : K[X]) ^ 2 * (X ^ 2 + 1) + ((b : K[X]) * X + C c) ^ 2) =
      C ((a : K) ^ 2 + (b : K) ^ 2) * X ^ 2 + C (2 * b * c) * X + C ((a : K) ^ 2 + c ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_intCast, map_ofNat]
    ring
  have h4 (u v w : K) : (C u * X ^ 2 + C v * X + C w).coeff 2 = u := by
    simp
  have h5 := h4 ((a : K) ^ 2 + (b : K) ^ 2) (2 * b * c) ((a : K) ^ 2 + c ^ 2)
  rw [← h3, h2, coeff_zero] at h5
  have h6 : a ^ 2 + b ^ 2 = 0 := by exact_mod_cast h5.symm
  have h7 : 0 < a ^ 2 := by positivity
  nlinarith [sq_nonneg b]

private theorem sq_add_sq_add_one_ne_zero (n : ℕ) (k : ℤ) :
    (n : K) ^ 2 + (k : K) ^ 2 + 1 ≠ 0 := by
  have h : (n : ℤ) ^ 2 + k ^ 2 + 1 ≠ 0 := by positivity
  exact_mod_cast h

private theorem eval_poly_eq_zero (T : ProperHypergeometricForm K)
    (h : ∀ (n : ℕ) (k : ℤ), T.WellDefinedAt n k ∧
      T.eval n k = ((n : K) ^ 2 + (k : K) ^ 2 + 1)⁻¹) :
    T.poly.evalEval 0 0 = 0 := by
  -- Clearing denominators in the shift ratio in `n` gives an identity of polynomials.
  have hrel : T.poly * denFactors T 1 0 * (C X ^ 2 + Y ^ 2 + 1) =
      shiftPoly 1 0 T.poly * numFactors T 1 0 * ((C X + 1) ^ 2 + Y ^ 2 + 1) := by
    rw [← sub_eq_zero]
    refine eq_zero_of_evalEval_natCast fun n k ↦ ?_
    have h1 := shift_eval T 1 0 n k (h n k).1 (h (n + 1) (k + (0 : ℕ))).1
    rw [(h n k).2, (h (n + 1) _).2] at h1
    have h2 := sq_add_sq_add_one_ne_zero (K := K) n k
    have h3 := sq_add_sq_add_one_ne_zero (K := K) (n + 1) k
    simp only [coe_aevalAeval_eq_evalEval, pow_zero, map_one, one_mul, Nat.cast_zero,
      add_zero, Int.cast_natCast, Nat.cast_add, Nat.cast_one] at h1 h2 h3
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff h3 h2] at h1
    simp only [evalEval_mul] at h1
    simp only [evalEval_sub, evalEval_mul, evalEval_add, evalEval_pow, evalEval_C,
      evalEval_X, eval_X, evalEval_one]
    linear_combination h1
  -- Evaluate it at `n = α - (j + 1)`, where `α² + k² + 1 = 0`.
  let A := AlgebraicClosure (RatFunc K)
  have : FaithfulSMul K[X] A := (faithfulSMul_iff_algebraMap_injective K[X] A).mpr <| by
    rw [IsScalarTower.algebraMap_eq K[X] (RatFunc K) A]
    exact (algebraMap (RatFunc K) A).injective.comp (RatFunc.algebraMap_injective K)
  let y : A := algebraMap K[X] A X
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (-(y ^ 2 + 1)) two_pos
  have hroot (j : ℕ) : aevalAeval (α - (j + 1)) y T.poly = 0 := by
    induction j using Nat.strong_induction_on with | _ j ih => ?_
    have hf : (α - (j + 1)) ^ 2 + y ^ 2 + 1 ≠ 0 := by
      have h1 := linear_ne_zero hα (a := -(2 * (j + 1))) (by omega) 0 ((j + 1 : K) ^ 2)
      intro h2
      refine h1 ?_
      simp only [map_pow, map_add, map_natCast, map_one]
      push_cast
      linear_combination h2 - hα
    have hden : aevalAeval (α - (j + 1)) y (denFactors T 1 0) ≠ 0 := by
      refine denFactors_ne_zero_of T 1 0 _ _ fun a b c hab h1 ↦ ?_
      refine linear_ne_zero hα (a := a) (by simpa using hab) b (c - a * (j + 1)) ?_
      simp only [map_sub, map_mul, map_add, map_natCast, map_intCast, map_one]
      linear_combination h1
    have h1 := congrArg (aevalAeval (α - (j + 1)) y) hrel
    simp only [map_mul, map_add, map_pow, map_one, aevalAeval_shiftPoly, aevalAeval_X,
      aevalAeval_Y, Nat.cast_one, Nat.cast_zero, add_zero] at h1
    have h2 : aevalAeval (α - (j + 1) + 1) y T.poly * ((α - (j + 1) + 1) ^ 2 + y ^ 2 + 1) = 0 := by
      cases j with
      | zero =>
        refine mul_eq_zero_of_right _ ?_
        push_cast
        linear_combination hα
      | succ i =>
        refine mul_eq_zero_of_left ?_ _
        rw [← ih i (Nat.lt_succ_self i)]
        congr 2
        push_cast
        ring
    have h3 : aevalAeval (α - (j + 1)) y T.poly * (aevalAeval (α - (j + 1)) y (denFactors T 1 0) *
        ((α - (j + 1)) ^ 2 + y ^ 2 + 1)) = 0 := by
      linear_combination h1 + aevalAeval (α - (j + 1)) y (numFactors T 1 0) * h2
    exact (mul_eq_zero.mp h3).resolve_right (mul_ne_zero hden hf)
  -- So `P(x, k)` vanishes for infinitely many `x`, hence for `x = 0`.
  have hx (x : A) : (aevalAeval (X : A[X]) (C y) T.poly).eval x = aevalAeval x y T.poly := by
    have h1 := algHom_aevalAeval (((aeval x : A[X] →ₐ[A] A)).restrictScalars K) (X : A[X]) (C y)
      T.poly
    simpa using h1
  have hzero : aevalAeval (X : A[X]) (C y) T.poly = 0 := by
    refine eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective
      (f := fun j : ℕ ↦ α - (j + 1)) fun i j hij ↦ ?_).mono ?_)
    · simpa using hij
    · rintro _ ⟨j, rfl⟩
      exact (hx _).trans (hroot j)
  have h1 : aevalAeval (0 : K[X]) X T.poly = 0 := by
    refine (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] A)).mp ?_
    have h2 := algHom_aevalAeval (IsScalarTower.toAlgHom K K[X] A) (0 : K[X]) X T.poly
    rw [map_zero, IsScalarTower.coe_toAlgHom'] at h2
    rw [h2, ← hx 0, hzero, eval_zero]
  have h2 := algHom_aevalAeval (aeval (0 : K)) (0 : K[X]) X T.poly
  rw [h1, map_zero, aeval_X, coe_aevalAeval_eq_evalEval] at h2
  exact h2.symm

/-- Let $K$ be a field of characteristic zero. The function
$F(n, k) = 1 / (n^2 + k^2 + 1)$ of a natural number $n$ and an integer $k$, with values in $K$,
is hypergeometric in both variables, but it is not a proper hypergeometric term. The proof is
derived here. -/
theorem isBivariateHypergeometricTerm_and_not_isProper_inv_sq_add_sq_add_one :
    IsBivariateHypergeometricTerm
        (fun x : (Set.univ : Set (ℕ × ℤ)) ↦ ((x.val.1 : K) ^ 2 + (x.val.2 : K) ^ 2 + 1)⁻¹) ∧
      ¬ IsProperHypergeometricTerm
        (fun x : (Set.univ : Set (ℕ × ℤ)) ↦ ((x.val.1 : K) ^ 2 + (x.val.2 : K) ^ 2 + 1)⁻¹) := by
  have hne (P : K[X][Y]) (h : P.evalEval 0 0 ≠ 0) : P ≠ 0 := by
    rintro rfl
    exact h (evalEval_zero 0 0)
  refine ⟨⟨⟨C X ^ 2 + Y ^ 2 + 1, (C X + 1) ^ 2 + Y ^ 2 + 1, hne _ (by simp [evalEval_C]),
      fun n k h h' ↦ ?_⟩,
    ⟨C X ^ 2 + Y ^ 2 + 1, C X ^ 2 + (Y + 1) ^ 2 + 1, hne _ (by simp [evalEval_C]),
      fun n k h h' ↦ ?_⟩⟩, ?_⟩
  · have h1 := sq_add_sq_add_one_ne_zero (K := K) n k
    have h2 := sq_add_sq_add_one_ne_zero (K := K) (n + 1) k
    push_cast at h2
    simp [h1, h2, evalEval_C]
  · have h1 := sq_add_sq_add_one_ne_zero (K := K) n k
    have h2 := sq_add_sq_add_one_ne_zero (K := K) n (k + 1)
    push_cast at h2
    simp [h1, h2, evalEval_C]
  · rintro ⟨T, hT⟩
    have h0 := eval_poly_eq_zero T fun n k ↦
      ⟨(hT ⟨(n, k), trivial⟩).1, (hT ⟨(n, k), trivial⟩).2.symm⟩
    have h1 := (hT ⟨(0, 0), trivial⟩).2
    simp [ProperHypergeometricForm.eval, h0] at h1

end MetaMathlibExt
