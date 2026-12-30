/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Minpoly.Basic
public import MathlibExt.Dynamics.EventuallyPeriodicSequence
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Seq.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ContinuedFractions.CommonPrefix
import MathlibExt.NumberTheory.ContinuedFractions.CompleteQuotients

@[expose] public section

/-!
# Euler–Lagrange theorem on eventually periodic continued fractions

This file proves the Lagrange direction of the Euler–Lagrange characterization
of eventually periodic continued fractions: a real quadratic irrational has an
eventually periodic continued fraction
(`continuedFractionEventuallyPeriodic_of_isRealQuadraticIrrational`).

The canonical biconditional
(`continuedFractionEventuallyPeriodic_iff_isRealQuadraticIrrational`) and the
Euler direction
(`isRealQuadraticIrrational_of_continuedFractionEventuallyPeriodic`) are proved
in `MathlibExt.NumberTheory.ContinuedFractions.EulerPeriodic`.

For integers `P`, `Q` and `D` with `0 < D` not a perfect square and `0 < Q`, the file also proves
that the simple continued fraction of the conjugate `(P - √D) / Q` is not purely periodic
(`conjugate_continuedFraction_not_purelyPeriodic`), reusing the complete quotients `cq x n`
(written `ξ n` in the docstrings below), the convergents `cfP` and `cfQ`
and the Möbius identity `cfMobius` of the Lagrange proof. The module
`MathlibExt.NumberTheory.ExtendedContinuantConjugateContinuedFractionNotPurelyPeriodic`
re-exports it.

## Sources

* Amrik Singh Nimbran and Paul Levrie, "Patterns in Continued Fractions of
  Square Roots," Journal of Integer Sequences 26 (2023),
  <https://cs.uwaterloo.ca/journals/JIS/VOL26/Nimbran/nimbran14.tex>.
* The eventual-periodicity definition is lines 130–134; exact newline-terminated
  raw span SHA-256:
  `6d3b24948521d4d3fa03d6e17261c9442aa6cdf875126db573c9575a66623a7e`.
* The Euler–Lagrange statement is line 136; exact newline-terminated raw span
  SHA-256:
  `5be80578f3e620afa4d20050b29627a4c251e6ff852720806a9a42a0ff884b42`.
* Complete source file SHA-256:
  `08f38fd112c2dedb3802fe71799b670f6d2dbf5f49a89afdc0828156b8f56180`.
* Archive: `lagrange_periodic_cf_release_v2_D119163759`.
* Dixon J. Jones, *Extended Continuants and Bi-infinite Periodic Continued Fractions*,
  INTEGERS 26 (2026), Article A73, Lemma 3 (the conjugate continued fraction).
-/

namespace MetaMathlibExt

open MetaMathlibExt.CompleteQuotients

section
/-- **Eventually periodic continued fractions.** Let $x$ be a real number with regular continued
fraction $[a_0; a_1, a_2, \dots]$. The continued fraction of $x$ is eventually periodic if it does
not terminate and its sequence of partial denominators $(a_n)_{n \ge 1}$, which omits the head
coefficient $a_0$, is eventually periodic: there are natural numbers $p > 0$ and $n_0 \ge 1$ such
that $a_{n+p} = a_n$ for every $n \ge n_0$.

Source: Nimbran–Levrie lines 130–134. -/
def ContinuedFractionEventuallyPeriodic (x : ℝ) : Prop :=
  ¬ (GenContFract.of x).Terminates ∧
    IsEventuallyPeriodic (fun n => (GenContFract.of x).partDens.get? n)

/-- **Real quadratic irrationals.** A real number $x$ is a real quadratic irrational if it is
integral (equivalently, algebraic) over $\mathbb{Q}$ and its minimal polynomial over $\mathbb{Q}$
has degree $2$.

Degree two over $\mathbb{Q}$ captures real quadratic irrationality: such $x$ is exactly an
irrational root of a quadratic polynomial with rational coefficients.

Source: Nimbran–Levrie line 136 (Euler–Lagrange statement). -/
def IsRealQuadraticIrrational (x : ℝ) : Prop :=
  IsIntegral ℚ x ∧ (minpoly ℚ x).natDegree = 2

private theorem cq_zero (x : ℝ) : cq x 0 = x := rfl

private theorem cq_succ (x : ℝ) (n : ℕ) : cq x (n + 1) = (Int.fract (cq x n))⁻¹ :=
  Function.iterate_succ_apply' _ n x

/-- For irrational `x`, consecutive complete quotients satisfy
`ξ (n+1) ξ n = ξ (n+1) ⌊ξ n⌋ + 1`. -/
private theorem cq_succ_mul (x : ℝ) (hx : Irrational x) (n : ℕ) :
    cq x (n + 1) * cq x n = cq x (n + 1) * ⌊cq x n⌋ + 1 := by
  have h : cq x (n + 1) * Int.fract (cq x n) = 1 := by
    rw [cq_succ, inv_mul_cancel₀ (fract_cq_ne_zero hx n)]
  rw [← Int.self_sub_floor] at h
  linear_combination h

/-- An integer linear form `r y + s` that vanishes at an irrational `y` has `r = 0` and `s = 0`. -/
private theorem int_linear_eq_zero {y : ℝ} (hy : Irrational y) {r s : ℤ}
    (h : (r : ℝ) * y + s = 0) : r = 0 ∧ s = 0 := by
  have hr : r = 0 := by
    by_contra hr
    apply hy.ne_rational (-s) r
    rw [eq_div_iff (Int.cast_ne_zero.mpr hr)]
    push_cast
    linear_combination h
  refine ⟨hr, ?_⟩
  rw [hr, Int.cast_zero, zero_mul, zero_add] at h
  exact_mod_cast h

/-- Numerator convergents: `P 0 = 1`, `P 1 = ⌊x⌋`, `P (n+2) = ⌊ξ (n+1)⌋ P (n+1) + P n`. -/
private noncomputable def cfP (x : ℝ) : ℕ → ℤ
  | 0 => 1
  | 1 => ⌊x⌋
  | (n + 2) => ⌊cq x (n + 1)⌋ * cfP x (n + 1) + cfP x n

/-- Denominator convergents: `Q 0 = 0`, `Q 1 = 1`, `Q (n+2) = ⌊ξ (n+1)⌋ Q (n+1) + Q n`. -/
private noncomputable def cfQ (x : ℝ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => ⌊cq x (n + 1)⌋ * cfQ x (n + 1) + cfQ x n

private theorem cfP_zero (x : ℝ) : cfP x 0 = 1 := rfl

private theorem cfP_one (x : ℝ) : cfP x 1 = ⌊x⌋ := rfl

private theorem cfP_add_two (x : ℝ) (n : ℕ) : cfP x (n + 2)
    = ⌊cq x (n + 1)⌋ * cfP x (n + 1) + cfP x n := rfl

private theorem cfQ_zero (x : ℝ) : cfQ x 0 = 0 := rfl

private theorem cfQ_one (x : ℝ) : cfQ x 1 = 1 := rfl

private theorem cfQ_add_two (x : ℝ) (n : ℕ) : cfQ x (n + 2)
    = ⌊cq x (n + 1)⌋ * cfQ x (n + 1) + cfQ x n := rfl

/-- The convergent determinant is `±1`. -/
private theorem cfDet (x : ℝ) (n : ℕ) :
    cfP x (n + 1) * cfQ x n - cfP x n * cfQ x (n + 1) = (-1) ^ (n + 1) := by
  induction n with
  | zero =>
    change cfP x 1 * cfQ x 0 - cfP x 0 * cfQ x 1 = (-1) ^ (0 + 1)
    rw [cfP_one, cfP_zero, cfQ_one, cfQ_zero]
    norm_num
  | succ n ih =>
    have e : n + 1 + 1 = n + 2 := by omega
    rw [e, cfP_add_two x n, cfQ_add_two x n]
    linear_combination -ih

/-- For irrational `x`, denominators are nonnegative and at least one from index one on. -/
private theorem cfQ_nonneg_pos (x : ℝ) (hx : Irrational x) (n : ℕ) :
    0 ≤ cfQ x n ∧ 1 ≤ cfQ x (n + 1) := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨zero_le_one.trans h2, ?_⟩
    rw [cfQ_add_two x n]
    have hmul := one_le_mul_of_one_le_of_one_le (one_le_floor_cq hx (Nat.le_add_left 1 n)) h2
    linarith

/-- The Möbius identity `x = (P (n+1) ξ (n+1) + P n) / (Q (n+1) ξ (n+1) + Q n)` for irrational `x`,
with the denominator cleared. -/
private theorem cfMobius (x : ℝ) (hx : Irrational x) (n : ℕ) :
    x * ((cfQ x (n + 1) : ℝ) * cq x (n + 1) + (cfQ x n : ℝ))
      = (cfP x (n + 1) : ℝ) * cq x (n + 1) + (cfP x n : ℝ) := by
  induction n with
  | zero =>
    have h := cq_succ_mul x hx 0
    rw [cq_zero] at h
    rw [Nat.zero_add] at h ⊢
    rw [cfP_one, cfP_zero, cfQ_one, cfQ_zero]
    push_cast
    linear_combination h
  | succ n ih =>
    rw [cfP_add_two x n, cfQ_add_two x n]
    push_cast
    linear_combination cq x (n + 2) * ih
      + ((cfP x (n + 1) : ℝ) - x * (cfQ x (n + 1) : ℝ)) * cq_succ_mul x hx (n + 1)

/-- For irrational `x`, the denominator `Q (n+1) ξ (n+1) + Q n` of the Möbius identity is at least
`Q (n+1)`. -/
private theorem cfQ_le_cfDen (x : ℝ) (hx : Irrational x) (n : ℕ) :
    (cfQ x (n + 1) : ℝ) ≤ (cfQ x (n + 1) : ℝ) * cq x (n + 1) + (cfQ x n : ℝ) := by
  obtain ⟨hQ0, hQ1⟩ := cfQ_nonneg_pos x hx n
  have hQ1R : (0 : ℝ) ≤ (cfQ x (n + 1) : ℝ) := by exact_mod_cast zero_le_one.trans hQ1
  have hQ0R : (0 : ℝ) ≤ (cfQ x n : ℝ) := by exact_mod_cast hQ0
  have h := le_mul_of_one_le_right hQ1R (one_lt_cq hx (Nat.le_add_left 1 n)).le
  linarith

/-- Approximation quality for irrational `x`: `|Q (n+1) x - P (n+1)| Q (n+1) ≤ 1`. -/
private theorem cfApprox (x : ℝ) (hx : Irrational x) (n : ℕ) :
    |(cfQ x (n + 1) : ℝ) * x - (cfP x (n + 1) : ℝ)| * (cfQ x (n + 1) : ℝ) ≤ 1 := by
  have hle := cfQ_le_cfDen x hx n
  have hQ : (1 : ℝ) ≤ (cfQ x (n + 1) : ℝ) := by exact_mod_cast (cfQ_nonneg_pos x hx n).2
  have hdet : (cfP x (n + 1) : ℝ) * (cfQ x n : ℝ)
      - (cfP x n : ℝ) * (cfQ x (n + 1) : ℝ) = (-1) ^ (n + 1) := by exact_mod_cast cfDet x n
  have heq : ((cfQ x (n + 1) : ℝ) * x - (cfP x (n + 1) : ℝ))
      * ((cfQ x (n + 1) : ℝ) * cq x (n + 1) + (cfQ x n : ℝ)) = -(-1) ^ (n + 1) := by
    linear_combination (cfQ x (n + 1) : ℝ) * cfMobius x hx n - hdet
  apply (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans
  rw [← abs_of_pos (zero_lt_one.trans_le (hQ.trans hle)), ← abs_mul, heq, abs_neg,
    abs_neg_one_pow]

/-- Leading coefficient of the auxiliary quadratic at level `n`. -/
private noncomputable def triA (a b c : ℤ) (x : ℝ) (n : ℕ) : ℤ :=
  a * cfP x (n + 1) ^ 2 + b * cfP x (n + 1) * cfQ x (n + 1) + c * cfQ x (n + 1) ^ 2

/-- Constant coefficient of the auxiliary quadratic at level `n`. -/
private noncomputable def triC (a b c : ℤ) (x : ℝ) (n : ℕ) : ℤ :=
  a * cfP x n ^ 2 + b * cfP x n * cfQ x n + c * cfQ x n ^ 2

/-- Middle coefficient of the auxiliary quadratic at level `n`. -/
private noncomputable def triB (a b c : ℤ) (x : ℝ) (n : ℕ) : ℤ :=
  2 * a * cfP x (n + 1) * cfP x n
    + b * (cfP x (n + 1) * cfQ x n + cfP x n * cfQ x (n + 1))
    + 2 * c * cfQ x (n + 1) * cfQ x n

private theorem triC_succ (a b c : ℤ) (x : ℝ) (n : ℕ) :
    triC a b c x (n + 1) = triA a b c x n := rfl

/-- For irrational `x` with `a x² + b x + c = 0`, each complete quotient past the head is a
root of its auxiliary integer quadratic. -/
private theorem tri_root (x : ℝ) (hx : Irrational x) (a b c : ℤ) (n : ℕ)
    (hquad : (a : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) = 0) :
    ((triA a b c x n : ℤ) : ℝ) * (cq x (n + 1)) ^ 2
      + ((triB a b c x n : ℤ) : ℝ) * (cq x (n + 1))
      + ((triC a b c x n : ℤ) : ℝ) = 0 := by
  simp only [triA, triB, triC]
  push_cast
  have hmob := cfMobius x hx n
  generalize (cfP x (n + 1) : ℝ) = p, (cfQ x (n + 1) : ℝ) = q, (cfP x n : ℝ) = p',
    (cfQ x n : ℝ) = q', cq x (n + 1) = y at *
  linear_combination (q * y + q') ^ 2 * hquad
    - (a * (p * y + p' + x * (q * y + q')) + b * (q * y + q')) * hmob

/-- Discriminant invariance: `B² - 4AC` equals `b² - 4ac`. -/
private theorem triDisc (a b c : ℤ) (x : ℝ) (n : ℕ) :
    (triB a b c x n) ^ 2 - 4 * (triA a b c x n) * (triC a b c x n) = b ^ 2 - 4 * a * c := by
  have hdet : (cfP x (n + 1) * cfQ x n - cfP x n * cfQ x (n + 1)) ^ 2 = 1 := by
    rw [cfDet, ← pow_mul]
    exact Even.neg_one_pow ⟨n + 1, by ring⟩
  simp only [triA, triB, triC]
  linear_combination (b ^ 2 - 4 * a * c) * hdet

/-- The leading coefficient never vanishes when `x` is irrational, `a ≠ 0` and
`a x² + b x + c = 0`: otherwise the discriminant would be zero and `x` rational. -/
private theorem triA_ne (x : ℝ) (hx : Irrational x) (a b c : ℤ) (n : ℕ) (ha : a ≠ 0)
    (hquad : (a : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) = 0) :
    triA a b c x n ≠ 0 := by
  intro hA
  have hroot := tri_root x hx a b c n hquad
  rw [hA, Int.cast_zero, zero_mul, zero_add] at hroot
  have hdisc := triDisc a b c x n
  rw [hA, (int_linear_eq_zero (irrational_cq hx (n + 1)) hroot).1] at hdisc
  have hdiscR : (b : ℝ) ^ 2 - 4 * a * c = 0 := by
    have h : b ^ 2 - 4 * a * c = 0 := by linear_combination -hdisc
    exact_mod_cast h
  have hlin : ((2 * a : ℤ) : ℝ) * x + (b : ℝ) = 0 := by
    apply pow_eq_zero_iff two_ne_zero |>.mp
    push_cast
    linear_combination 4 * (a : ℝ) * hquad + hdiscR
  have := (int_linear_eq_zero hx hlin).1
  omega

/-- Uniform real bound on the leading coefficients, for irrational `x` with
`a x² + b x + c = 0`. -/
private theorem triA_real_le (x : ℝ) (hx : Irrational x) (a b c : ℤ)
    (hquad : (a : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) = 0) (n : ℕ) :
    |((triA a b c x n : ℤ) : ℝ)|
      ≤ |(a : ℝ)| + |2 * (a : ℝ) * x + (b : ℝ)| := by
  have hFQ := cfApprox x hx n
  have hQ : (1 : ℝ) ≤ (cfQ x (n + 1) : ℝ) := by exact_mod_cast (cfQ_nonneg_pos x hx n).2
  set Q : ℝ := (cfQ x (n + 1) : ℝ) with hQdef
  set F : ℝ := Q * x - (cfP x (n + 1) : ℝ) with hF
  have hF1 : |F| ≤ 1 := (le_mul_of_one_le_right (abs_nonneg F) hQ).trans hFQ
  have hform : ((triA a b c x n : ℤ) : ℝ)
      = (a : ℝ) * F ^ 2 - F * Q * (2 * (a : ℝ) * x + (b : ℝ)) := by
    simp only [triA]
    push_cast
    rw [← hQdef, hF]
    linear_combination Q ^ 2 * hquad
  rw [hform]
  apply (abs_sub _ _).trans (add_le_add _ _)
  · rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hF1)
  · rw [abs_mul, abs_mul, abs_of_nonneg (zero_le_one.trans hQ)]
    exact mul_le_of_le_one_left (abs_nonneg _) hFQ

/-- For irrational `x` with `a x² + b x + c = 0`, all auxiliary coefficients share one bound. -/
private theorem tri_bound (x : ℝ) (hx : Irrational x) (a b c : ℤ)
    (hquad : (a : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) = 0) :
    ∃ N : ℤ, ∀ n : ℕ, |triA a b c x n| ≤ N ∧ |triB a b c x n| ≤ N ∧ |triC a b c x n| ≤ N := by
  obtain ⟨M, hM⟩ := exists_nat_ge (|(a : ℝ)| + |2 * (a : ℝ) * x + (b : ℝ)|)
  have hA (n : ℕ) : |triA a b c x n| ≤ M := by
    exact_mod_cast (triA_real_le x hx a b c hquad n).trans hM
  have hC (n : ℕ) : |triC a b c x n| ≤ M := by
    cases n with
    | zero =>
      have hC0 : triC a b c x 0 = a := by simp [triC, cfP_zero, cfQ_zero]
      rw [hC0]
      exact_mod_cast (le_add_of_nonneg_right (abs_nonneg _)).trans hM
    | succ n => exact hA n
  have hD := abs_nonneg (b ^ 2 - 4 * a * c)
  have hMM : (0 : ℤ) ≤ M * M := by positivity
  refine ⟨|b ^ 2 - 4 * a * c| + 4 * (M * M) + M, fun n =>
    ⟨by linarith [hA n], ?_, by linarith [hC n]⟩⟩
  have hAC : triA a b c x n * triC a b c x n ≤ M * M :=
    (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
      mul_le_mul (hA n) (hC n) (abs_nonneg _) (Int.natCast_nonneg M)
  have hB : |triB a b c x n| ≤ triB a b c x n ^ 2 := by
    rw [← sq_abs]
    exact Int.le_self_sq _
  linarith [triDisc a b c x n, le_abs_self (b ^ 2 - 4 * a * c), Int.natCast_nonneg M]

/-- For `x` integral over `ℚ` with minimal polynomial of degree two, clearing denominators in that
polynomial gives an integer quadratic relation for `x`. -/
private theorem quad_int_of_minpoly (x : ℝ) (hint : IsIntegral ℚ x)
    (hdeg : (minpoly ℚ x).natDegree = 2) :
    ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) = 0 := by
  have hlead := (minpoly.monic hint).coeff_natDegree
  have hroot := minpoly.aeval ℚ x
  rw [hdeg] at hlead
  rw [Polynomial.aeval_eq_sum_range, hdeg] at hroot
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hlead, Algebra.smul_def,
    eq_ratCast] at hroot
  set B := (minpoly ℚ x).coeff 1
  set C := (minpoly ℚ x).coeff 0
  have hB : (B : ℝ) * B.den = B.num := by exact_mod_cast Rat.mul_den_eq_num B
  have hC : (C : ℝ) * C.den = C.num := by exact_mod_cast Rat.mul_den_eq_num C
  refine ⟨B.den * C.den, B.num * C.den, C.num * B.den,
    mul_ne_zero (Int.natCast_ne_zero.mpr B.den_nz) (Int.natCast_ne_zero.mpr C.den_nz), ?_⟩
  push_cast at hroot ⊢
  linear_combination (B.den : ℝ) * C.den * hroot - (C.den : ℝ) * x * hB - (B.den : ℝ) * hC

/-- For irrational `x` with `a x² + b x + c = 0` and `a ≠ 0`, the complete quotients past the head
take finitely many values: they are roots of integer quadratics with bounded coefficients. -/
private theorem cq_range_finite (x : ℝ) (hx : Irrational x) (a b c : ℤ) (ha : a ≠ 0)
    (hquad : (a : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) = 0) :
    (Set.range (fun n => cq x (n + 1))).Finite := by
  classical
  obtain ⟨N, hN⟩ := tri_bound x hx a b c hquad
  refine (Polynomial.bUnion_roots_finite (Int.castRingHom ℝ) 2
    (Set.finite_Icc (-N) N)).subset ?_
  rintro _ ⟨n, rfl⟩
  obtain ⟨hA, hB, hC⟩ := hN n
  have hA0 := triA_ne x hx a b c n ha hquad
  set p : Polynomial ℤ := Polynomial.C (triA a b c x n) * Polynomial.X ^ 2
    + Polynomial.C (triB a b c x n) * Polynomial.X + Polynomial.C (triC a b c x n) with hp
  have hcoeff (i : ℕ) : p.coeff i = triA a b c x n * (if i = 2 then 1 else 0)
      + triB a b c x n * (if 1 = i then 1 else 0) + if i = 0 then triC a b c x n else 0 := by
    simp only [hp, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
  have hp0 : p.map (Int.castRingHom ℝ) ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff (RingHom.injective_int _)]
    exact fun h => hA0 (by simpa [hcoeff] using congrArg (fun q => q.coeff 2) h)
  simp only [Set.mem_iUnion]
  refine ⟨p, ⟨Polynomial.natDegree_quadratic_le, fun i => ?_⟩, ?_⟩
  · rw [Set.mem_Icc, ← abs_le]
    match i with
    | 0 => simpa [hcoeff] using hC
    | 1 => simpa [hcoeff] using hB
    | 2 => simpa [hcoeff] using hA
    | i + 3 => simpa [hcoeff] using (abs_nonneg _).trans hA
  · rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0]
    simpa [hp] using tri_root x hx a b c n hquad

/-- For irrational `x` with `a x² + b x + c = 0` and `a ≠ 0`, the tail complete quotients form an
eventually periodic sequence. -/
private theorem cq_eventually_periodic (x : ℝ) (hx : Irrational x) (a b c : ℤ) (ha : a ≠ 0)
    (hquad : (a : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) = 0) :
    IsEventuallyPeriodic (fun n => cq x (n + 1)) := by
  have hmaps : Set.MapsTo (fun y : ℝ => (Int.fract y)⁻¹) (Set.range (fun n => cq x (n + 1)))
      (Set.range (fun n => cq x (n + 1))) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, cq_succ x (n + 1)⟩
  have := (cq_range_finite x hx a b c ha hquad).to_subtype
  obtain ⟨p, n₀, hp, hper⟩ := IsEventuallyPeriodic.of_finite_orbit hmaps.restrict
    (fun n : ℕ => ⟨cq x (n + 1), n, rfl⟩) (fun n => Subtype.ext (cq_succ x (n + 1)))
  exact ⟨p, n₀, hp, fun n hn => congrArg Subtype.val (hper n hn)⟩

/-- The computation stream of an irrational lists its complete quotients. -/
private theorem stream_eq_cq (x : ℝ) (hx : Irrational x) (n : ℕ) :
    GenContFract.IntFractPair.stream x n
      = some ⟨⌊cq x n⌋, Int.fract (cq x n)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [GenContFract.IntFractPair.stream_succ_of_some ih (fract_cq_ne_zero hx n), cq_succ]
    rfl

/-- Partial denominators of an irrational are shifted complete-quotient floors. -/
private theorem partDens_eq (v : ℝ) (hv : Irrational v) (i : ℕ) :
    (GenContFract.of v).partDens.get? i = some (((⌊cq v (i + 1)⌋ : ℤ) : ℝ)) := by
  have hs := stream_eq_cq v hv (i + 1)
  have hg := GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream hs
  change (Stream'.Seq.map GenContFract.Pair.b (GenContFract.of v).s).get? i = _
  rw [Stream'.Seq.map_get?, hg]
  rfl

/-- **Lagrange's theorem on periodic continued fractions.** If a real number $x$ is a real
quadratic irrational, then the continued fraction of $x$ is eventually periodic.
-/
theorem continuedFractionEventuallyPeriodic_of_isRealQuadraticIrrational
    (x : ℝ) (h : IsRealQuadraticIrrational x) :
    ContinuedFractionEventuallyPeriodic x := by
  obtain ⟨hint, hdeg⟩ := h
  have hirr : Irrational x := (minpoly.two_le_natDegree_iff hint).mp hdeg.ge
  obtain ⟨a, b, c, ha, heq⟩ := quad_int_of_minpoly x hint hdeg
  obtain ⟨p, n₀, hp, hper⟩ := cq_eventually_periodic x hirr a b c ha heq
  refine ⟨?_, p, n₀, hp, fun n hn => ?_⟩
  · rw [GenContFract.terminates_iff_rat]
    exact fun ⟨q, hq⟩ => hirr ⟨q, hq.symm⟩
  · have hn' : cq x (n + p + 1) = cq x (n + 1) := hper n hn
    simp only [partDens_eq x hirr, hn']

/-- For irrational `x` with `1 ≤ ⌊x⌋`, numerators are at least one. -/
private theorem cfP_ge_one (x : ℝ) (hx : Irrational x) (h0 : 1 ≤ ⌊x⌋) (n : ℕ) :
    1 ≤ cfP x n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [cfP_zero]
  | one => rw [cfP_one]; exact h0
  | more n ih1 ih2 =>
    rw [cfP_add_two]
    have ha := one_le_floor_cq hx (Nat.le_add_left 1 n)
    have hmul := one_le_mul_of_one_le_of_one_le ha ih2
    linarith [hmul, ih1]

/-- If the integer parts in the computation stream of an irrational `x` have period `s`, then so do
its complete-quotient floors. -/
private theorem floor_periodic (x : ℝ) (hx : Irrational x) (s : ℕ)
    (hper : ∀ n : ℕ, (GenContFract.IntFractPair.stream x (n + s)).map (·.b)
      = (GenContFract.IntFractPair.stream x n).map (·.b)) (n : ℕ) :
    ⌊cq x (n + s)⌋ = ⌊cq x n⌋ := by
  have h := hper n
  rw [stream_eq_cq x hx (n + s), stream_eq_cq x hx n] at h
  simpa using h

/-- For integers `0 < D` not a perfect square and `0 < Q`, the conjugate `(P - √D) / Q` is
irrational. -/
private theorem irr_conj (P Q D : ℤ) (hD : 0 < D) (hsq : ¬ IsSquare D) (hQ : 0 < Q) :
    Irrational (((P : ℝ) - √(D : ℝ)) / Q) :=
  (((irrational_sqrt_intCast_iff_of_nonneg hD.le).mpr hsq).intCast_sub P).div_intCast hQ.ne'

/-- If the integer parts in the computation stream of an irrational `x` have period `s`, then the
complete quotient `ξ s` equals `x`: the two have the same continued fraction. -/
private theorem cq_eq_self_of_periodic (x : ℝ) (hx : Irrational x) (s : ℕ)
    (hper : ∀ n : ℕ, (GenContFract.IntFractPair.stream x (n + s)).map (·.b)
      = (GenContFract.IntFractPair.stream x n).map (·.b)) : cq x s = x := by
  have hfloor := floor_periodic x hx s hper
  have hshift (m : ℕ) : cq (cq x s) m = cq x (m + s) :=
    (Function.iterate_add_apply _ m s x).symm
  have h0 : (GenContFract.of x).h = (GenContFract.of (cq x s)).h := by
    rw [GenContFract.of_h_eq_floor, GenContFract.of_h_eq_floor]
    have h := hfloor 0
    rw [Nat.zero_add, cq_zero] at h
    rw [h]
  have hle (k : ℕ) : |x - cq x s| ≤ (2 : ℝ) ^ (1 - (k : ℤ)) :=
    abs_sub_le_of_contFrac_prefix_eq x (cq x s) k h0 fun i _ => by
      rw [partDens_eq x hx i, partDens_eq _ (irrational_cq hx s) i, hshift, hfloor]
  by_contra hne
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (half_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne)))) (one_half_lt_one (α := ℝ))
  have h := hle k
  rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast, div_eq_mul_one_div, ← one_div_pow] at h
  linarith

/-- **The conjugate continued fraction is not purely periodic.** Let $P$, $Q$ and $D$ be integers
with $D > 0$ not a perfect square and $Q > 0$, and let $\bar\alpha = (P - \sqrt{D})/Q$. Then the
simple continued fraction $[a_0; a_1, a_2, \dots]$ of $\bar\alpha$, which is infinite because
$\bar\alpha$ is irrational, is not purely periodic: there is no integer $s \ge 1$ with
$a_{n+s} = a_n$ for all $n \ge 0$. Here $a_0 = \lfloor \bar\alpha \rfloor$ is included.

Source: Dixon J. Jones, *Extended Continuants and Bi-infinite Periodic Continued Fractions*,
INTEGERS 26 (2026), Article A73, Lemma 3. -/
public theorem conjugate_continuedFraction_not_purelyPeriodic (P Q D : ℤ) (hD : 0 < D)
    (hsq : ¬ IsSquare D) (hQ : 0 < Q) :
    ¬ ∃ s : ℕ, 0 < s ∧ ∀ n : ℕ,
      (GenContFract.IntFractPair.stream (((P : ℝ) - √(D : ℝ)) / Q) (n + s)).map (·.b) =
        (GenContFract.IntFractPair.stream (((P : ℝ) - √(D : ℝ)) / Q) n).map (·.b) := by
  set x : ℝ := ((P : ℝ) - √(D : ℝ)) / Q with hx_def
  clear_value x
  have hirr : Irrational x := by
    rw [hx_def]
    exact irr_conj P Q D hD hsq hQ
  rintro ⟨s, hs, hper⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hs)
  have hX : cq x (t + 1) = x := cq_eq_self_of_periodic x hirr (t + 1) hper
  have hfloor1 : 1 ≤ ⌊x⌋ := by
    simpa only [hX] using one_le_floor_cq hirr (Nat.le_add_left 1 t)
  have h1lt : 1 < x := by simpa only [hX] using one_lt_cq hirr (Nat.le_add_left 1 t)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hQx : (Q : ℝ) * x = (P : ℝ) - √(D : ℝ) := by
    rw [hx_def, mul_div_cancel₀ _ hQpos.ne']
  have hPgt : √(D : ℝ) < (P : ℝ) := by
    linarith [mul_pos hQpos (zero_lt_one.trans h1lt)]
  have hPsq : D < P ^ 2 := by
    exact_mod_cast (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hPgt)).mp hPgt
  have hmob := cfMobius x hirr t
  rw [hX] at hmob
  have hCpos : 0 < cfQ x (t + 1) := zero_lt_one.trans_le (cfQ_nonneg_pos x hirr t).2
  have hBpos : 0 < cfP x t := zero_lt_one.trans_le (cfP_ge_one x hirr hfloor1 t)
  have hi : ((Q : ℝ) * x - (P : ℝ)) ^ 2 = (D : ℝ) := by
    have h : √(D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast hD.le)
    rw [hQx]
    linear_combination h
  have hlin : ((cfQ x (t + 1) * (-(2 * P * Q)) - Q ^ 2 * (cfQ x t - cfP x (t + 1)) : ℤ) : ℝ)
        * x
      + ((cfQ x (t + 1) * (P ^ 2 - D) + Q ^ 2 * cfP x t : ℤ) : ℝ) = 0 := by
    push_cast
    linear_combination (cfQ x (t + 1) : ℝ) * hi - (Q : ℝ) ^ 2 * hmob
  have hM := (int_linear_eq_zero hirr hlin).2
  linarith [mul_pos hCpos (sub_pos.mpr hPsq), mul_pos (pow_pos hQ 2) hBpos]


end
end MetaMathlibExt
