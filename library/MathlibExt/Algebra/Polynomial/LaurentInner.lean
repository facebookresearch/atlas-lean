/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# Inner factors of Laurent polynomials

`LaurentInner.H1` excludes nontrivial decompositions. `LaurentInner.H2` requires a particular
one and restricts every right factor. `LaurentInner.rules` tests these conditions using the
degrees of reduced polynomials and equalities with denominators cleared.
-/

@[expose] public noncomputable section

namespace LaurentInner

open RatFunc
open scoped Polynomial IntermediateField

variable {K : Type*} [Field K]

local notation "embed" => LaurentPolynomial.eval₂ (RatFunc.C (K := K))
  (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

/-- The rational function `f` is the composite of `p` with `q`, both of degree greater than
one. The degree of `r` is the natural rank of `K(X)` over `K(r)`, zero for constants and
the maximum of the two reduced polynomial degrees by `RatFunc.finrank_eq_max_natDegree`.
`RatFunc.eval` substitutes into the reduced fraction, with division by zero defined as zero. -/
def splitsAs (f p q : RatFunc K) : Prop :=
  1 < Module.finrank K⟮p⟯ (RatFunc K) ∧ 1 < Module.finrank K⟮q⟯ (RatFunc K) ∧
    f = RatFunc.eval RatFunc.C q p

/-- Exclusion from every subfield generated over `K` by a power of `X` of exponent at
least two. -/
def avoids (f : RatFunc K) : Prop := ∀ m : ℕ, 1 < m → f ∉ K⟮(X : RatFunc K) ^ m⟯

/-- The two Laurent terms $aX+bX^{-1}$, with both coefficients nonzero. -/
def pair (a b : Kˣ) : RatFunc K := C (a : K) * X + C (b : K) * X⁻¹

/-- A fractional-linear image of `pair a b` with nonzero determinant. The denominator is
nonzero for all coefficients allowed here. -/
def shape (q : RatFunc K) : Prop :=
  ∃ a b : Kˣ, ∃ A B c D : K, A * D - B * c ≠ 0 ∧
    q = (C A * pair a b + C B) / (C c * pair a b + C D)

private lemma shape_denominator (a b : Kˣ) (A B c D : K) (det : A * D - B * c ≠ 0) :
    C c * pair a b + C D ≠ 0 := by
  by_cases hc : c = 0
  · subst c
    have hd : D ≠ 0 := by intro h; simp [h] at det
    simp [hd]
  have hp : Polynomial.C c * (Polynomial.C (a : K) * Polynomial.X * Polynomial.X +
      Polynomial.C (b : K)) + Polynomial.C D * Polynomial.X ≠ 0 := by
    intro he
    have h₀ := congrArg Polynomial.constantCoeff he
    simp [hc] at h₀
  intro he
  apply RatFunc.algebraMap_ne_zero hp
  have hz : (C c * pair a b + C D) * X = 0 := by rw [he, zero_mul]
  rw [add_mul, mul_assoc, pair, add_mul, mul_assoc, mul_assoc,
    inv_mul_cancel₀ RatFunc.X_ne_zero, mul_one] at hz
  simpa only [map_add, map_mul, algebraMap_C, algebraMap_X, mul_assoc] using hz

private lemma shape_iff (q : RatFunc K) :
    shape q ↔ ∃ a b : Kˣ, ∃ A B c D : K, A * D - B * c ≠ 0 ∧
      C c * pair a b + C D ≠ 0 ∧ q * (C c * pair a b + C D) = C A * pair a b + C B := by
  constructor
  · rintro ⟨a, b, A, B, c, D, det, he⟩
    have hn := shape_denominator a b A B c D det
    exact ⟨a, b, A, B, c, D, det, hn, (eq_div_iff hn).mp he⟩
  · rintro ⟨a, b, A, B, c, D, det, hn, he⟩
    exact ⟨a, b, A, B, c, D, det, (eq_div_iff hn).mpr he⟩

private lemma splitsAs_iff (f p q : RatFunc K) :
    splitsAs f p q ↔ 1 < max p.num.natDegree p.denom.natDegree ∧
      1 < max q.num.natDegree q.denom.natDegree ∧ Polynomial.aeval q p.denom ≠ 0 ∧
      f * Polynomial.aeval q p.denom = Polynomial.aeval q p.num := by
  rw [splitsAs, RatFunc.finrank_eq_max_natDegree, RatFunc.finrank_eq_max_natDegree]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hq
  have hn : ¬ ∃ k, q = C k := by
    rintro ⟨k, rfl⟩
    simp at hq
  have hd := RatFunc.map_denom_ne_zero (Polynomial.aeval q)
    (transcendental_iff_injective.mp (RatFunc.transcendental_of_ne_C q hn)) p
  change f = Polynomial.aeval q p.num / Polynomial.aeval q p.denom ↔ _
  rw [eq_div_iff hd, and_iff_right hd]

/-- **Condition (H1).** Over an algebraically closed field of characteristic zero, regard
the Laurent polynomial `h` as a rational function of `X`. It must lie outside every
$K(X^m)$ for $m>1$ and admit no decomposition $p(q(X))$ with both reduced degrees greater
than one. The formula is defined also on constant inputs.

Source: [C. Fuchs and U. Zannier, *Composite rational functions expressible with few terms*
(notation, pp. 176–177; §3, (H1), p. 186)][fuchs2012composite] (not read; unverified). -/
def H1 [_alg : IsAlgClosed K] [_char : CharZero K] (h : LaurentPolynomial K) : Prop :=
  avoids (embed h) ∧ ¬ ∃ p q, splitsAs (embed h) p q

/-- **Condition (H2).** Over an algebraically closed field of characteristic zero, the
Laurent polynomial `h` lies outside $K(X^m)$ for every $m>1$. It has a nontrivial
decomposition $H(X+η/X)$ with $η$ nonzero. In every nontrivial decomposition $p(q(X))$,
the right factor `q` must be a fractional-linear image of $aX+b/X$ with $a,b$ nonzero and
determinant nonzero. Nontrivial means both factors have reduced degree greater than one.

Source: [C. Fuchs and U. Zannier, *Composite rational functions expressible with few terms*
(notation, pp. 176–177; §3, (H2), p. 186)][fuchs2012composite] (not read; unverified). -/
def H2 [_alg : IsAlgClosed K] [_char : CharZero K] (h : LaurentPolynomial K) : Prop :=
  avoids (embed h) ∧ (∃ H, ∃ η : Kˣ, splitsAs (embed h) H (pair 1 η)) ∧
    ∀ p q, splitsAs (embed h) p q → shape q

/-- **Tests for the two Laurent inner-factor conditions.** For a nonconstant Laurent
polynomial over an algebraically closed field of characteristic zero, both conditions
exclude membership in each $K(X^m)$ with $m>1$. Condition (H1) forbids any nontrivial
split. Condition (H2) requires one with inner function $X+η/X$ for nonzero $η$ and demands
the fractional-linear form in $aX+b/X$ with $ab$ and determinant nonzero for every inner
factor of a nontrivial split. The conditions cannot both hold.

The tests below are derived here. They require the maximum of the reduced numerator and
denominator degrees to exceed one for each factor, using `RatFunc.finrank_eq_max_natDegree`.
They explicitly require both kinds of evaluated denominators to be nonzero and clear them
in the composition and fractional-linear identities.

Source: [C. Fuchs and U. Zannier, *Composite rational functions expressible with few terms*
(notation, pp. 176–177, and §3, conditions (H1) and (H2),
p. 186)][fuchs2012composite] (not read; unverified). -/
theorem rules [IsAlgClosed K] [CharZero K] (h : LaurentPolynomial K)
    (_hn : ¬ ∃ k, embed h = C k) :
    let f := embed h
    let split := fun p q : RatFunc K =>
      1 < max p.num.natDegree p.denom.natDegree ∧ 1 < max q.num.natDegree q.denom.natDegree ∧
        Polynomial.aeval q p.denom ≠ 0 ∧ f * Polynomial.aeval q p.denom = Polynomial.aeval q p.num
    (H1 h ↔ avoids f ∧ ¬ ∃ p q, split p q) ∧
    (H2 h ↔ avoids f ∧ (∃ H, ∃ η : Kˣ, split H (X + C (η : K) * X⁻¹)) ∧
      ∀ p q, split p q → ∃ a b : Kˣ, ∃ A B c D : K, A * D - B * c ≠ 0 ∧
        C c * pair a b + C D ≠ 0 ∧ q * (C c * pair a b + C D) = C A * pair a b + C B) ∧
    ¬ (H1 h ∧ H2 h) := by
  have one (η : Kˣ) : pair 1 η = X + C (η : K) * X⁻¹ := by simp [pair]
  refine ⟨?_, ?_, ?_⟩
  · simp only [H1, splitsAs_iff]
  · simp only [H2, one, splitsAs_iff, shape_iff]
  · rintro ⟨h₁, h₂⟩
    obtain ⟨H, η, he⟩ := h₂.2.1
    exact h₁.2 ⟨H, pair 1 η, he⟩

end LaurentInner
