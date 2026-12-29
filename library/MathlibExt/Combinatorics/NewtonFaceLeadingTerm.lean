/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Analysis.Convex.NewtonPolygon
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.LinearCombination

/-!
# Leading terms from a Newton face

Let `Q` be a nonzero complex polynomial in two variables and `Y` a function on the positive real
axis with `Q(x, Y(x)) = 0` for all small positive `x` and `Y(x) / x ^ s → b ≠ 0` as `x → 0⁺`, and
let `w` be the least weight `i + s j` of a support exponent. Then at least two support exponents
have weight `w`, and `∑_{i + s j = w} q_{ij} b ^ j = 0`. The proof divides `Q(x, Y(x))` by
`x ^ w` and lets `x → 0⁺`.

## Main results

* `NewtonPolygon.leading_term_from_newton_face_general`: the statement for every real
  exponent `s`.
* `WantedExt.Combinatorics.NewtonFaceLeadingTermWanted.leading_term_from_newton_face`: the case
  `s > 0`, derived from the general statement.

## References

* [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§VII.7.1, discussion following
  (81), pp. 498–500)][flajolet2009analytic] (not read; unverified).
-/

public section

open Filter Set
open scoped Topology

namespace NewtonPolygon

/-- **Leading terms from a Newton face, for every real exponent.** Let
$Q(x,Y)=\sum_{i,j}q_{ij}x^iY^j$ be a nonzero complex polynomial, with repeated monomials
combined. Suppose $Q(x,Y(x))=0$ for all sufficiently small positive real $x$, and
$Y(x)/x^s\to b$ as $x\to0^+$, with $s$ real and $b\ne0$. Let $w=\min_{q_{ij}\ne0}(i+s j)$ be
the least support weight. Then $w$ is a lower bound on the weight over the Newton polygon, at
least two distinct support exponents have weight $w$, and the restriction of $Q$ to the face
$\{(i,j)\text{ in the polygon}:i+s j=w\}$ evaluated at $(1,b)$ is zero, that is,
$\sum_{i+s j=w}q_{ij}b^j=0$.

Here $x^s$ is the real power `Real.rpow x s` on the positive ray, the Newton polygon is
`NewtonPolygon.newtonPolygon`, and the restriction is `NewtonPolygon.edgeRestriction`. The
exponent $s$ may be any real number.

Source: the leading-term computation by Newton's polygon method as reported in [P. Flajolet and
R. Sedgewick, *Analytic Combinatorics* (§VII.7.1, discussion following (81),
pp. 498–500)][flajolet2009analytic] (not read; unverified), for the case $s>0$. -/
public theorem leading_term_from_newton_face_general
    (Q : MvPolynomial (Fin 2) ℂ) (hQ : Q ≠ 0) (Y : ℝ → ℂ) (b : ℂ) (hb : b ≠ 0)
    (s : ℝ)
    (hroot : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), Q.eval ![Complex.ofReal x, Y x] = 0)
    (hlead : Tendsto (fun x : ℝ ↦ Y x / (Real.rpow x s : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 b)) :
    let weight : (Fin 2 → ℝ) → ℝ := fun p ↦ p 0 + s * p 1
    let supportWeight : (Fin 2 →₀ ℕ) → ℝ := fun e ↦ weight (fun i ↦ (e i : ℝ))
    ∃ w : ℝ,
      IsLeast (supportWeight '' (Q.support : Set (Fin 2 →₀ ℕ))) w ∧
      (∀ p ∈ NewtonPolygon.newtonPolygon Q, w ≤ weight p) ∧
      (∃ e₁ ∈ Q.support, ∃ e₂ ∈ Q.support,
        e₁ ≠ e₂ ∧ supportWeight e₁ = w ∧ supportWeight e₂ = w) ∧
      (NewtonPolygon.edgeRestriction Q {p ∈ NewtonPolygon.newtonPolygon Q | weight p = w}).eval
        ![(1 : ℂ), b] = 0 := by
  intro weight supportWeight
  have hsw (e : Fin 2 →₀ ℕ) : supportWeight e = (e 0 : ℝ) + s * (e 1 : ℝ) := rfl
  -- The least support weight `w`, attained at `e₀`.
  have hne : Q.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hQ)
  obtain ⟨e₀, he₀, hmin⟩ := Q.support.exists_min_image supportWeight hne
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = supportWeight e₀ := ⟨_, rfl⟩
  rw [← hw] at hmin
  -- Dividing `Q(x, Y(x))` by `x ^ w`: each term carries `x ^ (weight - w)` and `(Y x / x ^ s) ^ j`.
  let u : ℝ → ℂ := fun x ↦ Y x / (Real.rpow x s : ℂ)
  have hscaled (x : ℝ) (hx : 0 < x) : Q.eval ![Complex.ofReal x, Y x] =
      ((x ^ w : ℝ) : ℂ) * ∑ e ∈ Q.support,
        Q.coeff e * ((x ^ (supportWeight e - w) : ℝ) : ℂ) * u x ^ (e 1) := by
    have hxs : ((Real.rpow x s : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx s).ne'
    have hY : Y x = u x * ((Real.rpow x s : ℝ) : ℂ) := (div_mul_cancel₀ (Y x) hxs).symm
    rw [MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Fin.prod_univ_two]
    change Q.coeff e * ((x : ℂ) ^ (e 0) * Y x ^ (e 1)) = _
    have hreal : x ^ (e 0) * (Real.rpow x s) ^ (e 1) = x ^ w * x ^ (supportWeight e - w) := by
      rw [Real.rpow_eq_pow, ← Real.rpow_natCast x (e 0), ← Real.rpow_mul_natCast hx.le,
        ← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 1
      rw [hsw]
      ring
    have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
    simp only [Complex.ofReal_mul, Complex.ofReal_pow] at hcast
    rw [hY, mul_pow]
    linear_combination (Q.coeff e * u x ^ (e 1)) * hcast
  -- Each scaled term tends to its value on the face, or to `0` off the face.
  have hterm (e : Fin 2 →₀ ℕ) (he : e ∈ Q.support) :
      Tendsto (fun x : ℝ ↦ Q.coeff e * ((x ^ (supportWeight e - w) : ℝ) : ℂ) * u x ^ (e 1))
        (𝓝[>] (0 : ℝ)) (𝓝 (if supportWeight e = w then Q.coeff e * b ^ (e 1) else 0)) := by
    have hge : 0 ≤ supportWeight e - w := sub_nonneg.mpr (hmin e he)
    have hpow : Tendsto (fun x : ℝ ↦ ((x ^ (supportWeight e - w) : ℝ) : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 (((0 : ℝ) ^ (supportWeight e - w) : ℝ) : ℂ)) :=
      (((Real.continuousAt_rpow_const 0 _ (Or.inr hge)).tendsto).mono_left
        nhdsWithin_le_nhds).ofReal
    have hlim := ((tendsto_const_nhds (x := Q.coeff e)).mul hpow).mul (hlead.pow (e 1))
    split_ifs with h
    · simp only [h, sub_self, Real.rpow_zero, Complex.ofReal_one, mul_one] at hlim ⊢
      exact hlim
    · simp only [Real.zero_rpow (sub_ne_zero.mpr h), Complex.ofReal_zero, mul_zero,
        zero_mul] at hlim
      exact hlim
  -- The face sum is the limit of the scaled sum, which vanishes near `0`.
  have hsum := tendsto_finsetSum Q.support hterm
  have hzero : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), (∑ e ∈ Q.support,
      Q.coeff e * ((x ^ (supportWeight e - w) : ℝ) : ℂ) * u x ^ (e 1)) = 0 := by
    filter_upwards [hroot, self_mem_nhdsWithin] with x hx hxpos
    have hx0 : ((x ^ w : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hxpos w).ne'
    rw [hscaled x hxpos] at hx
    exact (mul_eq_zero.mp hx).resolve_left hx0
  have hS : (∑ e ∈ Q.support, if supportWeight e = w then Q.coeff e * b ^ (e 1) else 0) = 0 :=
    tendsto_nhds_unique hsum (tendsto_const_nhds.congr' (hzero.mono fun x hx ↦ hx.symm))
  -- The restriction of `Q` to the face, evaluated at `(1, b)`, is the face sum.
  have heval : (NewtonPolygon.edgeRestriction Q
      {p ∈ NewtonPolygon.newtonPolygon Q | weight p = w}).eval ![(1 : ℂ), b] =
        ∑ e ∈ Q.support, if supportWeight e = w then Q.coeff e * b ^ (e 1) else 0 := by
    unfold NewtonPolygon.edgeRestriction
    rw [map_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hmem : NewtonPolygon.exponentToReal e ∈ NewtonPolygon.newtonPolygon Q :=
      NewtonPolygon.newtonSupport_subset_newtonPolygon Q
        (NewtonPolygon.mem_newtonSupport.mpr ⟨e, he, rfl⟩)
    have hiff : NewtonPolygon.exponentToReal e ∈
        {p ∈ NewtonPolygon.newtonPolygon Q | weight p = w} ↔ supportWeight e = w :=
      ⟨fun h ↦ (Set.mem_sep_iff.mp h).2, fun h ↦ Set.mem_sep_iff.mpr ⟨hmem, h⟩⟩
    by_cases h : supportWeight e = w
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _), Fin.prod_univ_two]
      simp
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, map_zero]
  -- The weight is linear, so its minimum over the Newton polygon is attained on the support.
  have hlin : IsLinearMap ℝ weight :=
    ⟨fun p q ↦ by simp only [weight, Pi.add_apply]; ring,
      fun c p ↦ by simp only [weight, Pi.smul_apply, smul_eq_mul]; ring⟩
  have hpoly : ∀ p ∈ NewtonPolygon.newtonPolygon Q, w ≤ weight p := by
    intro p hp
    have hsub : NewtonPolygon.newtonSupport Q ⊆ {p | w ≤ weight p} := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := NewtonPolygon.mem_newtonSupport.mp hx
      exact hmin e he
    exact convexHull_min hsub (convex_halfSpace_ge hlin w) hp
  -- A single support exponent on the face cannot cancel, since `b ≠ 0`.
  have htwo : ∃ e₁ ∈ Q.support, e₁ ≠ e₀ ∧ supportWeight e₁ = w := by
    by_contra hcon
    push Not at hcon
    have hsingle : (∑ e ∈ Q.support, if supportWeight e = w then Q.coeff e * b ^ (e 1) else 0) =
        Q.coeff e₀ * b ^ (e₀ 1) := by
      rw [Finset.sum_eq_single e₀ (fun e he hne' ↦ ite_eq_right (hcon e he hne'))
        (fun h ↦ absurd he₀ h), ite_eq_left hw.symm]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp he₀) (pow_ne_zero _ hb)
      (hsingle.symm.trans hS)
  obtain ⟨e₁, he₁, hne₁, hsw₁⟩ := htwo
  refine ⟨w, ⟨⟨e₀, he₀, hw.symm⟩, ?_⟩, hpoly, ⟨e₀, he₀, e₁, he₁, hne₁.symm, hw.symm, hsw₁⟩,
    heval.trans hS⟩
  rintro _ ⟨e, he, rfl⟩
  exact hmin e he

end NewtonPolygon

namespace WantedExt.Combinatorics.NewtonFaceLeadingTermWanted

-- `NewtonPolygon.leading_term_from_newton_face_general` proves this without `0 < s`.
/-- Let $Q(x,Y)=\sum_{i,j}q_{ij}x^iY^j$ be a nonzero complex polynomial after shifting, with
repeated monomials combined. Suppose $Q(x,Y(x))=0$ for all sufficiently small positive real $x$,
and $Y(x)/x^s\to b$ as $x\to0^+$, with $s>0$ and $b\ne0$. This limit is the convention for
$Y(x)=b x^s(1+o(1))$; the real power is taken on the positive ray.

The least support weight $w=\min_{q_{ij}\ne0}(i+s j)$ is a lower bound on the weight over the
Newton polygon. At least two distinct support exponents have weight $w$. The restriction of
$Q$ to the face $\{(i,j)\text{ in the polygon}:i+s j=w\}$ evaluated at $(1,b)$ is zero, i.e.
$\sum_{i+s j=w}q_{ij}b^j=0$. The hypothesis $s>0$ describes a leading term tending to zero
after shifting; the cancellation argument itself also works for other real exponents.

Source: Newton's polygon method as reported in P. Flajolet and R. Sedgewick,
*Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, §VII.7.1, discussion
following (81), pp. 498–500, <https://ac.cs.princeton.edu/home/AC.pdf>; see the authors'
[errata](https://ac.cs.princeton.edu/errata/) for p. 499, line 10. The source does not prove
the general right-limit formulation for a function given only on the positive ray. -/
@[nolint unusedArguments]
public theorem leading_term_from_newton_face
    (Q : MvPolynomial (Fin 2) ℂ) (hQ : Q ≠ 0) (Y : ℝ → ℂ) (b : ℂ) (hb : b ≠ 0)
    (s : ℝ) (_hs : 0 < s)
    (hroot : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), Q.eval ![Complex.ofReal x, Y x] = 0)
    (hlead : Tendsto (fun x : ℝ ↦ Y x / (Real.rpow x s : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 b)) :
    let weight : (Fin 2 → ℝ) → ℝ := fun p ↦ p 0 + s * p 1
    let supportWeight : (Fin 2 →₀ ℕ) → ℝ := fun e ↦ weight (fun i ↦ (e i : ℝ))
    ∃ w : ℝ,
      IsLeast (supportWeight '' (Q.support : Set (Fin 2 →₀ ℕ))) w ∧
      (∀ p ∈ NewtonPolygon.newtonPolygon Q, w ≤ weight p) ∧
      (∃ e₁ ∈ Q.support, ∃ e₂ ∈ Q.support,
        e₁ ≠ e₂ ∧ supportWeight e₁ = w ∧ supportWeight e₂ = w) ∧
      (NewtonPolygon.edgeRestriction Q {p ∈ NewtonPolygon.newtonPolygon Q | weight p = w}).eval
        ![(1 : ℂ), b] = 0 :=
  NewtonPolygon.leading_term_from_newton_face_general Q hQ Y b hb s hroot hlead

end WantedExt.Combinatorics.NewtonFaceLeadingTermWanted
