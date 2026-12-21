/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.NeronOggShafarevich
public import Mathlib.NumberTheory.Padics.PadicIntegers
import MathlibExt.AlgebraicGeometry.EllipticCurve.DivisionPolynomialZSMul
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.NumberTheory.Padics.WithVal
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.Linarith

/-!
# Torsion on a short integral Weierstrass equation

For an affine point near infinity on a short integral model, the negative valuation of $x$
is even: $2v(y)=3v(x)$. But for a point of odd prime order $p$ the division polynomial
makes $px$ integral. Thus such a point cannot lie near infinity over $\mathbb Q_p$.
Prime-to-$p$ torsion is already excluded there by the valuation-subring criterion.

## References

* J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/ectext6.pdf),
  BookSurge, 2006, Ch. II, §5, Proposition 5.4 and Corollaries 5.5–5.6, pp. 65–66;
  Milne gives a proof via the formal parameter (Lemma 5.9, pp. 67–68).
* S. Sahoo and S. Laishram, *Generalized Fruit Diophantine Equation over Number Fields*,
  INTEGERS 26 (2026), [Article A21](https://math.colgate.edu/~integers/aa21/aa21.pdf),
  Theorem 6, p. 7 (stated there with credit to Silverman).
-/

namespace MetaMathlibExt

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {p : ℕ} [Fact p.Prime]

private noncomputable abbrev O (p : ℕ) [Fact p.Prime] :=
  (Padic.mulValuation (p := p)).valuationSubring

private lemma mem_O {x : ℚ_[p]} : x ∈ O p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← not_lt, ← not_lt (a := (1 : ℝ))]
  simpa using not_congr (Padic.norm_lt_norm_iff_mulValuation_lt (x := (1 : ℚ_[p])) (y := x)).symm

variable [DecidableEq ℚ_[p]]

private lemma prime_smul_x_integral (W : WeierstrassCurve ℤ_[p]) {x y : ℚ_[p]}
    (h : (W⁄ℚ_[p]).Nonsingular x y) (hpodd : Odd p)
    (ht : p • Point.some x y h = 0) : ‖(p : ℚ_[p]) * x‖ ≤ 1 := by
  let E := W⁄ℚ_[p]
  have hψ := (Point.smul_some_eq_zero_iff E h (p : ℤ)).mp (by simpa using ht)
  have he := E.evalEval_ψ_sq h.1 (p : ℤ)
  rw [hψ, zero_pow two_ne_zero, ΨSq_ofNat, ite_eq_right (Nat.not_even_iff_odd.mpr hpodd),
    mul_one, eval_pow] at he
  have hroot : (E.preΨ' p).eval x = 0 := by simpa using he.symm
  have hae : aeval x (W.preΨ' p) = 0 := by
    simpa only [E, Affine.baseChange, WeierstrassCurve.baseChange, map_preΨ', aeval_def,
      eval₂_eq_eval_map] using hroot
  have hi := isIntegral_leadingCoeff_smul (W.preΨ' p) x hae
  rw [leadingCoeff_preΨ' _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero),
    ite_eq_right (Nat.not_even_iff_odd.mpr hpodd), Algebra.smul_def, map_natCast] at hi
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ha ▸ a.2

omit [DecidableEq ℚ_[p]] in
private lemma norm_y_sq {a b x y : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hx : 1 < ‖x‖)
    (he : y ^ 2 = x ^ 3 + a * x + b) : ‖y ^ 2‖ = ‖x ^ 3‖ := by
  have hl : ‖a * x + b‖ < ‖x ^ 3‖ := by
    have ham : ‖a * x‖ ≤ ‖x‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) ha
    rw [norm_pow]
    have hc : ‖x‖ < ‖x‖ ^ 3 := by
      simpa only [pow_one] using pow_lt_pow_right₀ hx (show 1 < 3 by decide)
    exact (Padic.nonarchimedean _ _).trans_lt (max_lt (ham.trans_lt hc) (hb.trans_lt (hx.trans hc)))
  rw [he, add_assoc, Padic.add_eq_max_of_ne hl.ne', max_eq_left hl.le]

private lemma local_prime (W : WeierstrassCurve ℤ_[p]) [(W⁄ℚ_[p]).IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {x y : ℚ_[p]}
    (h : (W⁄ℚ_[p]).Nonsingular x y) {q : ℕ} (hq : q.Prime) (ht : q • Point.some x y h = 0) :
    ‖x‖ ≤ 1 := by
  by_cases he : q = p
  · subst q
    by_contra! hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx; linarith
    have heq : y ^ 2 = x ^ 3 + (W.a₄ : ℚ_[p]) * x + (W.a₆ : ℚ_[p]) := by
      simpa [equation_iff, Affine.baseChange, WeierstrassCurve.baseChange, h₁, h₂, h₃] using h.1
    have hpow := norm_y_sq W.a₄.2 W.a₆.2 hx heq
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact (norm_ne_zero_iff.mpr (pow_ne_zero 3 hx0)) (by simpa using hpow.symm)
    by_cases hp : p = 2
    · have hneg : y = (W⁄ℚ_[p]).negY x y := by
        by_contra hh
        have htwo : 2 • Point.some x y h = 0 := (congrArg (· • Point.some x y h) hp).symm.trans ht
        rw [two_nsmul, Point.add_self_of_Y_ne hh] at htwo
        exact Point.some_ne_zero _ htwo
      change y = -y - (W.a₁ : ℚ_[p]) * x - W.a₃ at hneg
      rw [h₁, h₃] at hneg
      simp only [PadicInt.coe_zero, zero_mul, sub_zero] at hneg
      exact hy0 (by linear_combination hneg / 2)
    · have hpx := prime_smul_x_integral W h (hq.odd_of_ne_two hp) ht
      rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_mul (by exact_mod_cast hq.ne_zero) hx0,
        Padic.valuation_p] at hpx
      have hxv : x.valuation < 0 := lt_of_not_ge fun hh ↦ hx.not_ge
        ((Padic.norm_le_one_iff_val_nonneg x).mpr hh)
      rw [Padic.norm_eq_zpow_neg_valuation (pow_ne_zero 2 hy0),
        Padic.norm_eq_zpow_neg_valuation (pow_ne_zero 3 hx0),
        (zpow_right_strictMono₀ (by exact_mod_cast hq.one_lt : (1 : ℝ) < p)).injective.eq_iff,
        neg_inj, Padic.valuation_pow, Padic.valuation_pow] at hpow
      norm_num at hpow
      omega
  · apply mem_O.mp
    apply x_mem_valuationSubring_of_nsmul_eq_zero (W⁄ℚ_[p]) (O p)
      (mem_O.mpr W.a₁.2) (mem_O.mpr W.a₂.2) (mem_O.mpr W.a₃.2)
      (mem_O.mpr W.a₄.2) (mem_O.mpr W.a₆.2) _ h ht
    rw [ValuationSubring.mem_nonunits_iff_or, not_or]
    refine ⟨by exact_mod_cast hq.ne_zero, ?_⟩
    rw [not_not, mem_O, norm_inv, Padic.norm_natCast_eq_one_iff.mpr ?_]
    · simp
    · exact (Nat.coprime_primes (Fact.out : p.Prime) hq).mpr (Ne.symm he)

/-- **Points reducing to infinity.** Let $p$ be prime and let an integral Weierstrass model over
$\mathbb Z_p$ have elliptic generic fibre $E$. The subgroup $E^1(\mathbb Q_p)$ consists of the
identity and the affine points $(x,y)$ of $E(\mathbb Q_p)$ with $x\notin\mathbb Z_p$.

Source: For short Weierstrass models, see J. S. Milne,
[*Elliptic Curves*](https://www.jmilne.org/math/Books/ectext6.pdf) (2006), Ch. II, §4,
Theorem 4.1(b), and §5, proof of Corollary 5.5, p. 66. -/
public noncomputable def padicNearOrigin (W : WeierstrassCurve ℤ_[p]) [(W⁄ℚ_[p]).IsElliptic] :
    AddSubgroup (W⁄ℚ_[p]).Point :=
  nearOriginAddSubgroup (W⁄ℚ_[p]) (O p) (mem_O.mpr W.a₁.2) (mem_O.mpr W.a₂.2)
    (mem_O.mpr W.a₃.2) (mem_O.mpr W.a₄.2) (mem_O.mpr W.a₆.2)

public lemma some_mem_padicNearOrigin_iff (W : WeierstrassCurve ℤ_[p]) [(W⁄ℚ_[p]).IsElliptic]
    {x y : ℚ_[p]} (h : (W⁄ℚ_[p]).Nonsingular x y) :
    Point.some x y h ∈ padicNearOrigin W ↔ 1 < ‖x‖ := by
  change x ∉ O p ↔ _
  rw [mem_O, not_le]

/-- **Torsion-freeness of the kernel of reduction.** Let $p$ be prime and let an integral
short Weierstrass equation over $\mathbb Z_p$ define an elliptic curve over $\mathbb Q_p$.
Then $E^1(\mathbb Q_p)$, the subgroup of points reducing to infinity, is torsion-free.
Source: Milne, *Elliptic Curves* (2006), Ch. II, Proposition 5.4, pp. 65–68. -/
public theorem isAddTorsionFree_padicNearOrigin (W : WeierstrassCurve ℤ_[p]) [(W⁄ℚ_[p]).IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) : IsAddTorsionFree (padicNearOrigin W) := by
  rw [isAddTorsionFree_iff_not_isOfFinAddOrder]
  intro P hP ht
  have hn : addOrderOf P ≠ 1 := fun he ↦ hP (by simpa [he] using addOrderOf_nsmul_eq_zero P)
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hn
  let Q := (addOrderOf P / q) • P
  have hr : 0 < addOrderOf P / q := Nat.div_pos (Nat.le_of_dvd ht.addOrderOf_pos hd) hq.pos
  have hlt := Nat.div_lt_self ht.addOrderOf_pos hq.one_lt
  have hqQ : q • Q = 0 := by
    dsimp only [Q]
    rw [← mul_smul, Nat.mul_div_cancel' hd, addOrderOf_nsmul_eq_zero]
  have hQ : Q ≠ 0 := fun hz ↦ hlt.not_ge (Nat.le_of_dvd hr (addOrderOf_dvd_of_nsmul_eq_zero hz))
  obtain ⟨R, hR⟩ := Q
  cases R with
  | zero => exact hQ (Subtype.ext rfl)
  | some x y h =>
    exact ((some_mem_padicNearOrigin_iff W h).mp hR).not_ge (local_prime W h₁ h₂ h₃ h hq
      (congrArg Subtype.val hqQ))

/-- **Local Nagell–Lutz integrality.** Let $p$ be prime and let a short integral Weierstrass
model over $\mathbb Z_p$ define an elliptic curve over $\mathbb Q_p$. Both coordinates of every
finite-order affine $\mathbb Q_p$-point have $p$-adic absolute value at most one.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/ectext6.pdf)
(2006), Ch. II, Corollary 5.5, p. 66. -/
public theorem padic_short_weierstrass_torsion_integral (W : WeierstrassCurve ℤ_[p])
    [(W⁄ℚ_[p]).IsElliptic] (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {x y : ℚ_[p]} (h : (W⁄ℚ_[p]).Nonsingular x y) (ht : IsOfFinAddOrder (Point.some x y h)) :
    ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 := by
  have hx : ‖x‖ ≤ 1 := by
    by_contra! hx
    let P : padicNearOrigin W := ⟨Point.some x y h, (some_mem_padicNearOrigin_iff W h).mpr hx⟩
    have := isAddTorsionFree_padicNearOrigin W h₁ h₂ h₃
    apply not_isOfFinAddOrder_of_isAddTorsionFree (a := P)
      (fun e ↦ Point.some_ne_zero h (congrArg Subtype.val e))
    obtain ⟨m, hm, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, Subtype.ext hz⟩
  exact ⟨hx, mem_O.mp (y_mem_valuationSubring_of_x_mem (W⁄ℚ_[p]) (O p) (mem_O.mpr W.a₁.2)
    (mem_O.mpr W.a₂.2) (mem_O.mpr W.a₃.2) (mem_O.mpr W.a₄.2) (mem_O.mpr W.a₆.2)
    h.1 (mem_O.mpr hx))⟩

private lemma integer_of_all_padic_norms (q : ℚ)
    (hq : ∀ (l : ℕ) [Fact l.Prime], ‖(q : ℚ_[l])‖ ≤ 1) :
    q = (q.num : ℚ) := by
  apply Eq.symm
  apply (Rat.den_eq_one_iff q).mp
  by_contra h
  obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd h
  have : Fact l.Prime := ⟨hl⟩
  exact Rat.padicValuation_le_one_iff.mp ((Padic.norm_rat_le_one_iff_padicValuation_le_one l).mp
    (hq l)) hld

/-- **Nagell–Lutz integrality.** Let $E : y^2 = x^3 + A x + B$ be an elliptic curve over
$\mathbb{Q}$ with $A, B \in \mathbb{Z}$. Every point $P = (x, y) \in E(\mathbb{Q})$ of finite order
$m \ge 2$ has $x, y \in \mathbb{Z}$.

Source: Satyabrat Sahoo and Shanta Laishram, *Generalized Fruit Diophantine Equation over
Number Fields*, INTEGERS 26 (2026), Article A21, Theorem 6 (`integers-2026-A21-thm-6`),
quoted from Silverman, *The Arithmetic of Elliptic Curves*. -/
public theorem short_weierstrass_torsion_integral (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (A B : ℤ) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h₄ : W.a₄ = A) (h₆ : W.a₆ = B)
    (x y : ℚ) (h : W.toAffine.Nonsingular x y)
    (hm : 2 ≤ addOrderOf (WeierstrassCurve.Affine.Point.some x y h)) :
    ∃ a b : ℤ, x = a ∧ y = b := by
  have ht : IsOfFinAddOrder (Point.some x y h) := addOrderOf_pos_iff.mp (by omega)
  have hloc (l : ℕ) [Fact l.Prime] : ‖(x : ℚ_[l])‖ ≤ 1 ∧ ‖(y : ℚ_[l])‖ ≤ 1 := by
    classical
    let V : WeierstrassCurve ℤ_[l] := ⟨0, 0, 0, A, B⟩
    have he : V⁄ℚ_[l] = W⁄ℚ_[l] := by
      ext <;> simp [V, Affine.baseChange, WeierstrassCurve.baseChange, h₁, h₂, h₃, h₄, h₆]
    let : (V⁄ℚ_[l]).IsElliptic := he ▸ (inferInstance : (W⁄ℚ_[l]).IsElliptic)
    have hPt : ∃ h' : (V⁄ℚ_[l]).Nonsingular (x : ℚ_[l]) (y : ℚ_[l]),
        IsOfFinAddOrder (Point.some _ _ h') := by
      rw [he]
      let f := Algebra.ofId ℚ ℚ_[l]
      exact ⟨(W.toAffine.baseChange_nonsingular f.injective ..).mpr h,
        (Point.map (W' := W.toAffine) f).isOfFinAddOrder ht⟩
    obtain ⟨h', ht'⟩ := hPt
    exact padic_short_weierstrass_torsion_integral V rfl rfl rfl h' ht'
  exact ⟨x.num, y.num, integer_of_all_padic_norms x (fun l _ ↦ (hloc l).1),
    integer_of_all_padic_norms y (fun l _ ↦ (hloc l).2)⟩

end MetaMathlibExt
