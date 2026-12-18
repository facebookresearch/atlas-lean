/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBound
public import MathlibExt.AlgebraicGeometry.EllipticCurve.ModularModelConductor

/-!
# The Ramanujan–Petersson bound for weight-two eigenforms of elliptic curves

For a cusp form `f` of weight `2` on `Γ₀(N)` whose `q`-expansion coefficient `a_p` at each good
prime `p ∤ N` of an integral Weierstrass model `W` is the Frobenius trace `p + 1 - #W(𝔽_p)` of its
reduction (the coefficient condition of `WeierstrassCurve.IsModularModelOfLevel`), and every prime
dividing the discriminant of `W` dividing `N`, the coefficients satisfy `|a_p| ≤ 2√p` for every
prime `p ∤ N`. This is Hasse's bound `HasseBoundWanted.hasse_bound` for the reduction of `W`
modulo `p`.

* `CuspForm.norm_qCoeff_le_two_mul_sqrt_of_eq_apOfModel`: the bound at one good prime;
* `CuspForm.norm_qCoeff_le_two_mul_sqrt_of_isModularModel`: the bound at every prime `p ∤ N`;
* `WeierstrassCurve.IsModularModelOfConductorLevel.exists_norm_qCoeff_le`: the bound for the
  eigenform of a modular model of conductor level.

## References

* H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in
  Mathematics 101, American Mathematical Society (2004), author's version, §1.3, p. 6:
  "`N_p = p + 1 − a_p`, where the 'error term' `a_p` satisfies Hasse's inequality … `|a_p| ≤ 2√p`".
-/

@[expose] public section

set_option autoImplicit false

open WeierstrassCurve

namespace CuspForm

-- If `p ∤ Δ(W)`, the reduction of `W` modulo `p` is elliptic.
private lemma isElliptic_reductionMod {W : WeierstrassCurve ℤ} {p : ℕ} [Fact p.Prime]
    (hgood : W.IsGoodPrimeFor p) : (W.reductionMod p).IsElliptic := by
  rw [isElliptic_iff, reductionMod, map_Δ, isUnit_iff_ne_zero]
  intro h
  exact hgood ((ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ p).mp h)

-- **The bound at one good prime**: if `p` is a good prime of `W` and `a_p(f)` is the Frobenius
-- trace of `W` at `p`, then `|a_p(f)| ≤ 2√p`, by Hasse's bound for the reduction of `W`.
theorem norm_qCoeff_le_two_mul_sqrt_of_eq_apOfModel {N : ℕ}
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (W : WeierstrassCurve ℤ) {p : ℕ}
    (hp : p.Prime) (hgood : W.IsGoodPrimeFor p)
    (hap : ModularFormClass.qCoeff f p = (W.apOfModel p (hp := ⟨hp⟩) : ℂ)) :
    ‖(UpperHalfPlane.qExpansion 1 f).coeff p‖ ≤ 2 * √p := by
  have : Fact p.Prime := ⟨hp⟩
  have := isElliptic_reductionMod (p := p) hgood
  classical
  have hH := MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted.hasse_bound
    (W.reductionMod p)
  have htr := (W.reductionMod p).toAffine.frobeniusTrace_eq
  rw [Nat.card_zmod] at hH htr
  have hap' : W.apOfModel p = (p : ℤ) + 1 - (Nat.card (W.reductionMod p).toAffine.Point : ℤ) :=
    htr
  have hsq : ((W.apOfModel p : ℤ) : ℝ) ^ 2 ≤ 4 * p := by
    rw [hap']
    exact_mod_cast hH
  rw [← ModularFormClass.qCoeff_eq, hap, Complex.norm_intCast]
  calc |((W.apOfModel p : ℤ) : ℝ)| ≤ √(4 * p) := Real.abs_le_sqrt hsq
    _ = 2 * √p := by
      rw [Real.sqrt_mul' _ (Nat.cast_nonneg p),
        show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]

/-- **The Ramanujan–Petersson bound for the eigenform of an elliptic curve.** Let `N ≥ 0`, let
`f ∈ S₂(Γ₀(N))` be a cusp form of weight `2` on `Γ₀(N)` with `q`-expansion coefficients `a_n(f)`,
and let `W` be a Weierstrass curve over `ℤ` such that every prime dividing the discriminant
`Δ(W)` divides `N`. Suppose that for every prime `p ∤ N` at which `W` has good reduction,
`a_p(f) = p + 1 - #W(𝔽_p)` is the trace of Frobenius of the reduction of `W` modulo `p` (the
coefficient condition of `WeierstrassCurve.IsModularModelOfLevel`). Then

$$|a_p(f)| \le 2\sqrt{p}$$

for every prime `p ∤ N`.

Every such `p` is a good prime of `W`, and the bound is Hasse's bound
`(p + 1 - #W(𝔽_p))² ≤ 4p` (`HasseBoundWanted.hasse_bound`) for the reduction of `W` modulo `p`.

Darmon, *Rational points on modular elliptic curves* (2004), §1.3, p. 6: "`N_p = p + 1 − a_p`,
where the 'error term' `a_p` satisfies Hasse's inequality … `|a_p| ≤ 2√p`". -/
theorem norm_qCoeff_le_two_mul_sqrt_of_isModularModel {N : ℕ}
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (W : WeierstrassCurve ℤ)
    (hbad : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ W.Δ → ℓ ∣ N)
    (hf : ∀ p : ℕ, ∀ hp : p.Prime, W.IsGoodPrimeFor p → ¬ p ∣ N →
      ModularFormClass.qCoeff f p = (W.apOfModel p (hp := ⟨hp⟩) : ℂ)) :
    ∀ p : ℕ, p.Prime → ¬ p ∣ N → ‖(UpperHalfPlane.qExpansion 1 f).coeff p‖ ≤ 2 * √p := by
  intro p hp hpN
  have hgood : W.IsGoodPrimeFor p := fun h ↦ hpN (hbad p hp h)
  exact norm_qCoeff_le_two_mul_sqrt_of_eq_apOfModel f W hp hgood (hf p hp hgood hpN)

end CuspForm

namespace WeierstrassCurve

-- **The bound for a modular model of conductor level**: such a model has a level `N > 0` and a
-- normalized eigenform of weight `2` on `Γ₀(N)` whose coefficients satisfy `|a_p| ≤ 2√p` for every
-- prime `p ∤ N`.
theorem IsModularModelOfConductorLevel.exists_norm_qCoeff_le {W : WeierstrassCurve ℤ}
    (h : W.IsModularModelOfConductorLevel) :
    ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
      f.IsNormalizedEigenform ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ N → ‖(UpperHalfPlane.qExpansion 1 f).coeff p‖ ≤ 2 * √p := by
  obtain ⟨N, hN, ⟨f, hfe, hf⟩, hbad⟩ := h
  exact ⟨N, hN, f, hfe, CuspForm.norm_qCoeff_le_two_mul_sqrt_of_isModularModel f W hbad hf⟩

end WeierstrassCurve
