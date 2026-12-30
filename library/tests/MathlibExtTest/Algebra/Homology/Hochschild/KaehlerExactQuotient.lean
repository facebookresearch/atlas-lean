/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module


public import MathlibExt.Algebra.Homology.ConnesSBI.KaehlerComparison
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring

/-! Polynomial checks of the exact-differential quotient. -/

noncomputable section

open CategoryTheory Limits
open ModuleCat.Algebra.Hochschild

namespace MathlibExtTest.KaehlerExactQuotient

private abbrev A := MvPolynomial (Fin 2) ℚ
private abbrev Ω := KaehlerDifferential ℚ A
private abbrev X : A := MvPolynomial.X 0
private abbrev Y : A := MvPolynomial.X 1

private lemma differential_class_zero (f : A) :
    kaehlerClass ℚ A (KaehlerDifferential.D ℚ A f) = 0 := by
  change (Submodule.Quotient.mk (KaehlerDifferential.D ℚ A f) :
    KaehlerExactQuotient ℚ A) = 0
  exact (Submodule.Quotient.mk_eq_zero
    (LinearMap.range (KaehlerDifferential.D ℚ A).toLinearMap)).mpr ⟨f, rfl⟩

private lemma xy_form_class_ne_zero :
    kaehlerClass ℚ A (X • KaehlerDifferential.D ℚ A Y) ≠ 0 := by
  intro hz
  change (Submodule.Quotient.mk (X • KaehlerDifferential.D ℚ A Y) :
    KaehlerExactQuotient ℚ A) = 0 at hz
  have hmem : X • KaehlerDifferential.D ℚ A Y ∈
      LinearMap.range (KaehlerDifferential.D ℚ A).toLinearMap :=
    (Submodule.Quotient.mk_eq_zero
      (LinearMap.range (KaehlerDifferential.D ℚ A).toLinearMap)).mp hz
  obtain ⟨f, hf⟩ := hmem
  change KaehlerDifferential.D ℚ A f = X • KaehlerDifferential.D ℚ A Y at hf
  have hx : MvPolynomial.pderiv (0 : Fin 2) f = 0 := by
    have h := congrArg
      (fun ω : Ω => (KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2)).repr ω 0) hf
    simpa [KaehlerDifferential.mvPolynomialBasis_repr_apply, map_smul,
      Finsupp.smul_apply, smul_eq_mul, X, Y] using h
  have hy : MvPolynomial.pderiv (1 : Fin 2) f = X := by
    have h := congrArg
      (fun ω : Ω => (KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2)).repr ω 1) hf
    simpa [KaehlerDifferential.mvPolynomialBasis_repr_apply, map_smul,
      Finsupp.smul_apply, smul_eq_mul, X, Y] using h
  have hc := MvPolynomial.pderiv_comm (0 : Fin 2) (1 : Fin 2) f
  rw [hy, hx] at hc
  have hOne : (1 : A) = 0 := by simpa [X] using hc
  exact one_ne_zero hOne

/-- The universal differential of `X²` is the nonconstant form `2X dX`. -/
example : KaehlerDifferential.D ℚ A (X ^ 2) =
    (2 * X) • KaehlerDifferential.D ℚ A X := by
  rw [pow_two, (KaehlerDifferential.D ℚ A).leibniz, two_mul, add_smul]

/-- The exact differential `d(X²)` vanishes in the ground-linear quotient `Ω¹/dA`. -/
example : kaehlerClass ℚ A (KaehlerDifferential.D ℚ A (X ^ 2)) = 0 :=
  differential_class_zero (X ^ 2)

/-- The form X dY represents a nonzero quotient class. -/
example : kaehlerClass ℚ A (X • KaehlerDifferential.D ℚ A Y) ≠ 0 :=
  xy_form_class_ne_zero

/-- In characteristic two, X dX represents a nonzero quotient class. -/
example :
    kaehlerClass (ZMod 2) (Polynomial (ZMod 2))
      ((Polynomial.X : Polynomial (ZMod 2)) •
        KaehlerDifferential.D (ZMod 2) (Polynomial (ZMod 2)) Polynomial.X) ≠ 0 := by
  intro hQ
  change (LinearMap.range
      (KaehlerDifferential.D (ZMod 2) (Polynomial (ZMod 2))).toLinearMap).mkQ
        ((Polynomial.X : Polynomial (ZMod 2)) •
          KaehlerDifferential.D (ZMod 2) (Polynomial (ZMod 2)) Polynomial.X) = 0 at hQ
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hQ
  obtain ⟨p, hp⟩ := hQ
  have hPoly : Polynomial.derivative p = (Polynomial.X : Polynomial (ZMod 2)) := by
    have hLeft : (KaehlerDifferential.polynomialEquiv (ZMod 2))
        ((KaehlerDifferential.D (ZMod 2) (Polynomial (ZMod 2))).toLinearMap p) =
        Polynomial.derivative p := KaehlerDifferential.polynomialEquiv_D (ZMod 2) p
    have hRight : (KaehlerDifferential.polynomialEquiv (ZMod 2))
        ((Polynomial.X : Polynomial (ZMod 2)) •
          KaehlerDifferential.D (ZMod 2) (Polynomial (ZMod 2)) Polynomial.X) =
        Polynomial.X := by
      have hSymm := KaehlerDifferential.polynomialEquiv_symm (ZMod 2)
        (Polynomial.X : Polynomial (ZMod 2))
      exact (congrArg (KaehlerDifferential.polynomialEquiv (ZMod 2)) hSymm).symm.trans
        ((KaehlerDifferential.polynomialEquiv (ZMod 2)).apply_symm_apply Polynomial.X)
    have h := congrArg (KaehlerDifferential.polynomialEquiv (ZMod 2)) hp
    exact hLeft.symm.trans (h.trans hRight)
  have hCoeff := congrArg (fun q : Polynomial (ZMod 2) => q.coeff 1) hPoly
  have hZero : (Polynomial.derivative p).coeff 1 = 0 :=
    (Polynomial.coeff_derivative p 1).trans
      ((congrArg (fun c : ZMod 2 => p.coeff 2 * c) (ZMod.natCast_self 2)).trans
        (mul_zero (p.coeff 2)))
  have hOne : (1 : ZMod 2) = 0 :=
    (Polynomial.coeff_X_one (R := ZMod 2)).symm.trans (hCoeff.symm.trans hZero)
  exact one_ne_zero hOne

end MathlibExtTest.KaehlerExactQuotient

end
