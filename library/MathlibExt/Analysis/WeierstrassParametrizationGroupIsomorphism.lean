/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.LinearAlgebra.Quotient.Defs
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassCurveUniformizationMetric

import MathlibExt.Analysis.WeierstrassAdditionTheorem
import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassPValues

/-!
# The Weierstrass parametrization is a group isomorphism

For a period pair `L` with lattice `Λ = ℤ ω₁ + ℤ ω₂`, Weierstrass function `℘` and
derivative `℘'`, the curve `E_L : y² = x³ - (g₂/4) x - g₃/4` is elliptic. The map
`Φ : ℂ → E_L(ℂ)` sending `z ∉ Λ` to `(℘(z), ℘'(z)/2)` and `z ∈ Λ` to the point at
infinity is a group homomorphism for the chord-and-tangent law, and induces an
additive equivalence `ℂ / Λ ≃+ E_L(ℂ)`.

## Main results

* `weierstrass_parametrization_group_isomorphism`:
  the Weierstrass parametrization is a group isomorphism.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106,
  Springer, 2009, Proposition VI.3.6, with the coordinate normalization `y = Y/2`.
* NIST Digital Library of Mathematical Functions, §23.10, equation 23.10.1
  (https://dlmf.nist.gov/23.10).
-/

namespace MathlibExt.Analysis.WeierstrassParametrizationGroupIsomorphismWanted

open scoped PeriodPair Topology

open Filter

open Classical in
/-- The Weierstrass parametrization as a map into Mathlib's points. -/
private noncomputable def Phi (L : PeriodPair) : ℂ → L.weierstrassCurve.toAffine.Point :=
  fun z =>
    if h : z ∈ L.lattice then 0
    else
      WeierstrassCurve.Affine.Point.some _ _
        ((L.weierstrassCurve.toAffine.equation_iff_nonsingular).mp
          (L.equation_weierstrassP_derivWeierstrassP z h))

open Classical in
/-- The parametrization sends lattice points to the point at infinity. -/
private theorem Phi_of_mem (L : PeriodPair) {z : ℂ} (h : z ∈ L.lattice) : Phi L z = 0 :=
  dite_eq_left h

open Classical in
/-- The parametrization sends `z ∉ Λ` to `(℘(z), ℘'(z)/2)`. -/
private theorem Phi_of_notMem (L : PeriodPair) {z : ℂ} (h : z ∉ L.lattice) :
    ∃ hh : L.weierstrassCurve.toAffine.Nonsingular (℘[L] z) (℘'[L] z / 2),
      Phi L z = WeierstrassCurve.Affine.Point.some (℘[L] z) (℘'[L] z / 2) hh :=
  ⟨_, dite_eq_right h⟩

/-- The coefficients of the Weierstrass curve of a period pair. -/
private theorem coeff_a₁ (L : PeriodPair) : L.weierstrassCurve.toAffine.a₁ = 0 := rfl

/-- The coefficients of the Weierstrass curve of a period pair. -/
private theorem coeff_a₂ (L : PeriodPair) : L.weierstrassCurve.toAffine.a₂ = 0 := rfl

/-- The coefficients of the Weierstrass curve of a period pair. -/
private theorem coeff_a₃ (L : PeriodPair) : L.weierstrassCurve.toAffine.a₃ = 0 := rfl

/-- The coefficients of the Weierstrass curve of a period pair. -/
private theorem coeff_a₄ (L : PeriodPair) : L.weierstrassCurve.toAffine.a₄ = -L.g₂ / 4 := rfl

/-- The coefficients of the Weierstrass curve of a period pair. -/
private theorem coeff_a₆ (L : PeriodPair) : L.weierstrassCurve.toAffine.a₆ = -L.g₃ / 4 := rfl

/-- Negation of the `Y`-coordinate on the Weierstrass curve of a period pair. -/
private theorem negY_eq (L : PeriodPair) (x y : ℂ) :
    L.weierstrassCurve.toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, coeff_a₁ L, coeff_a₃ L]

/-- The `X`-coordinate of a sum on the Weierstrass curve of a period pair. -/
private theorem addX_eq (L : PeriodPair) (x₁ x₂ ℓ : ℂ) :
    L.weierstrassCurve.toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  simp [WeierstrassCurve.Affine.addX, coeff_a₁ L, coeff_a₂ L]

/-- The `Y`-coordinate of a sum on the Weierstrass curve of a period pair. -/
private theorem addY_eq (L : PeriodPair) (x₁ x₂ y₁ ℓ : ℂ) :
    L.weierstrassCurve.toAffine.addY x₁ x₂ y₁ ℓ =
      ℓ * (x₁ - L.weierstrassCurve.toAffine.addX x₁ x₂ ℓ) - y₁ := by
  have h : L.weierstrassCurve.toAffine.addY x₁ x₂ y₁ ℓ =
      -(ℓ * (L.weierstrassCurve.toAffine.addX x₁ x₂ ℓ - x₁) + y₁) := by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, negY_eq L]
  rw [h]
  ring

/-- Points with equal coordinates are equal. -/
private theorem some_eq_some (L : PeriodPair) {x₁ x₂ y₁ y₂ : ℂ}
    {h₁ : L.weierstrassCurve.toAffine.Nonsingular x₁ y₁}
    {h₂ : L.weierstrassCurve.toAffine.Nonsingular x₂ y₂} (hx : x₁ = x₂) (hy : y₁ = y₂) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := by
  subst hx
  subst hy
  rfl

open Classical in
/-- The parametrization is periodic with respect to the lattice. -/
private theorem Phi_add_coe (L : PeriodPair) (z : ℂ) (l : L.lattice) :
    Phi L (z + l) = Phi L z := by
  by_cases h : z ∈ L.lattice
  · have h' : z + l ∈ L.lattice := add_mem h l.property
    rw [Phi_of_mem L h', Phi_of_mem L h]
  · have h' : z + l ∉ L.lattice := by
      intro hm
      apply h
      have hz : z = (z + l) - l := by simp
      rw [hz]
      exact sub_mem hm l.property
    obtain ⟨h₁, e₁⟩ := Phi_of_notMem L h'
    obtain ⟨h₂, e₂⟩ := Phi_of_notMem L h
    rw [e₁, e₂]
    refine some_eq_some L (L.weierstrassP_add_coe z l) ?_
    rw [L.derivWeierstrassP_add_coe z l]

open Classical in
/-- The parametrization is periodic with respect to the lattice. -/
private theorem Phi_add_mem (L : PeriodPair) (z w : ℂ) (h : w ∈ L.lattice) :
    Phi L (z + w) = Phi L z :=
  Phi_add_coe L z ⟨w, h⟩

open Classical in
/-- The parametrization sends negation to negation of points. -/
private theorem Phi_neg (L : PeriodPair) (z : ℂ) : Phi L (-z) = -Phi L z := by
  by_cases h : z ∈ L.lattice
  · have hn : -z ∈ L.lattice := neg_mem h
    rw [Phi_of_mem L hn, Phi_of_mem L h, neg_zero]
  · have hn : -z ∉ L.lattice := fun hm => h (by simpa using neg_mem hm)
    obtain ⟨h₁, e₁⟩ := Phi_of_notMem L hn
    obtain ⟨h₂, e₂⟩ := Phi_of_notMem L h
    rw [e₁, e₂, WeierstrassCurve.Affine.Point.neg_some]
    refine some_eq_some L (L.weierstrassP_neg z) ?_
    rw [L.derivWeierstrassP_neg, negY_eq L]
    ring

open Classical in
/-- The parametrization takes the same value at `z` and `w` iff `z - w ∈ Λ`. -/
private theorem Phi_eq_iff (L : PeriodPair) {z w : ℂ} :
    Phi L z = Phi L w ↔ z - w ∈ L.lattice := by
  by_cases hz : z ∈ L.lattice <;> by_cases hw : w ∈ L.lattice
  · simp only [Phi_of_mem L hz, Phi_of_mem L hw, true_iff]
    exact sub_mem hz hw
  · have e0 := Phi_of_mem L hz
    obtain ⟨h, e⟩ := Phi_of_notMem L hw
    rw [e0, e]
    exact iff_of_false (Ne.symm (WeierstrassCurve.Affine.Point.some_ne_zero h))
      (fun hmem => hw (by simpa using sub_mem hz hmem))
  · have e0 := Phi_of_mem L hw
    obtain ⟨h, e⟩ := Phi_of_notMem L hz
    rw [e, e0]
    exact iff_of_false (WeierstrassCurve.Affine.Point.some_ne_zero h)
      (fun hmem => hz (by simpa using add_mem hmem hw))
  · obtain ⟨h₁, e₁⟩ := Phi_of_notMem L hz
    obtain ⟨h₂, e₂⟩ := Phi_of_notMem L hw
    rw [e₁, e₂]
    constructor
    · intro heq
      obtain ⟨hP, hD⟩ := WeierstrassCurve.Affine.Point.some.inj heq
      rcases (L.weierstrassP_eq_weierstrassP_iff hz hw).1 hP with h | h
      · simpa using neg_mem h
      · have e := L.derivWeierstrassP_add_coe (-z) ⟨w + z, h⟩
        have hD' : L.derivWeierstrassP z = L.derivWeierstrassP w := by
          linear_combination 2 * hD
        rw [show -z + ((⟨w + z, h⟩ : L.lattice) : ℂ) = w by simp,
          L.derivWeierstrassP_neg, ← hD'] at e
        have h0 : L.derivWeierstrassP z = 0 := by linear_combination e / 2
        have h2z := (L.derivWeierstrassP_eq_zero_iff hz).1 h0
        rw [show z - w = 2 * z - (w + z) by ring]
        exact sub_mem h2z h
    · intro h
      have e1 := L.weierstrassP_sub_coe z ⟨z - w, h⟩
      have e2 := L.derivWeierstrassP_sub_coe z ⟨z - w, h⟩
      simp only [sub_sub_cancel] at e1 e2
      refine some_eq_some L e1.symm ?_
      rw [e2]

open Classical in
/-- The parametrization is surjective onto the points of the curve. -/
private theorem Phi_surjective (L : PeriodPair) : Function.Surjective (Phi L) := by
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, Phi_of_mem L L.lattice.zero_mem⟩
  · obtain ⟨z, hz, hzx⟩ := L.exists_weierstrassP_eq x
    have hsq : (L.derivWeierstrassP z / 2) ^ 2 = y ^ 2 := by
      have hde := L.derivWeierstrassP_sq z hz
      have heq := h.1
      rw [WeierstrassCurve.Affine.equation_iff] at heq
      rw [coeff_a₁ L, coeff_a₂ L, coeff_a₃ L, coeff_a₄ L, coeff_a₆ L] at heq
      rw [hzx] at hde
      linear_combination hde / 4 - heq
    have hnz : -z ∉ L.lattice := fun hm => hz (by simpa using neg_mem hm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · refine ⟨z, ?_⟩
      obtain ⟨hh, e⟩ := Phi_of_notMem L hz
      rw [e]
      exact some_eq_some L hzx h
    · refine ⟨-z, ?_⟩
      obtain ⟨hh, e⟩ := Phi_of_notMem L hnz
      rw [e]
      refine some_eq_some L ((L.weierstrassP_neg z).trans hzx) ?_
      have hy : -L.derivWeierstrassP z / 2 = y := by linear_combination -h
      rw [L.derivWeierstrassP_neg]
      exact hy

/-- The second derivative at `z ∉ Λ` where `℘'(z) ≠ 0`. -/
private theorem deriv_derivWeierstrassP (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice)
    (hne : L.derivWeierstrassP z ≠ 0) :
    deriv ℘'[L] z = 6 * (℘[L] z) ^ 2 - L.g₂ / 2 := by
  have hopen : IsOpen ((L.lattice : Set ℂ)ᶜ) := L.isClosed_lattice.isOpen_compl
  have heq : (fun u => (℘'[L] u) ^ 2) =ᶠ[𝓝 z]
      (fun u => 4 * (℘[L] u) ^ 3 - L.g₂ * ℘[L] u - L.g₃) := by
    filter_upwards [hopen.mem_nhds hz] with u hu
    exact L.derivWeierstrassP_sq u hu
  have hderiv := heq.deriv_eq
  have hL : DifferentiableAt ℂ ℘'[L] z :=
    (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt
  have hP : DifferentiableAt ℂ ℘[L] z :=
    (L.analyticOnNhd_weierstrassP z hz).differentiableAt
  have hP' : deriv ℘[L] z = ℘'[L] z := congrFun L.deriv_weierstrassP z
  have dPow3 : DifferentiableAt ℂ (fun u => (℘[L] u) ^ 3) z := hP.fun_pow 3
  have d4 : DifferentiableAt ℂ (fun u => 4 * (℘[L] u) ^ 3) z := dPow3.const_mul 4
  have dG : DifferentiableAt ℂ (fun u => L.g₂ * ℘[L] u) z := hP.const_mul _
  have dF : DifferentiableAt ℂ (fun u => 4 * (℘[L] u) ^ 3 - L.g₂ * ℘[L] u) z :=
    d4.sub dG
  have dC : DifferentiableAt ℂ (fun _ => L.g₃) z := differentiableAt_const _
  rw [deriv_fun_pow hL 2, deriv_fun_sub dF dC, deriv_fun_sub d4 dG,
    deriv_const_mul_field 4, deriv_fun_pow hP 3, deriv_const_mul_field _, hP',
    deriv_const] at hderiv
  have key : 2 * L.derivWeierstrassP z *
      (deriv ℘'[L] z - (6 * (℘[L] z) ^ 2 - L.g₂ / 2)) = 0 := by
    linear_combination hderiv
  have hq0 : 2 * L.derivWeierstrassP z ≠ 0 := mul_ne_zero two_ne_zero hne
  have hsub := (mul_eq_zero.mp key).resolve_left hq0
  exact sub_eq_zero.1 hsub

/-- Distinct `℘`-values for the chord case. -/
private theorem weierstrassP_ne (L : PeriodPair) (z w : ℂ)
    (hw : w ∉ L.lattice) (hz : z ∉ L.lattice)
    (hadd : z + w ∉ L.lattice) (hsub : z - w ∉ L.lattice) :
    ℘[L] z - ℘[L] w ≠ 0 := by
  intro heq
  rcases (L.weierstrassP_eq_weierstrassP_iff hz hw).1 (sub_eq_zero.1 heq) with h | h
  · apply hsub
    have e : z - w = -(w - z) := by ring
    rw [e]
    exact neg_mem h
  · apply hadd
    rw [add_comm]
    exact h

/-- The `Y`-coordinate of the chord addition formula, when `℘'(w) ≠ 0`. -/
private theorem derivWeierstrassP_add_of_ne (L : PeriodPair) (z w : ℂ)
    (hw : w ∉ L.lattice) (hz : z ∉ L.lattice)
    (hadd : z + w ∉ L.lattice) (hsub : z - w ∉ L.lattice)
    (hne : L.derivWeierstrassP w ≠ 0) :
    L.derivWeierstrassP (z + w) =
      -(((℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w)) * ℘[L] (z + w) +
        (℘'[L] z - ((℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w)) * ℘[L] z)) := by
  have hPw := weierstrassP_ne L z w hw hz hadd hsub
  set A := (℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w) with hAdef
  set A' := deriv (fun v => (℘'[L] z - ℘'[L] v) / (℘[L] z - ℘[L] v)) w with hA'def
  clear_value A A'
  have h1 : A * (℘[L] z - ℘[L] w) = ℘'[L] z - ℘'[L] w := by
    rw [hAdef]
    exact div_mul_cancel₀ _ hPw
  have hLw : DifferentiableAt ℂ ℘'[L] w :=
    (L.analyticOnNhd_derivWeierstrassP w hw).differentiableAt
  have hPw' : DifferentiableAt ℂ ℘[L] w :=
    (L.analyticOnNhd_weierstrassP w hw).differentiableAt
  have hDw : (fun v => ℘[L] z - ℘[L] v) w ≠ 0 := hPw
  have dN : DifferentiableAt ℂ (fun v => ℘'[L] z - ℘'[L] v) w :=
    (differentiableAt_const _).sub hLw
  have dD : DifferentiableAt ℂ (fun v => ℘[L] z - ℘[L] v) w :=
    (differentiableAt_const _).sub hPw'
  have hNderiv : deriv (fun v => ℘'[L] z - ℘'[L] v) w =
      -(6 * (℘[L] w) ^ 2 - L.g₂ / 2) := by
    rw [deriv_fun_sub (differentiableAt_const _) hLw, deriv_const,
      deriv_derivWeierstrassP L w hw hne]
    ring
  have hP'w : deriv ℘[L] w = ℘'[L] w := congrFun L.deriv_weierstrassP w
  have hDderiv : deriv (fun v => ℘[L] z - ℘[L] v) w = -℘'[L] w := by
    rw [deriv_fun_sub (differentiableAt_const _) hPw', deriv_const, hP'w]
    ring
  have hQderiv : A' = (-(6 * (℘[L] w) ^ 2 - L.g₂ / 2) * (℘[L] z - ℘[L] w) -
      (℘'[L] z - ℘'[L] w) * -℘'[L] w) / (℘[L] z - ℘[L] w) ^ 2 := by
    rw [hA'def, deriv_fun_div dN dD hDw, hNderiv, hDderiv]
  have hA'mul : A' * (℘[L] z - ℘[L] w) ^ 2 =
      -(6 * (℘[L] w) ^ 2 - L.g₂ / 2) * (℘[L] z - ℘[L] w) -
        (℘'[L] z - ℘'[L] w) * -℘'[L] w := by
    rw [hQderiv]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hPw)
  have hM : A' * (℘[L] z - ℘[L] w) = -(6 * (℘[L] w) ^ 2 - L.g₂ / 2) + A * ℘'[L] w := by
    have hNUM : -(6 * (℘[L] w) ^ 2 - L.g₂ / 2) * (℘[L] z - ℘[L] w) -
          (℘'[L] z - ℘'[L] w) * -℘'[L] w =
        (℘[L] z - ℘[L] w) * (-(6 * (℘[L] w) ^ 2 - L.g₂ / 2) + A * ℘'[L] w) := by
      linear_combination -(℘'[L] w) * h1
    have hM0 : (℘[L] z - ℘[L] w) * (A' * (℘[L] z - ℘[L] w) -
        (-(6 * (℘[L] w) ^ 2 - L.g₂ / 2) + A * ℘'[L] w)) = 0 := by
      linear_combination hA'mul + hNUM
    have hM1 := (mul_eq_zero.mp hM0).resolve_left hPw
    exact sub_eq_zero.1 hM1
  have hdez := L.derivWeierstrassP_sq z hz
  have hdew := L.derivWeierstrassP_sq w hw
  have key : A * (℘'[L] z + ℘'[L] w) =
      4 * ((℘[L] z) ^ 2 + ℘[L] z * ℘[L] w + (℘[L] w) ^ 2) - L.g₂ := by
    have h2 : (℘'[L] z - ℘'[L] w) * (℘'[L] z + ℘'[L] w) =
        (℘[L] z - ℘[L] w) *
          (4 * ((℘[L] z) ^ 2 + ℘[L] z * ℘[L] w + (℘[L] w) ^ 2) - L.g₂) := by
      linear_combination hdez - hdew
    have h3 : (A * (℘'[L] z + ℘'[L] w)) * (℘[L] z - ℘[L] w) =
        (4 * ((℘[L] z) ^ 2 + ℘[L] z * ℘[L] w + (℘[L] w) ^ 2) - L.g₂) *
          (℘[L] z - ℘[L] w) := by
      linear_combination (℘'[L] z + ℘'[L] w) * h1 + h2
    exact mul_right_cancel₀ hPw h3
  have hΛ : IsOpen ((L.lattice : Set ℂ)ᶜ) := L.isClosed_lattice.isOpen_compl
  have hcontP : ContinuousAt ℘[L] w :=
    (L.analyticOnNhd_weierstrassP w hw).continuousAt
  have heq : (fun v => ℘[L] (z + v)) =ᶠ[𝓝 w]
      (fun v => 1 / 4 * ((℘'[L] z - ℘'[L] v) / (℘[L] z - ℘[L] v)) ^ 2 - ℘[L] z -
        ℘[L] v) := by
    have h1e : ∀ᶠ v in 𝓝 w, v ∉ L.lattice := hΛ.mem_nhds hw
    have hcon1 : Continuous fun v => z + v := by fun_prop
    have h2e : ∀ᶠ v in 𝓝 w, z + v ∉ L.lattice :=
      (hΛ.preimage hcon1).mem_nhds hadd
    have hcon2 : Continuous fun v => z - v := by fun_prop
    have h3e : ∀ᶠ v in 𝓝 w, z - v ∉ L.lattice :=
      (hΛ.preimage hcon2).mem_nhds hsub
    filter_upwards [h1e, h2e, h3e] with v hv1 hv2 hv3
    exact MathlibExt.Analysis.WeierstrassAdditionTheoremWanted.weierstrass_addition_theorem
      L z v hv1 hz hv2 hv3
  have hderiv := heq.deriv_eq
  have hFderiv : deriv (fun v => ℘[L] (z + v)) w = ℘'[L] (z + w) := by
    have hFw : DifferentiableAt ℂ (fun v => z + v) w := by fun_prop
    have hPzw : DifferentiableAt ℂ ℘[L] (z + w) :=
      (L.analyticOnNhd_weierstrassP (z + w) hadd).differentiableAt
    have hinner : deriv (fun v => z + v) w = 1 := by
      have h := (hasDerivAt_id w).const_add z
      exact h.deriv
    have hcomp := deriv_comp (h₂ := ℘[L]) (h := fun v => z + v) (x := w) hPzw hFw
    rw [congrFun L.deriv_weierstrassP (z + w), hinner, mul_one] at hcomp
    exact hcomp
  have hGderiv : deriv (fun v => 1 / 4 * ((℘'[L] z - ℘'[L] v) / (℘[L] z - ℘[L] v)) ^ 2 -
      ℘[L] z - ℘[L] v) w = (1 / 2) * A * A' - ℘'[L] w := by
    have dQ : DifferentiableAt ℂ
        (fun v => (℘'[L] z - ℘'[L] v) / (℘[L] z - ℘[L] v)) w := dN.fun_div dD hDw
    have dQ2 : DifferentiableAt ℂ
        (fun v => ((℘'[L] z - ℘'[L] v) / (℘[L] z - ℘[L] v)) ^ 2) w := dQ.fun_pow 2
    have d14 : DifferentiableAt ℂ
        (fun v => 1 / 4 * ((℘'[L] z - ℘'[L] v) / (℘[L] z - ℘[L] v)) ^ 2) w :=
      dQ2.const_mul _
    have dS : DifferentiableAt ℂ
        (fun v => 1 / 4 * ((℘'[L] z - ℘'[L] v) / (℘[L] z - ℘[L] v)) ^ 2 - ℘[L] z) w :=
      d14.sub (differentiableAt_const _)
    rw [deriv_fun_sub dS hPw', deriv_fun_sub d14 (differentiableAt_const _),
      deriv_const_mul_field, deriv_fun_pow dQ 2, deriv_const, hP'w, ← hAdef, ← hA'def]
    ring
  rw [hFderiv, hGderiv] at hderiv
  have hadd_thm : ℘[L] (z + w) = 1 / 4 * A ^ 2 - ℘[L] z - ℘[L] w := by
    have h := MathlibExt.Analysis.WeierstrassAdditionTheoremWanted.weierstrass_addition_theorem
      L z w hw hz hadd hsub
    rwa [← hAdef] at h
  have hmain : 4 * (℘[L] z - ℘[L] w) *
      (L.derivWeierstrassP (z + w) -
        (-(A * ℘[L] (z + w) + (℘'[L] z - A * ℘[L] z)))) = 0 := by
    linear_combination 4 * (℘[L] z - ℘[L] w) * hderiv + 2 * A * hM + A * key +
      (A ^ 2 - 4 * (℘[L] z - ℘[L] w)) * h1 + 4 * (℘[L] z - ℘[L] w) * A * hadd_thm
  have hcancel : L.derivWeierstrassP (z + w) -
      (-(A * ℘[L] (z + w) + (℘'[L] z - A * ℘[L] z))) = 0 :=
    (mul_eq_zero.mp hmain).resolve_left (mul_ne_zero (by norm_num) hPw)
  linear_combination hcancel

/-- The `Y`-coordinate of the chord addition formula. -/
private theorem derivWeierstrassP_add (L : PeriodPair) (z w : ℂ)
    (hw : w ∉ L.lattice) (hz : z ∉ L.lattice)
    (hadd : z + w ∉ L.lattice) (hsub : z - w ∉ L.lattice) :
    L.derivWeierstrassP (z + w) =
      -(((℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w)) * ℘[L] (z + w) +
        (℘'[L] z - ((℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w)) * ℘[L] z)) := by
  by_cases hnew : L.derivWeierstrassP w ≠ 0
  · exact derivWeierstrassP_add_of_ne L z w hw hz hadd hsub hnew
  · push Not at hnew
    by_cases hnez : L.derivWeierstrassP z ≠ 0
    · have hsub' : w - z ∉ L.lattice := by
        intro hm
        apply hsub
        have e : z - w = -(w - z) := by ring
        rw [e]
        exact neg_mem hm
      have hadd' : w + z ∉ L.lattice := by
        rw [add_comm]
        exact hadd
      have hswap := derivWeierstrassP_add_of_ne L w z hz hw hadd' hsub' hnez
      have ha : (℘'[L] w - ℘'[L] z) / (℘[L] w - ℘[L] z) =
          (℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w) := by
        rw [show ℘'[L] w - ℘'[L] z = -((℘'[L] z - ℘'[L] w)) by ring,
          show ℘[L] w - ℘[L] z = -((℘[L] z - ℘[L] w)) by ring, neg_div_neg_eq]
      rw [add_comm w z, ha] at hswap
      have h1 : ((℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w)) * (℘[L] z - ℘[L] w) =
          ℘'[L] z - ℘'[L] w :=
        div_mul_cancel₀ _ (weierstrassP_ne L z w hw hz hadd hsub)
      linear_combination hswap - h1
    · push Not at hnez
      have hPw := weierstrassP_ne L z w hw hz hadd hsub
      have ha0 : (℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w) = 0 := by
        simp [hnez, hnew]
      have h2z : 2 * z ∈ L.lattice := (L.derivWeierstrassP_eq_zero_iff hz).1 hnez
      have h2w : 2 * w ∈ L.lattice := (L.derivWeierstrassP_eq_zero_iff hw).1 hnew
      have h0 : L.derivWeierstrassP (z + w) = 0 := by
        apply (L.derivWeierstrassP_eq_zero_iff hadd).2
        have e : 2 * (z + w) = 2 * z + 2 * w := by ring
        rw [e]
        exact add_mem h2z h2w
      rw [ha0, hnez]
      linear_combination h0

/-- The derivative is nonzero off the lattice when doubling stays off the lattice. -/
private theorem derivWeierstrassP_ne_zero (L : PeriodPair) (z : ℂ)
    (hz : z ∉ L.lattice) (h2z : z + z ∉ L.lattice) : ℘'[L] z ≠ 0 := by
  intro h0
  apply h2z
  have h2 := (L.derivWeierstrassP_eq_zero_iff hz).1 h0
  simpa [two_mul] using h2

/-- The `X`-coordinate of the duplication formula. -/
private theorem weierstrassP_double (L : PeriodPair) (z : ℂ)
    (hz : z ∉ L.lattice) (h2z : z + z ∉ L.lattice) :
    ℘[L] (z + z) =
      1 / 4 * (((6 * (℘[L] z) ^ 2 - L.g₂ / 2) / ℘'[L] z) ^ 2) - 2 * ℘[L] z := by
  have hne : L.derivWeierstrassP z ≠ 0 := derivWeierstrassP_ne_zero L z hz h2z
  have hLz : DifferentiableAt ℂ ℘'[L] z :=
    (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt
  have hPz : DifferentiableAt ℂ ℘[L] z :=
    (L.analyticOnNhd_weierstrassP z hz).differentiableAt
  have hP'z : deriv ℘[L] z = ℘'[L] z := congrFun L.deriv_weierstrassP z
  have hP'' : deriv ℘'[L] z = 6 * (℘[L] z) ^ 2 - L.g₂ / 2 :=
    deriv_derivWeierstrassP L z hz hne
  have h1 : HasDerivAt ℘'[L] (deriv ℘'[L] z) z := hLz.hasDerivAt
  have h2 : HasDerivAt ℘[L] (℘'[L] z) z := by
    have hh := hPz.hasDerivAt
    rwa [hP'z] at hh
  have t1 : Tendsto (slope ℘'[L] z) (𝓝[≠] z) (𝓝 (deriv ℘'[L] z)) := h1.tendsto_slope
  have t2 : Tendsto (slope ℘[L] z) (𝓝[≠] z) (𝓝 (℘'[L] z)) := h2.tendsto_slope
  have tQ : Tendsto (fun v => slope ℘'[L] z v / slope ℘[L] z v) (𝓝[≠] z)
      (𝓝 (((6 * (℘[L] z) ^ 2 - L.g₂ / 2) / ℘'[L] z))) := by
    have h := t1.div t2 hne
    rwa [hP''] at h
  have hQeq : (fun v => (℘'[L] z - ℘'[L] v) / (℘[L] z - ℘[L] v)) =ᶠ[𝓝[≠] z]
      (fun v => slope ℘'[L] z v / slope ℘[L] z v) := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hvz : v - z ≠ 0 := sub_ne_zero.mpr hv
    simp only [slope_def_field]
    have hc : ((℘'[L] v - ℘'[L] z) / (v - z)) / (((℘[L] v - ℘[L] z)) / (v - z))
        = (℘'[L] v - ℘'[L] z) / (℘[L] v - ℘[L] z) := by
      field_simp
    rw [hc, show ℘'[L] v - ℘'[L] z = -((℘'[L] z - ℘'[L] v)) by ring,
      show ℘[L] v - ℘[L] z = -((℘[L] z - ℘[L] v)) by ring, neg_div_neg_eq]
  have hQlim : Tendsto (fun v => (℘'[L] z - ℘'[L] v) / (℘[L] z - ℘[L] v)) (𝓝[≠] z)
      (𝓝 (((6 * (℘[L] z) ^ 2 - L.g₂ / 2) / ℘'[L] z))) :=
    tQ.congr' hQeq.symm
  have hRlim : Tendsto (fun v => 1 / 4 * (((℘'[L] z - ℘'[L] v) / (℘[L] z - ℘[L] v)) ^ 2) -
      ℘[L] z - ℘[L] v) (𝓝[≠] z)
      (𝓝 (1 / 4 * (((6 * (℘[L] z) ^ 2 - L.g₂ / 2) / ℘'[L] z) ^ 2) - ℘[L] z -
        ℘[L] z)) := by
    have hQ2 := hQlim.pow 2
    have hQ14 := hQ2.const_mul (1 / 4)
    have hcz : Tendsto (fun _ => ℘[L] z) (𝓝[≠] z) (𝓝 (℘[L] z)) := tendsto_const_nhds
    have hsub1 := hQ14.sub hcz
    have hPcont : Tendsto ℘[L] (𝓝[≠] z) (𝓝 (℘[L] z)) :=
      ((L.analyticOnNhd_weierstrassP z hz).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    exact hsub1.sub hPcont
  have hFlim : Tendsto (fun v => ℘[L] (z + v)) (𝓝[≠] z) (𝓝 (℘[L] (z + z))) := by
    have hC : ContinuousAt (fun v => ℘[L] (z + v)) z := by
      have h1c : ContinuousAt (fun v => z + v) z := by fun_prop
      have h2c : ContinuousAt ℘[L] (z + z) :=
        (L.analyticOnNhd_weierstrassP (z + z) h2z).continuousAt
      exact h2c.comp h1c
    exact hC.tendsto.mono_left nhdsWithin_le_nhds
  have hevFR : (fun v => ℘[L] (z + v)) =ᶠ[𝓝[≠] z]
      (fun v => 1 / 4 * (((℘'[L] z - ℘'[L] v) / (℘[L] z - ℘[L] v)) ^ 2) - ℘[L] z -
        ℘[L] v) := by
    have hΛ : IsOpen ((L.lattice : Set ℂ)ᶜ) := L.isClosed_lattice.isOpen_compl
    have h1e : ∀ᶠ v in 𝓝 z, v ∉ L.lattice := hΛ.mem_nhds hz
    have hcon1 : Continuous fun v => z + v := by fun_prop
    have h2e : ∀ᶠ v in 𝓝 z, z + v ∉ L.lattice := (hΛ.preimage hcon1).mem_nhds h2z
    have hcon3 : Continuous fun v => z - v := by fun_prop
    have htz : Tendsto (fun v => z - v) (𝓝 z) (𝓝 0) := by
      have hh := hcon3.tendsto (x := z)
      simpa using hh
    have h3e0 : ∀ᶠ v in 𝓝 z, z - v ∉ ((L.lattice : Set ℂ) \ {0}) :=
      htz.eventually (L.compl_lattice_sdiff_singleton_mem_nhds 0)
    filter_upwards [h1e.filter_mono nhdsWithin_le_nhds,
      h2e.filter_mono nhdsWithin_le_nhds, h3e0.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with v hv1 hv2 hv3 hvz
    have hv3' : z - v ∉ L.lattice := by
      by_contra hm
      have hmem0 : z - v ∈ ({0} : Set ℂ) := by
        by_contra hcon
        exact hv3 ⟨hm, hcon⟩
      have h0eq : z - v = 0 := Set.mem_singleton_iff.1 hmem0
      have hvz' : v = z := (sub_eq_zero.1 h0eq).symm
      exact hvz (Set.mem_singleton_iff.2 hvz')
    exact MathlibExt.Analysis.WeierstrassAdditionTheoremWanted.weierstrass_addition_theorem
      L z v hv1 hz hv2 hv3'
  have huniq := tendsto_nhds_unique hFlim (hRlim.congr' hevFR.symm)
  linear_combination huniq

/-- The `Y`-coordinate of the duplication formula. -/
private theorem derivWeierstrassP_double (L : PeriodPair) (z : ℂ)
    (hz : z ∉ L.lattice) (h2z : z + z ∉ L.lattice) :
    L.derivWeierstrassP (z + z) =
      -(((6 * (℘[L] z) ^ 2 - L.g₂ / 2) / ℘'[L] z) * ℘[L] (z + z) +
        (℘'[L] z - ((6 * (℘[L] z) ^ 2 - L.g₂ / 2) / ℘'[L] z) * ℘[L] z)) := by
  have hne : L.derivWeierstrassP z ≠ 0 := derivWeierstrassP_ne_zero L z hz h2z
  set A := (6 * (℘[L] z) ^ 2 - L.g₂ / 2) / ℘'[L] z with hAdef
  set A' := deriv (fun u => (6 * (℘[L] u) ^ 2 - L.g₂ / 2) / ℘'[L] u) z with hA'def
  clear_value A A'
  have hA : A * ℘'[L] z = 6 * (℘[L] z) ^ 2 - L.g₂ / 2 := by
    rw [hAdef]
    exact div_mul_cancel₀ _ hne
  have hLz : DifferentiableAt ℂ ℘'[L] z :=
    (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt
  have hPz : DifferentiableAt ℂ ℘[L] z :=
    (L.analyticOnNhd_weierstrassP z hz).differentiableAt
  have hP'z : deriv ℘[L] z = ℘'[L] z := congrFun L.deriv_weierstrassP z
  have hP'' : deriv ℘'[L] z = 6 * (℘[L] z) ^ 2 - L.g₂ / 2 :=
    deriv_derivWeierstrassP L z hz hne
  have dN : DifferentiableAt ℂ (fun u => 6 * (℘[L] u) ^ 2 - L.g₂ / 2) z :=
    ((hPz.fun_pow 2).const_mul 6).sub_const _
  have dD : DifferentiableAt ℂ ℘'[L] z := hLz
  have hNderiv : deriv (fun u => 6 * (℘[L] u) ^ 2 - L.g₂ / 2) z =
      12 * ℘[L] z * ℘'[L] z := by
    rw [deriv_fun_sub ((hPz.fun_pow 2).const_mul 6) (differentiableAt_const _),
      deriv_const_mul_field, deriv_fun_pow hPz 2, deriv_const, hP'z]
    ring
  have hA'val : A' = (12 * ℘[L] z * ℘'[L] z * ℘'[L] z -
      (6 * (℘[L] z) ^ 2 - L.g₂ / 2) * (6 * (℘[L] z) ^ 2 - L.g₂ / 2)) /
      (℘'[L] z) ^ 2 := by
    rw [hA'def, deriv_fun_div dN dD hne, hNderiv, hP'']
  have hA'mul : A' * (℘'[L] z) ^ 2 = 12 * ℘[L] z * (℘'[L] z) ^ 2 -
      (6 * (℘[L] z) ^ 2 - L.g₂ / 2) ^ 2 := by
    rw [hA'val, div_mul_cancel₀ _ (pow_ne_zero 2 hne)]
    ring
  have hkey : A' + A ^ 2 - 12 * ℘[L] z = 0 := by
    have hkey0 : (℘'[L] z) ^ 2 * (A' + A ^ 2 - 12 * ℘[L] z) = 0 := by
      linear_combination hA'mul + (A * ℘'[L] z + (6 * (℘[L] z) ^ 2 - L.g₂ / 2)) * hA
    exact (mul_eq_zero.mp hkey0).resolve_left (pow_ne_zero 2 hne)
  have hΛ : IsOpen ((L.lattice : Set ℂ)ᶜ) := L.isClosed_lattice.isOpen_compl
  have heq : (fun u => ℘[L] (u + u)) =ᶠ[𝓝 z]
      (fun u => 1 / 4 * (((6 * (℘[L] u) ^ 2 - L.g₂ / 2) / ℘'[L] u) ^ 2) -
        2 * ℘[L] u) := by
    have h1e : ∀ᶠ u in 𝓝 z, u ∉ L.lattice := hΛ.mem_nhds hz
    have hcon1 : Continuous fun u : ℂ => u + u := by fun_prop
    have h2e : ∀ᶠ u in 𝓝 z, u + u ∉ L.lattice := (hΛ.preimage hcon1).mem_nhds h2z
    filter_upwards [h1e, h2e] with u hu1 hu2
    exact weierstrassP_double L u hu1 hu2
  have hderiv := heq.deriv_eq
  have hFderiv : deriv (fun u => ℘[L] (u + u)) z = 2 * ℘'[L] (z + z) := by
    have hFu : DifferentiableAt ℂ (fun u : ℂ => u + u) z := by fun_prop
    have hPzz : DifferentiableAt ℂ ℘[L] (z + z) :=
      (L.analyticOnNhd_weierstrassP (z + z) h2z).differentiableAt
    have hinner : deriv (fun u => u + u) z = 2 := by
      have h1 : HasDerivAt (fun u : ℂ => u) 1 z := hasDerivAt_id z
      have h2 : HasDerivAt (fun u : ℂ => u + u) (1 + 1) z := h1.add h1
      exact h2.deriv.trans (by norm_num)
    have hcomp := deriv_comp (h₂ := ℘[L]) (h := fun u => u + u) (x := z) hPzz hFu
    rw [congrFun L.deriv_weierstrassP (z + z), hinner, mul_comm] at hcomp
    exact hcomp
  have hGderiv : deriv (fun u => 1 / 4 * (((6 * (℘[L] u) ^ 2 - L.g₂ / 2) / ℘'[L] u) ^ 2) -
      2 * ℘[L] u) z = (1 / 2) * A * A' - 2 * ℘'[L] z := by
    have dQ : DifferentiableAt ℂ
        (fun u => (6 * (℘[L] u) ^ 2 - L.g₂ / 2) / ℘'[L] u) z := dN.fun_div dD hne
    have dQ2 : DifferentiableAt ℂ
        (fun u => ((6 * (℘[L] u) ^ 2 - L.g₂ / 2) / ℘'[L] u) ^ 2) z := dQ.fun_pow 2
    have d14 : DifferentiableAt ℂ
        (fun u => 1 / 4 * (((6 * (℘[L] u) ^ 2 - L.g₂ / 2) / ℘'[L] u) ^ 2)) z :=
      dQ2.const_mul _
    have d2 : DifferentiableAt ℂ (fun u => 2 * ℘[L] u) z := hPz.const_mul _
    rw [deriv_fun_sub d14 d2, deriv_const_mul_field, deriv_fun_pow dQ 2,
      deriv_const_mul_field, hP'z, ← hAdef, ← hA'def]
    ring
  rw [hFderiv, hGderiv] at hderiv
  have hX : ℘[L] (z + z) = 1 / 4 * A ^ 2 - 2 * ℘[L] z := by
    have h := weierstrassP_double L z hz h2z
    rwa [← hAdef] at h
  have hmain : 4 * (L.derivWeierstrassP (z + z) -
      (-(A * ℘[L] (z + z) + (℘'[L] z - A * ℘[L] z)))) = 0 := by
    linear_combination 2 * hderiv + 4 * A * hX + A * hkey
  have hcancel : L.derivWeierstrassP (z + z) -
      (-(A * ℘[L] (z + z) + (℘'[L] z - A * ℘[L] z))) = 0 :=
    (mul_eq_zero.mp hmain).resolve_left (by norm_num)
  linear_combination hcancel

open Classical in
/-- The parametrization preserves addition in the chord case. -/
private theorem Phi_add_chord (L : PeriodPair) (z w : ℂ)
    (hw : w ∉ L.lattice) (hz : z ∉ L.lattice)
    (hadd : z + w ∉ L.lattice) (hsub : z - w ∉ L.lattice) :
    Phi L (z + w) = Phi L z + Phi L w := by
  have hmem : ℘[L] z ≠ ℘[L] w :=
    sub_ne_zero.mp (weierstrassP_ne L z w hw hz hadd hsub)
  have hxy : ¬(℘[L] z = ℘[L] w ∧
      ℘'[L] z / 2 = L.weierstrassCurve.toAffine.negY (℘[L] w) (℘'[L] w / 2)) :=
    fun h => hmem h.left
  set A := (℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w) with hAdef
  clear_value A
  have hX : ℘[L] (z + w) = 1 / 4 * A ^ 2 - ℘[L] z - ℘[L] w := by
    have h := MathlibExt.Analysis.WeierstrassAdditionTheoremWanted.weierstrass_addition_theorem
      L z w hw hz hadd hsub
    rwa [← hAdef] at h
  have hY := derivWeierstrassP_add L z w hw hz hadd hsub
  rw [← hAdef] at hY
  have hℓ : L.weierstrassCurve.toAffine.slope (℘[L] z) (℘[L] w)
      (℘'[L] z / 2) (℘'[L] w / 2) = A / 2 := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hmem, hAdef]
    have hne : ℘[L] z - ℘[L] w ≠ 0 := sub_ne_zero.mpr hmem
    field_simp
  obtain ⟨h₁, e₁⟩ := Phi_of_notMem L hadd
  obtain ⟨h₂, e₂⟩ := Phi_of_notMem L hz
  obtain ⟨h₃, e₃⟩ := Phi_of_notMem L hw
  rw [e₁, e₂, e₃, WeierstrassCurve.Affine.Point.add_some hxy]
  have hx_match : (L.weierstrassCurve.toAffine.addX (℘[L] z) (℘[L] w)
      (L.weierstrassCurve.toAffine.slope (℘[L] z) (℘[L] w)
        (℘'[L] z / 2) (℘'[L] w / 2))) = ℘[L] (z + w) := by
    rw [addX_eq L, hℓ, hX]
    ring
  have hy_match : ℘'[L] (z + w) / 2 = L.weierstrassCurve.toAffine.addY
      (℘[L] z) (℘[L] w) (℘'[L] z / 2)
      (L.weierstrassCurve.toAffine.slope (℘[L] z) (℘[L] w)
        (℘'[L] z / 2) (℘'[L] w / 2)) := by
    rw [addY_eq L, hx_match, hℓ]
    linear_combination hY / 2
  exact some_eq_some L hx_match.symm hy_match

open Classical in
/-- The parametrization preserves doubling. -/
private theorem Phi_double (L : PeriodPair) (z : ℂ)
    (hz : z ∉ L.lattice) (h2z : z + z ∉ L.lattice) :
    Phi L (z + z) = Phi L z + Phi L z := by
  have hne : ℘'[L] z ≠ 0 := derivWeierstrassP_ne_zero L z hz h2z
  have hyne : ℘'[L] z / 2 ≠
      L.weierstrassCurve.toAffine.negY (℘[L] z) (℘'[L] z / 2) := by
    rw [negY_eq L]
    intro h
    apply hne
    linear_combination h
  have hxy : ¬(℘[L] z = ℘[L] z ∧
      ℘'[L] z / 2 = L.weierstrassCurve.toAffine.negY (℘[L] z) (℘'[L] z / 2)) :=
    fun h => hyne h.right
  set M := (6 * (℘[L] z) ^ 2 - L.g₂ / 2) / ℘'[L] z with hMdef
  clear_value M
  have hX := weierstrassP_double L z hz h2z
  rw [← hMdef] at hX
  have hY := derivWeierstrassP_double L z hz h2z
  rw [← hMdef] at hY
  have hℓ : L.weierstrassCurve.toAffine.slope (℘[L] z) (℘[L] z)
      (℘'[L] z / 2) (℘'[L] z / 2) = M / 2 := by
    have hden : ℘'[L] z / 2 - -(℘'[L] z / 2) = ℘'[L] z := by ring
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne, coeff_a₁ L, coeff_a₂ L,
      coeff_a₄ L, negY_eq L, hden, hMdef]
    field_simp
    ring
  obtain ⟨h₁, e₁⟩ := Phi_of_notMem L h2z
  obtain ⟨h₂, e₂⟩ := Phi_of_notMem L hz
  rw [e₁, e₂, WeierstrassCurve.Affine.Point.add_some hxy]
  have hx_match : (L.weierstrassCurve.toAffine.addX (℘[L] z) (℘[L] z)
      (L.weierstrassCurve.toAffine.slope (℘[L] z) (℘[L] z)
        (℘'[L] z / 2) (℘'[L] z / 2))) = ℘[L] (z + z) := by
    rw [addX_eq L, hℓ, hX]
    ring
  have hy_match : ℘'[L] (z + z) / 2 = L.weierstrassCurve.toAffine.addY
      (℘[L] z) (℘[L] z) (℘'[L] z / 2)
      (L.weierstrassCurve.toAffine.slope (℘[L] z) (℘[L] z)
        (℘'[L] z / 2) (℘'[L] z / 2)) := by
    rw [addY_eq L, hx_match, hℓ]
    linear_combination hY / 2
  exact some_eq_some L hx_match.symm hy_match

open Classical in
/-- The parametrization is a homomorphism. -/
private theorem Phi_add (L : PeriodPair) (z w : ℂ) :
    Phi L (z + w) = Phi L z + Phi L w := by
  by_cases hw : w ∈ L.lattice
  · rw [Phi_add_mem L z w hw, Phi_of_mem L hw, add_zero]
  · by_cases hz : z ∈ L.lattice
    · rw [add_comm z w, Phi_add_mem L w z hz, Phi_of_mem L hz, zero_add]
    · by_cases hadd : z + w ∈ L.lattice
      · have e0 : Phi L (z + w) = 0 := Phi_of_mem L hadd
        have e2 : Phi L w = Phi L (-z) := by
          have e : w = -z + (z + w) := by ring
          rw [e]
          exact Phi_add_mem L (-z) (z + w) hadd
        rw [e0, e2, Phi_neg L z, add_neg_cancel]
      · by_cases hsub : z - w ∈ L.lattice
        · have hmwz : w - z ∈ L.lattice := by
            have e : w - z = -(z - w) := by ring
            rw [e]
            exact neg_mem hsub
          have ePhiw : Phi L w = Phi L z := by
            have e : w = z + (w - z) := by ring
            rw [e]
            exact Phi_add_mem L z (w - z) hmwz
          have ePhiadd : Phi L (z + w) = Phi L (z + z) := by
            have e : z + w = (z + z) + (w - z) := by ring
            rw [e]
            exact Phi_add_mem L (z + z) (w - z) hmwz
          have h2z : z + z ∉ L.lattice := by
            intro hm
            apply hadd
            have e : z + w = (z + z) - (z - w) := by ring
            rw [e]
            exact sub_mem hm hsub
          rw [ePhiadd, ePhiw]
          exact Phi_double L z hz h2z
        · exact Phi_add_chord L z w hw hz hadd hsub

open Classical in
/-- The parametrization as an additive homomorphism. -/
private noncomputable def PhiHom (L : PeriodPair) :
    ℂ →+ L.weierstrassCurve.toAffine.Point where
  toFun := Phi L
  map_zero' := Phi_of_mem L L.lattice.zero_mem
  map_add' := Phi_add L

open Classical in
/-- The lattice lies in the kernel of the homomorphism. -/
private theorem PhiHom_mem_ker (L : PeriodPair) :
    L.lattice.toAddSubgroup ≤ (PhiHom L).ker := by
  intro x hx
  rw [AddMonoidHom.mem_ker]
  exact Phi_of_mem L hx

open Classical in
/-- The homomorphism induced on the quotient by the lattice. -/
private noncomputable def PhiQuot (L : PeriodPair) :
    (ℂ ⧸ L.lattice) →+ L.weierstrassCurve.toAffine.Point :=
  QuotientAddGroup.lift L.lattice.toAddSubgroup (PhiHom L) (PhiHom_mem_ker L)

open Classical in
/-- The induced map agrees with the parametrization on representatives. -/
private theorem PhiQuot_mk (L : PeriodPair) (z : ℂ) :
    PhiQuot L (Submodule.Quotient.mk z) = Phi L z :=
  QuotientAddGroup.lift_mk' L.lattice.toAddSubgroup (PhiHom_mem_ker L) z

open Classical in
/-- The induced map is injective. -/
private theorem PhiQuot_injective (L : PeriodPair) :
    Function.Injective (PhiQuot L) := by
  intro q1 q2
  refine Submodule.Quotient.induction_on L.lattice q1 ?_
  intro a
  refine Submodule.Quotient.induction_on L.lattice q2 ?_
  intro b h
  rw [PhiQuot_mk, PhiQuot_mk] at h
  have hmem : a - b ∈ L.lattice := (Phi_eq_iff L).mp h
  exact (Submodule.Quotient.eq L.lattice).mpr hmem

open Classical in
/-- The induced map is surjective. -/
private theorem PhiQuot_surjective (L : PeriodPair) :
    Function.Surjective (PhiQuot L) := by
  intro p
  cases p with
  | zero => exact ⟨0, map_zero (PhiQuot L)⟩
  | some x y h =>
    obtain ⟨z, hz⟩ := Phi_surjective L (WeierstrassCurve.Affine.Point.some x y h)
    exact ⟨Submodule.Quotient.mk z, by rw [PhiQuot_mk L z]; exact hz⟩

open Classical in
/-- The Weierstrass parametrization as an additive equivalence. -/
private noncomputable def PhiAddEquiv (L : PeriodPair) :
    (ℂ ⧸ L.lattice) ≃+ L.weierstrassCurve.toAffine.Point :=
  AddEquiv.ofBijective (PhiQuot L) ⟨PhiQuot_injective L, PhiQuot_surjective L⟩

open Classical in
/-- The equivalence agrees with the parametrization on representatives. -/
private theorem PhiAddEquiv_mk (L : PeriodPair) (z : ℂ) :
    PhiAddEquiv L (Submodule.Quotient.mk z) = Phi L z :=
  PhiQuot_mk L z

open Classical in
/-- **The Weierstrass parametrization is a group isomorphism.** For a period pair `L` with
lattice `Λ = ℤ ω₁ + ℤ ω₂`, the curve `E_L : y² = x³ - (g₂/4) x - g₃/4` is elliptic.
There is a map `Φ : ℂ → E_L(ℂ)` sending `z ∉ Λ` to `(℘(z), ℘'(z)/2)` and `z ∈ Λ`
to the point at infinity `O`. For every `z, w : ℂ`, `Φ(z + w) = Φ(z) + Φ(w)` under
the standard chord-and-tangent group law. There is an additive equivalence
`e : ℂ / Λ ≃+ E_L(ℂ)` with `e([z]) = Φ(z)` for every `z : ℂ`.
Here `E_L(ℂ)` is Mathlib's group of nonsingular affine points together with `O`;
ellipticity ensures that every affine point on the curve is nonsingular.

Sources: J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106,
Springer, 2009, Proposition VI.3.6, with the coordinate normalization `y = Y/2`;
NIST Digital Library of Mathematical Functions, §23.10, equation 23.10.1
(https://dlmf.nist.gov/23.10). -/
public theorem weierstrass_parametrization_group_isomorphism (L : PeriodPair) :
    let E : WeierstrassCurve ℂ := L.weierstrassCurve
    E.IsElliptic ∧
      ∃ Φ : ℂ → E.toAffine.Point,
        (∀ z : ℂ, z ∈ L.lattice → Φ z = 0) ∧
        (∀ z : ℂ, z ∉ L.lattice →
          ∃ h : E.toAffine.Nonsingular (℘[L] z) (℘'[L] z / 2),
            Φ z = WeierstrassCurve.Affine.Point.some (℘[L] z) (℘'[L] z / 2) h) ∧
        (∀ z w : ℂ, Φ (z + w) = Φ z + Φ w) ∧
        ∃ e : (ℂ ⧸ L.lattice) ≃+ E.toAffine.Point,
          ∀ z : ℂ, e (Submodule.Quotient.mk z) = Φ z
    := by
  refine ⟨inferInstance, Phi L, fun z hz => Phi_of_mem L hz,
    fun z hz => Phi_of_notMem L hz, Phi_add L, PhiAddEquiv L, PhiAddEquiv_mk L⟩

end MathlibExt.Analysis.WeierstrassParametrizationGroupIsomorphismWanted
