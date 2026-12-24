/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import MathlibExt.Analysis.Ramanujan.Part1Ch5Entry10bEuleriansymmetry
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import MathlibExt.NumberTheory.JacobiSum.CubicCharacter
public import Mathlib.RingTheory.Trace.Defs
public import MathlibExt.NumberTheory.ArcSlSubstSl
public import MathlibExt.NumberTheory.SlHurwitzNumbers
public import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceEisensteinRealPeriodEqBetaGamma

/-!
# Integer rescaling of the Eisenstein sine

* `MetaMathlibExt.sl_rescale_int_expansion` gives the rescaling and reciprocal expansions.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open PowerSeries

private def rescaleDenominators (r : ℤ) (hr : (r : ℚ) ≠ 0) : Subring ℚ where
  carrier := {q | ∃ (a : ℤ) (j k : ℕ), q = a / ((r : ℚ) ^ j * 3 ^ k)}
  zero_mem' := ⟨0, 0, 0, by simp⟩
  one_mem' := ⟨1, 0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, j, k, rfl⟩
    refine ⟨-a, j, k, ?_⟩
    push_cast
    rw [neg_div]
  add_mem' := by
    rintro _ _ ⟨a, j, k, rfl⟩ ⟨b, l, m, rfl⟩
    refine ⟨a * r ^ l * 3 ^ m + b * r ^ j * 3 ^ k, j + l, k + m, ?_⟩
    push_cast
    rw [pow_add (r : ℚ), pow_add (3 : ℚ)]
    field_simp
  mul_mem' := by
    rintro _ _ ⟨a, j, k, rfl⟩ ⟨b, l, m, rfl⟩
    refine ⟨a * b, j + l, k + m, ?_⟩
    push_cast
    rw [pow_add (r : ℚ), pow_add (3 : ℚ), div_mul_div_comm]
    congr 1
    ring

private def seriesOver (A : Subring ℚ) : Subring (PowerSeries ℚ) where
  carrier := {F | ∀ n, coeff n F ∈ A}
  zero_mem' n := by simp
  one_mem' n := by
    rw [coeff_one]
    split <;> simp
  add_mem' hF hG n := by simpa only [map_add] using A.add_mem (hF n) (hG n)
  neg_mem' hF n := by simpa only [map_neg] using A.neg_mem (hF n)
  mul_mem' hF hG n := by
    rw [coeff_mul]
    exact A.sum_mem fun p _ => A.mul_mem (hF p.1) (hG p.2)

private lemma seriesOver_X (A : Subring ℚ) : X ∈ seriesOver A := by
  intro n
  rw [coeff_X]
  split <;> simp

private lemma seriesOver_inv {A : Subring ℚ} {F : PowerSeries ℚ}
    (hF : F ∈ seriesOver A) (h0 : (constantCoeff F)⁻¹ ∈ A) : F⁻¹ ∈ seriesOver A := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [coeff_inv]
    split
    · exact h0
    · apply A.mul_mem (A.neg_mem h0)
      refine A.sum_mem fun p _ => ?_
      split_ifs with hp
      · exact A.mul_mem (hF _) (ih _ hp)
      · exact A.zero_mem

private lemma coeff_mul_of_lower_zero {F G : PowerSeries ℚ} {n : ℕ}
    (hF : ∀ i < n, coeff i F = 0) :
    coeff n (F * G) = coeff n F * constantCoeff G := by
  rw [coeff_mul, Finset.sum_eq_single (n, 0), coeff_zero_eq_constantCoeff_apply]
  · intro p hp hne
    have hp' := Finset.mem_antidiagonal.mp hp
    have hlt : p.1 < n := by
      by_contra! hi
      exact hne (Prod.ext (by omega) (by omega))
    rw [hF _ hlt, zero_mul]
  · simp

private lemma cube_coeff_mem {A : Subring ℚ} {B : PowerSeries ℚ}
    (hB : constantCoeff B = 1) (hCube : B ^ 3 ∈ seriesOver A)
    (hThird : (3 : ℚ)⁻¹ ∈ A) : B ∈ seriesOver A := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn, coeff_zero_eq_constantCoeff_apply, hB]
    -- Compare with the truncation below degree n to isolate three times the new coefficient.
    let P : PowerSeries ℚ := PowerSeries.mk fun i => if i < n then coeff i B else 0
    have hP : P ∈ seriesOver A := by
      intro i
      simp only [P, coeff_mk]
      split_ifs with hi
      · exact ih i hi
      · exact A.zero_mem
    have hP0 : constantCoeff P = 1 := by
      simp [P, Nat.pos_of_ne_zero hn,
        coeff_zero_eq_constantCoeff_apply, hB]
    have hprod : coeff n (B ^ 3 - P ^ 3) = coeff n B * 3 := by
      rw [show B ^ 3 - P ^ 3 = (B - P) * (B ^ 2 + B * P + P ^ 2) by ring,
        coeff_mul_of_lower_zero]
      · have hPn : coeff n P = 0 := by simp [P]
        rw [map_sub, hPn, sub_zero]
        norm_num [hB, hP0]
      · intro i hi
        simp [P, hi]
    have hp3 := (seriesOver A).pow_mem hP 3
    have hmem : coeff n (B ^ 3 - P ^ 3) ∈ A := (seriesOver A).sub_mem hCube hp3 n
    rw [hprod] at hmem
    convert A.mul_mem hmem hThird using 1
    ring

private noncomputable def companionChart : PowerSeries ℚ :=
  rescale (-1 : ℚ) (binomialSeries ℚ (1 / 3 : ℚ))

private lemma companionChart_const : constantCoeff companionChart = 1 := by
  simp [companionChart, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
    binomialSeries_coeff]

private lemma companionChart_cube : companionChart ^ 3 = 1 - X := by
  have h : binomialSeries ℚ (1 / 3 : ℚ) ^ 3 = 1 + X := by
    rw [pow_succ, pow_two, ← binomialSeries_add, ← binomialSeries_add]
    rw [show (1 / 3 : ℚ) + 1 / 3 + 1 / 3 = (1 : ℕ) by norm_num, binomialSeries_nat]
    simp
  simpa [companionChart, map_pow, map_add, rescale_neg_one_X, sub_eq_add_neg]
    using congrArg (rescale (-1 : ℚ)) h

private lemma fermat_of_derivatives (S T : PowerSeries ℚ) (q : ℚ)
    (hS : derivative S = PowerSeries.C q * T ^ 2)
    (hT : derivative T = -(PowerSeries.C q * S ^ 2))
    (hS0 : constantCoeff S = 0) (hT0 : constantCoeff T = 1) :
    S ^ 3 + T ^ 3 = 1 := by
  apply derivative.ext
  · simp only [map_add, derivative_pow, hS, hT, derivative_one]
    ring
  · simp [hS0, hT0]

private lemma cube_eq_of_const_one {F G : PowerSeries ℚ}
    (hF : constantCoeff F = 1) (hG : constantCoeff G = 1)
    (h : F ^ 3 = G ^ 3) : F = G := by
  have hz : (F - G) * (F ^ 2 + F * G + G ^ 2) = 0 := by
    linear_combination h
  have hn : F ^ 2 + F * G + G ^ 2 ≠ 0 := by
    intro he
    have hc := congrArg (constantCoeff (R := ℚ)) he
    norm_num [hF, hG] at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)

private lemma derivative_rescale_rat (q : ℚ) (F : PowerSeries ℚ) :
    derivative (rescale q F) = PowerSeries.C q * rescale q (derivative F) := by
  ext n
  simp only [coeff_derivative, coeff_C_mul, coeff_rescale]
  ring

private lemma rescale_const (q : ℚ) (F : PowerSeries ℚ) :
    constantCoeff (rescale q F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul]
  exact coeff_zero_eq_constantCoeff_apply F

private lemma ode_unique (q : ℚ) {S T U V : PowerSeries ℚ}
    (hS : derivative S = PowerSeries.C q * T ^ 2)
    (hT : derivative T = -(PowerSeries.C q * S ^ 2))
    (hU : derivative U = PowerSeries.C q * V ^ 2)
    (hV : derivative V = -(PowerSeries.C q * U ^ 2))
    (h0 : constantCoeff S = constantCoeff U) (h1 : constantCoeff T = constantCoeff V) :
    S = U ∧ T = V := by
  have hc (n : ℕ) : coeff n S = coeff n U ∧ coeff n T = coeff n V := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using And.intro h0 h1
      | succ n =>
        have sq {F G : PowerSeries ℚ} (h : ∀ i ≤ n, coeff i F = coeff i G) :
            coeff n (F ^ 2) = coeff n (G ^ 2) := by
          simp only [pow_two, coeff_mul]
          exact Finset.sum_congr rfl fun p hp => by
            have hp' := Finset.mem_antidiagonal.mp hp
            rw [h _ (by omega : p.1 ≤ n), h _ (by omega : p.2 ≤ n)]
        have hs : coeff n (derivative S) = coeff n (derivative U) := by
          rw [hS, hU, coeff_C_mul, coeff_C_mul, sq fun i hi => (ih i (by omega)).2]
        have ht : coeff n (derivative T) = coeff n (derivative V) := by
          rw [hT, hV, map_neg, map_neg, coeff_C_mul, coeff_C_mul,
            sq fun i hi => (ih i (by omega)).1]
        simp only [coeff_derivative] at hs ht
        have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
        exact ⟨mul_right_cancel₀ hn hs, mul_right_cancel₀ hn ht⟩
  exact ⟨PowerSeries.ext fun n => (hc n).1, PowerSeries.ext fun n => (hc n).2⟩

private noncomputable def dixonDen (x u : PowerSeries ℚ) : PowerSeries ℚ := 1 - x ^ 3 * u ^ 3

private noncomputable def dixonSl (x y u v : PowerSeries ℚ) : PowerSeries ℚ :=
  x * v ^ 2 + u * y ^ 2 - x ^ 2 * u ^ 2 * y * v

private noncomputable def dixonCl (x y u v : PowerSeries ℚ) : PowerSeries ℚ :=
  y * v - x * u * (x * v ^ 2 + u * y ^ 2)

private noncomputable def dixonDenPart (x y u : PowerSeries ℚ) : PowerSeries ℚ :=
  -3 * x ^ 2 * u ^ 3 * y ^ 2

private noncomputable def dixonSlPart (x y u v : PowerSeries ℚ) : PowerSeries ℚ :=
  y ^ 2 * v ^ 2 - 2 * u * y * x ^ 2 - 2 * x * u ^ 2 * y ^ 3 * v + x ^ 4 * u ^ 2 * v

private noncomputable def dixonClPart (x y u v : PowerSeries ℚ) : PowerSeries ℚ :=
  -(x ^ 2 * v) - 2 * x * y ^ 2 * u * v ^ 2 - u ^ 2 * y ^ 4 + 2 * x ^ 3 * u ^ 2 * y

-- These identities express invariance of the differential equations under Dixon addition.
private lemma dixon_partials {x y u v : PowerSeries ℚ}
    (hx : x ^ 3 + y ^ 3 = 1) (hu : u ^ 3 + v ^ 3 = 1) :
    dixonSlPart x y u v * dixonDen x u - dixonSl x y u v * dixonDenPart x y u =
        dixonCl x y u v ^ 2 ∧
      dixonClPart x y u v * dixonDen x u - dixonCl x y u v * dixonDenPart x y u =
        -(dixonSl x y u v ^ 2) := by
  have h : v ^ 3 + u ^ 3 * (x ^ 3 + y ^ 3) = 1 := by
    rw [hx, mul_one, add_comm, hu]
  constructor
  · unfold dixonSlPart dixonDen dixonSl dixonDenPart dixonCl
    linear_combination (2 * x ^ 2 * y * u - x ^ 4 * u ^ 2 * v) * h
  · unfold dixonClPart dixonDen dixonCl dixonDenPart dixonSl
    linear_combination (x ^ 2 * v - 2 * x ^ 3 * y * u ^ 2) * h

private lemma derivative_quotient (N D : PowerSeries ℚ) (hD : constantCoeff D ≠ 0) :
    derivative (N * D⁻¹) = (derivative N * D - N * derivative D) * D⁻¹ ^ 2 := by
  rw [Derivation.leibniz, derivative_inv', smul_eq_mul, smul_eq_mul]
  linear_combination -(derivative N * D⁻¹) * (PowerSeries.mul_inv_cancel D hD)

private lemma dixon_ode {x y u v : PowerSeries ℚ} {a b : ℚ}
    (hx : derivative x = PowerSeries.C a * y ^ 2)
    (hy : derivative y = -(PowerSeries.C a * x ^ 2))
    (hu : derivative u = PowerSeries.C b * v ^ 2)
    (hv : derivative v = -(PowerSeries.C b * u ^ 2))
    (hx0 : constantCoeff x = 0) (hy0 : constantCoeff y = 1)
    (hu0 : constantCoeff u = 0) (hv0 : constantCoeff v = 1) :
    derivative (dixonSl x y u v * (dixonDen x u)⁻¹) =
        PowerSeries.C (a + b) * (dixonCl x y u v * (dixonDen x u)⁻¹) ^ 2 ∧
      derivative (dixonCl x y u v * (dixonDen x u)⁻¹) =
        -(PowerSeries.C (a + b) * (dixonSl x y u v * (dixonDen x u)⁻¹) ^ 2) := by
  have hF := fermat_of_derivatives x y a hx hy hx0 hy0
  have hG := fermat_of_derivatives u v b hu hv hu0 hv0
  have hDa : constantCoeff (dixonDen x u) ≠ 0 := by simp [dixonDen, hx0]
  have hD : derivative (dixonDen x u) =
      PowerSeries.C a * dixonDenPart x y u + PowerSeries.C b * dixonDenPart u v x := by
    simp only [dixonDen, dixonDenPart, map_sub, derivative_one, Derivation.leibniz,
      derivative_pow, hx, hu, smul_eq_mul]
    ring
  have hN : derivative (dixonSl x y u v) =
      PowerSeries.C a * dixonSlPart x y u v + PowerSeries.C b * dixonSlPart u v x y := by
    simp only [dixonSl, dixonSlPart, map_add, map_sub, Derivation.leibniz, derivative_pow,
      hx, hy, hu, hv, smul_eq_mul]
    ring
  have hM : derivative (dixonCl x y u v) =
      PowerSeries.C a * dixonClPart x y u v + PowerSeries.C b * dixonClPart u v x y := by
    simp only [dixonCl, dixonClPart, map_add, map_sub, Derivation.leibniz, derivative_pow,
      hx, hy, hu, hv, smul_eq_mul]
    ring
  have hd : dixonDen u x = dixonDen x u := by unfold dixonDen; ring
  have hn : dixonSl u v x y = dixonSl x y u v := by unfold dixonSl; ring
  have hm : dixonCl u v x y = dixonCl x y u v := by unfold dixonCl; ring
  obtain ⟨h₁, h₂⟩ := dixon_partials hF hG
  obtain ⟨h₃, h₄⟩ := dixon_partials hG hF
  rw [hd, hn, hm] at h₃ h₄
  constructor
  · rw [derivative_quotient _ _ hDa, hN, hD, map_add]
    linear_combination (dixonDen x u)⁻¹ ^ 2 *
      (PowerSeries.C a * h₁ + PowerSeries.C b * h₃)
  · rw [derivative_quotient _ _ hDa, hM, hD, map_add]
    linear_combination (dixonDen x u)⁻¹ ^ 2 *
      (PowerSeries.C a * h₂ + PowerSeries.C b * h₄)

private lemma subst_inverse {F Z : PowerSeries ℚ} (hZ : constantCoeff Z = 0)
    (hF : constantCoeff F ≠ 0) :
    let φ := substAlgHom (R := ℚ) (HasSubst.of_constantCoeff_zero' hZ)
    φ F⁻¹ = (φ F)⁻¹ := by
  dsimp only
  let φ := substAlgHom (R := ℚ) (HasSubst.of_constantCoeff_zero' hZ)
  have hφ : ⇑φ = subst (R := ℚ) Z := coe_substAlgHom _
  have h0 : constantCoeff (φ F) = constantCoeff F := by
    rw [hφ]
    exact constantCoeff_subst_of_constantCoeff_zero hZ F
  apply (eq_inv_iff_mul_eq_one (h0.symm ▸ hF)).2
  change φ F⁻¹ * φ F = 1
  rw [← map_mul, PowerSeries.inv_mul_cancel F hF, map_one]

private lemma ode_rescale {S T : PowerSeries ℚ}
    (hS : derivative S = T ^ 2) (hT : derivative T = -(S ^ 2)) (q : ℚ) :
    derivative (rescale q S) = PowerSeries.C q * (rescale q T) ^ 2 ∧
      derivative (rescale q T) = -(PowerSeries.C q * (rescale q S) ^ 2) := by
  simp [derivative_rescale_rat, hS, hT]

private def thirds : Subring ℚ := rescaleDenominators 1 (by norm_num)

private lemma companionChart_mem : companionChart ∈ seriesOver thirds := by
  apply cube_coeff_mem companionChart_const
  · rw [companionChart_cube]
    exact (seriesOver thirds).sub_mem (one_mem _) (seriesOver_X thirds)
  · exact ⟨1, 0, 1, by norm_num⟩

private def HasRescaling (S T : PowerSeries ℚ) (r : ℤ) : Prop :=
  ∃ F G : PowerSeries ℚ, F ∈ seriesOver thirds ∧ G ∈ seriesOver thirds ∧
    constantCoeff F = (r : ℚ) ∧ constantCoeff G = 1 ∧
    rescale (r : ℚ) S = S * F.subst (S ^ 3) ∧ rescale (r : ℚ) T = G.subst (S ^ 3)

section DixonRecursion

variable {S T : PowerSeries ℚ} (hS : derivative S = T ^ 2) (hT : derivative T = -(S ^ 2))
  (hS0 : constantCoeff S = 0) (hT0 : constantCoeff T = 1)

include hS hT hS0 hT0 in
private lemma rescaling_add {a b : ℤ} (ha : HasRescaling S T a) (hb : HasRescaling S T b) :
    HasRescaling S T (a + b) := by
  obtain ⟨F, G, hF, hG, hF0, hG0, hFa, hGa⟩ := ha
  obtain ⟨U, V, hU, hV, hU0, hV0, hUb, hVb⟩ := hb
  let A := seriesOver thirds
  -- In the variable S³, the sine numerator has already been divided by S.
  let D : PowerSeries ℚ := 1 - X ^ 2 * F ^ 3 * U ^ 3
  let N : PowerSeries ℚ := F * V ^ 2 + U * G ^ 2 - X * F ^ 2 * U ^ 2 * G * V
  let M : PowerSeries ℚ := G * V - X * F * U * (F * V ^ 2 + U * G ^ 2)
  have hX : X ∈ A := seriesOver_X thirds
  have hD0 : constantCoeff D = 1 := by simp [D]
  have hD : D ∈ A :=
    A.sub_mem (one_mem A) (A.mul_mem (A.mul_mem (A.pow_mem hX 2) (A.pow_mem hF 3))
      (A.pow_mem hU 3))
  have hI : D⁻¹ ∈ A := seriesOver_inv hD (by simp [hD0])
  have hterm := A.add_mem (A.mul_mem hF (A.pow_mem hV 2)) (A.mul_mem hU (A.pow_mem hG 2))
  have hN : N ∈ A := A.sub_mem hterm
    (A.mul_mem (A.mul_mem (A.mul_mem (A.mul_mem hX (A.pow_mem hF 2)) (A.pow_mem hU 2)) hG) hV)
  have hM : M ∈ A := A.sub_mem (A.mul_mem hG hV)
    (A.mul_mem (A.mul_mem (A.mul_mem hX hF) hU) hterm)
  have hZ : constantCoeff (S ^ 3) = 0 := by simp [hS0]
  let φ := substAlgHom (R := ℚ) (HasSubst.of_constantCoeff_zero' hZ)
  have hφ : ⇑φ = subst (R := ℚ) (S ^ 3) := coe_substAlgHom _
  simp only [← hφ] at hFa hGa hUb hVb
  have hφX : φ X = S ^ 3 := substAlgHom_X _
  have hφI : φ D⁻¹ = (φ D)⁻¹ := subst_inverse (F := D) hZ (by simp [hD0])
  let x := rescale (a : ℚ) S
  let y := rescale (a : ℚ) T
  let u := rescale (b : ℚ) S
  let v := rescale (b : ℚ) T
  have hden : dixonDen x u = φ D := by
    change dixonDen (rescale (a : ℚ) S) (rescale (b : ℚ) S) = φ D
    rw [hFa, hUb]
    simp only [D, map_sub, map_one, map_mul, map_pow, hφX, dixonDen]
    ring
  have hnumS : dixonSl x y u v = S * φ N := by
    change dixonSl (rescale (a : ℚ) S) (rescale (a : ℚ) T)
      (rescale (b : ℚ) S) (rescale (b : ℚ) T) = S * φ N
    rw [hFa, hGa, hUb, hVb]
    simp only [N, map_sub, map_add, map_mul, map_pow, hφX, dixonSl]
    ring
  have hnumT : dixonCl x y u v = φ M := by
    change dixonCl (rescale (a : ℚ) S) (rescale (a : ℚ) T)
      (rescale (b : ℚ) S) (rescale (b : ℚ) T) = φ M
    rw [hFa, hGa, hUb, hVb]
    simp only [M, map_sub, map_add, map_mul, map_pow, hφX, dixonCl]
    ring
  obtain ⟨hx, hy⟩ := ode_rescale hS hT (a : ℚ)
  obtain ⟨hu, hv⟩ := ode_rescale hS hT (b : ℚ)
  have hx0 : constantCoeff x = 0 := (rescale_const _ _).trans hS0
  have hy0 : constantCoeff y = 1 := (rescale_const _ _).trans hT0
  have hu0 : constantCoeff u = 0 := (rescale_const _ _).trans hS0
  have hv0 : constantCoeff v = 1 := (rescale_const _ _).trans hT0
  obtain ⟨hDS, hDT⟩ := dixon_ode hx hy hu hv hx0 hy0 hu0 hv0
  obtain ⟨hRS, hRT⟩ := ode_rescale hS hT ((a : ℚ) + b)
  have hRS0 : constantCoeff (rescale ((a : ℚ) + b) S) =
      constantCoeff (dixonSl x y u v * (dixonDen x u)⁻¹) := by
    simp [rescale_const, hS0, dixonSl, hx0, hu0]
  have hRT0 : constantCoeff (rescale ((a : ℚ) + b) T) =
      constantCoeff (dixonCl x y u v * (dixonDen x u)⁻¹) := by
    simp [rescale_const, hT0, dixonCl, dixonDen, hx0, hy0, hu0, hv0]
  obtain ⟨hEqS, hEqT⟩ := ode_unique _ hRS hRT hDS hDT hRS0 hRT0
  refine ⟨N * D⁻¹, M * D⁻¹, A.mul_mem hN hI, A.mul_mem hM hI, ?_, ?_, ?_, ?_⟩
  · simp [N, hD0, hF0, hG0, hU0, hV0]
  · simp [M, hD0, hG0, hV0]
  · rw [← hφ]
    rw [Int.cast_add, hEqS, hnumS, hden, map_mul, hφI, mul_assoc]
  · rw [← hφ]
    rw [Int.cast_add, hEqT, hnumT, hden, map_mul, hφI]

include hS hT hS0 hT0 in
private lemma rescaling_all (r : ℤ) : HasRescaling S T r := by
  have hS' : derivative S = PowerSeries.C 1 * T ^ 2 := by simpa using hS
  have hT' : derivative T = -(PowerSeries.C 1 * S ^ 2) := by simpa using hT
  have hF := fermat_of_derivatives S T 1 hS' hT' hS0 hT0
  have hZ : constantCoeff (S ^ 3) = 0 := by simp [hS0]
  let φ := substAlgHom (R := ℚ) (HasSubst.of_constantCoeff_zero' hZ)
  have hφ : ⇑φ = subst (R := ℚ) (S ^ 3) := coe_substAlgHom _
  have hB0 : constantCoeff (φ companionChart) = 1 := by
    rw [hφ, constantCoeff_eq]
    simpa only [companionChart_const, map_one] using
      constantCoeff_subst_of_constantCoeff_zero hZ companionChart
  have hB : φ companionChart = T := by
    apply cube_eq_of_const_one hB0 hT0
    rw [← map_pow, companionChart_cube, map_sub, map_one, substAlgHom_X]
    linear_combination -hF
  have hPlus : HasRescaling S T 1 := by
    refine ⟨1, companionChart, one_mem _, companionChart_mem, by simp, companionChart_const, ?_, ?_⟩
    · rw [← hφ]
      change rescale (1 : ℚ) S = S * φ 1
      simp [rescale_one]
    · rw [← hφ]
      change rescale (1 : ℚ) T = φ companionChart
      simp [rescale_one, hB]
  have hInv : φ companionChart⁻¹ = T⁻¹ := by
    rw [show φ companionChart⁻¹ = (φ companionChart)⁻¹ from
      subst_inverse (F := companionChart) hZ (by simp [companionChart_const]), hB]
  have hMinus : HasRescaling S T (-1) := by
    have hTinv := PowerSeries.mul_inv_cancel T (by simp [hT0])
    obtain ⟨hs, ht⟩ := ode_rescale hS hT (-1)
    have hnS : derivative (-(S * T⁻¹)) = PowerSeries.C (-1) * T⁻¹ ^ 2 := by
      simp only [map_neg, Derivation.leibniz, derivative_inv', hS, hT, smul_eq_mul,
        map_neg, map_one]
      linear_combination -(T⁻¹ ^ 2) * hF + T ^ 2 * T⁻¹ * hTinv
    have hnT : derivative T⁻¹ = -(PowerSeries.C (-1) * (-(S * T⁻¹)) ^ 2) := by
      simp only [derivative_inv', hT, map_neg, map_one]
      ring
    have hx0 : constantCoeff (rescale (-1) S) = constantCoeff (-(S * T⁻¹)) := by
      simp [rescale_const, hS0]
    have hy0 : constantCoeff (rescale (-1) T) = constantCoeff T⁻¹ := by
      simp [rescale_const, hT0]
    obtain ⟨hs', ht'⟩ := ode_unique (-1) hs ht hnS hnT hx0 hy0
    have hI : companionChart⁻¹ ∈ seriesOver thirds :=
      seriesOver_inv companionChart_mem (by simp [companionChart_const])
    refine ⟨-companionChart⁻¹, companionChart⁻¹, (seriesOver thirds).neg_mem hI, hI,
      by simp [companionChart_const], by simp [companionChart_const], ?_, ?_⟩
    · rw [← hφ]
      simpa [hInv] using hs'
    · rw [← hφ]
      simpa [hInv] using ht'
  induction r using Int.induction_on with
  | zero =>
    refine ⟨0, 1, zero_mem _, one_mem _, by simp, by simp, ?_, ?_⟩
    · rw [← hφ]
      change rescale (0 : ℚ) S = S * φ 0
      simp [hS0]
    · rw [← hφ]
      change rescale (0 : ℚ) T = φ 1
      simp [hT0]
  | succ n ih => exact rescaling_add hS hT hS0 hT0 ih hPlus
  | pred n ih => exact rescaling_add hS hT hS0 hT0 ih hMinus

end DixonRecursion

private lemma shift_series {F : PowerSeries ℚ} {q : ℚ} (hF : constantCoeff F = q) :
    F = PowerSeries.C q + X * PowerSeries.mk (fun n => coeff (n + 1) F) := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, hF]
  | succ n => simp

private lemma constant_mem_seriesOver {A : Subring ℚ} {q : ℚ} (hq : q ∈ A) :
    PowerSeries.C q ∈ seriesOver A := by
  intro n
  rw [coeff_C]
  split
  · exact hq
  · exact A.zero_mem

end Helpers

open MathlibExt.Analysis.Ramanujan.Part1Ch5.Entry10bEuleriansymmetry NumberField

/-- **Sl(ru) as a power series in Sl(u).** Let $\mathrm{Sl}, \mathrm{Cl}$ be formal power series
in $\mathbb{Q}[[u]]$ with $\mathrm{Sl}' = \mathrm{Cl}^2$, $\mathrm{Cl}' = -\mathrm{Sl}^2$,
$\mathrm{Sl}(0) = 0$ and $\mathrm{Cl}(0) = 1$, and let $r$ be an integer. Then there is a power
series $g \in \mathbb{Q}[[x]]$, with every coefficient in $\mathbb{Z}[1/3]$, such that
$\mathrm{Sl}(ru) = r\,\mathrm{Sl}(u) + \mathrm{Sl}(u)^4\,g(\mathrm{Sl}(u)^3)$. If moreover
$r \ne 0$, there is a power series $h \in \mathbb{Q}[[x]]$, each coefficient of which has the form
$a/(r^j 3^k)$ with $a \in \mathbb{Z}$ and $j, k \ge 0$, such that
$r\,\mathrm{Sl}(u) = \mathrm{Sl}(ru) + r\,\mathrm{Sl}(u)^3\,\mathrm{Sl}(ru)\,h(\mathrm{Sl}(u)^3)$.

Dividing by $r\,\mathrm{Sl}(u)\,\mathrm{Sl}(ru)$, the second identity reads
$\mathrm{Sl}(ru)^{-1} = (r\,\mathrm{Sl}(u))^{-1} + \mathrm{Sl}(u)^2\,h(\mathrm{Sl}(u)^3)$ in the
Laurent series in $u$. The four conditions determine $\mathrm{Sl}$ and $\mathrm{Cl}$ uniquely:
they are the Taylor series at $0$ of the Eisenstein elliptic functions of the source.

Source: Akihiro Goto, *Congruence Relations Connecting Tate-Shafarevich Groups with
Bernoulli-Hurwitz Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case*, INTEGERS 26
(2026), Article A112, Lemma 5
(`integers-2026-A112-lem-5`). -/
public theorem sl_rescale_int_expansion (S C : PowerSeries ℚ)
    (hS : PowerSeries.derivative (R := ℚ) S = C ^ 2)
    (hC : PowerSeries.derivative (R := ℚ) C = -(S ^ 2))
    (hS0 : PowerSeries.constantCoeff S = 0) (hC0 : PowerSeries.constantCoeff C = 1) (r : ℤ) :
    (∃ g : PowerSeries ℚ, (∀ n, ∃ (a : ℤ) (k : ℕ), PowerSeries.coeff n g = a / 3 ^ k) ∧
      PowerSeries.rescale (r : ℚ) S = (r : ℚ) • S + S ^ 4 * g.subst (S ^ 3)) ∧
    (r ≠ 0 → ∃ h : PowerSeries ℚ,
      (∀ n, ∃ (a : ℤ) (j k : ℕ), PowerSeries.coeff n h = a / ((r : ℚ) ^ j * 3 ^ k)) ∧
      (r : ℚ) • S = PowerSeries.rescale (r : ℚ) S +
        (r : ℚ) • (S ^ 3 * PowerSeries.rescale (r : ℚ) S * h.subst (S ^ 3))) := by
  obtain ⟨F, -, hF, -, hF0, -, hscale, -⟩ := rescaling_all hS hC hS0 hC0 r
  let g : PowerSeries ℚ := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) F
  have hg : g ∈ seriesOver thirds := by
    intro n
    simpa [g] using hF (n + 1)
  have hsplit : F = PowerSeries.C (r : ℚ) + PowerSeries.X * g := shift_series hF0
  have hZ : PowerSeries.constantCoeff (S ^ 3) = 0 := by simp [hS0]
  let φ := PowerSeries.substAlgHom (R := ℚ) (PowerSeries.HasSubst.of_constantCoeff_zero' hZ)
  have hφX : φ PowerSeries.X = S ^ 3 := PowerSeries.substAlgHom_X _
  have hφ : ⇑φ = PowerSeries.subst (R := ℚ) (S ^ 3) := PowerSeries.coe_substAlgHom _
  have hφC (q : ℚ) : φ (PowerSeries.C q) = PowerSeries.C q := by
    rw [hφ]
    exact PowerSeries.subst_C q
  rw [← hφ] at hscale
  constructor
  · refine ⟨g, ?_, ?_⟩
    · intro n
      obtain ⟨a, j, k, hk⟩ := hg n
      exact ⟨a, k, by simpa using hk⟩
    · rw [← hφ]
      rw [hscale, PowerSeries.smul_eq_C_mul]
      rw [hsplit, map_add, map_mul, hφX, hφC]
      ring
  · intro hr
    have hr' : (r : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hr
    let A := rescaleDenominators r hr'
    have hle : thirds ≤ A := by
      rintro q ⟨a, j, k, hk⟩
      exact ⟨a, 0, k, by simpa using hk⟩
    have hinv : (r : ℚ)⁻¹ ∈ A := ⟨1, 1, 0, by simp [one_div]⟩
    let h := -(g * PowerSeries.C (r : ℚ)⁻¹ * F⁻¹)
    have hh : h ∈ seriesOver A := (seriesOver A).neg_mem ((seriesOver A).mul_mem
      ((seriesOver A).mul_mem (fun n => hle (hg n)) (constant_mem_seriesOver hinv))
      (seriesOver_inv (fun n => hle (hF n)) (by rwa [hF0])))
    have hFI := PowerSeries.mul_inv_cancel F (hF0.symm ▸ hr')
    have hRI : PowerSeries.C (r : ℚ) * PowerSeries.C (r : ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hr', map_one]
    have heq : PowerSeries.C (r : ℚ) = F + PowerSeries.C (r : ℚ) * PowerSeries.X * F * h := by
      unfold h
      linear_combination -hsplit + PowerSeries.X * g *
        (PowerSeries.C (r : ℚ) * PowerSeries.C (r : ℚ)⁻¹ * hFI + hRI)
    have he := congrArg (fun f => S * φ f) heq
    simp only [map_add, map_mul, hφX, hφC] at he
    refine ⟨h, hh, ?_⟩
    rw [← hφ, hscale, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    linear_combination he

end

end MetaMathlibExt
