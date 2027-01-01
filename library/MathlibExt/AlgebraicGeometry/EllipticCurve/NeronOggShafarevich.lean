/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Valuation.RamificationGroup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# The easy direction of the Néron–Ogg–Shafarevich criterion

This file proves that prime-to-residue-characteristic torsion of an elliptic curve with good
reduction is fixed by inertia, using the elementary valuation filtration at the origin. Along the
way it shows that the points reducing to the origin form a subgroup
(`MetaMathlibExt.nearOriginAddSubgroup`).
-/

namespace MetaMathlibExt

@[expose] public section

open scoped WeierstrassCurve.Affine

private lemma nos_mem_of_mem_range {R k K : Type*} [CommRing R] [Field k] [Field K]
    [Algebra R k] [Algebra k K] (A : ValuationSubring K)
    (hA : (A.comap (algebraMap k K)).toSubring = (algebraMap R k).range)
    {x : k} (hx : x ∈ (algebraMap R k).range) : algebraMap k K x ∈ A := by
  rw [← ValuationSubring.mem_comap]
  change x ∈ (A.comap (algebraMap k K)).toSubring
  rw [hA]
  exact hx

private def nosToValuationSubring {R k K : Type*} [CommRing R] [Field k] [Field K]
    [Algebra R k] [Algebra k K] (A : ValuationSubring K)
    (hA : (A.comap (algebraMap k K)).toSubring = (algebraMap R k).range) : R →+* A :=
  ((algebraMap k K).comp (algebraMap R k)).codRestrict A.toSubring fun r ↦ by
    apply nos_mem_of_mem_range A hA
    exact ⟨r, rfl⟩

private lemma nos_coefficients_mem {R k K : Type*} [CommRing R] [Field k] [Field K]
    [Algebra R k] [Algebra k K] (E : WeierstrassCurve k) [E.IsIntegral R]
    (A : ValuationSubring K)
    (hA : (A.comap (algebraMap k K)).toSubring = (algebraMap R k).range) :
    algebraMap k K E.a₁ ∈ A ∧ algebraMap k K E.a₂ ∈ A ∧
      algebraMap k K E.a₃ ∈ A ∧ algebraMap k K E.a₄ ∈ A ∧
      algebraMap k K E.a₆ ∈ A ∧ algebraMap k K E.Δ ∈ A := by
  exact ⟨nos_mem_of_mem_range A hA ⟨_, E.integralModel_a₁_eq R⟩,
    nos_mem_of_mem_range A hA ⟨_, E.integralModel_a₂_eq R⟩,
    nos_mem_of_mem_range A hA ⟨_, E.integralModel_a₃_eq R⟩,
    nos_mem_of_mem_range A hA ⟨_, E.integralModel_a₄_eq R⟩,
    nos_mem_of_mem_range A hA ⟨_, E.integralModel_a₆_eq R⟩,
    nos_mem_of_mem_range A hA ⟨_, E.integralModel_Δ_eq R⟩⟩

private lemma nos_discriminant_unit {R k K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field k] [Algebra R k] [IsFractionRing R k]
    [Field K] [Algebra k K] (E : WeierstrassCurve k) [E.HasGoodReduction R]
    (A : ValuationSubring K)
    (hA : (A.comap (algebraMap k K)).toSubring = (algebraMap R k).range) :
    ∃ d : A, (d : K) = algebraMap k K E.Δ ∧ IsUnit d := by
  let r : R := (E.integralModel R).Δ
  have hrval :
      IsDedekindDomain.HeightOneSpectrum.valuation
        k (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R k r) = 1 := by
    rw [show algebraMap R k r = E.Δ from E.integralModel_Δ_eq R]
    exact WeierstrassCurve.HasGoodReduction.goodReduction
  have hrnot : r ∉ (IsDiscreteValuationRing.maximalIdeal R).asIdeal :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := k)
      (IsDiscreteValuationRing.maximalIdeal R)).mp hrval
  have hr : IsUnit r := IsLocalRing.notMem_maximalIdeal.mp (by
    simpa [IsDiscreteValuationRing.maximalIdeal] using hrnot)
  let f := nosToValuationSubring A hA
  refine ⟨f r, ?_, hr.map f⟩
  change algebraMap k K (algebraMap R k r) = algebraMap k K E.Δ
  rw [show algebraMap R k r = E.Δ from E.integralModel_Δ_eq R]

private lemma nos_nat_unit {R k K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field k] [Algebra R k]
    [Field K] [Algebra k K] (n : ℕ) [NeZero (n : IsLocalRing.ResidueField R)]
    (A : ValuationSubring K)
    (hA : (A.comap (algebraMap k K)).toSubring = (algebraMap R k).range) :
    A.valuation (n : K) = 1 := by
  have hnres : IsLocalRing.residue R (n : R) ≠ 0 := by
    simpa using (NeZero.ne (n : IsLocalRing.ResidueField R))
  have hn : IsUnit (n : R) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hnres
  simpa using (A.valuation_eq_one_iff _).mp (hn.map (nosToValuationSubring A hA))

/-- Let `A` be a valuation subring of a field `K`. If `a ∈ A`, then
`A.valuation (a * x) ≤ A.valuation x` for every `x : K`. -/
private lemma nos_valuation_mul_le {K : Type*} [Field K] (A : ValuationSubring K) {a : K}
    (ha : a ∈ A) (x : K) : A.valuation (a * x) ≤ A.valuation x := by
  rw [Valuation.map_mul]
  exact mul_le_of_le_one_left zero_le ((A.valuation_le_one_iff a).mpr ha)

private def nosLocalEquation {K : Type*} [CommRing K] (W : WeierstrassCurve K)
    (z w : K) : Prop :=
  w = z ^ 3 + W.a₁ * z * w + W.a₂ * z ^ 2 * w + W.a₃ * w ^ 2 +
    W.a₄ * z * w ^ 2 + W.a₆ * w ^ 3

private def nosChordU {K : Type*} [CommRing K] (W : WeierstrassCurve K)
    (z₁ w₁ w₂ : K) : K :=
  1 - W.a₁ * z₁ - W.a₂ * z₁ ^ 2 - W.a₃ * (w₂ + w₁) -
    W.a₄ * z₁ * (w₂ + w₁) - W.a₆ * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)

private def nosChordV {K : Type*} [CommRing K] (W : WeierstrassCurve K)
    (z₁ z₂ w₂ : K) : K :=
  z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + W.a₁ * w₂ +
    W.a₂ * (z₂ + z₁) * w₂ + W.a₄ * w₂ ^ 2

private def nosLineC₃ {K : Type*} [CommRing K] (W : WeierstrassCurve K) (a : K) : K :=
  1 + W.a₂ * a + W.a₄ * a ^ 2 + W.a₆ * a ^ 3

private def nosLineC₂ {K : Type*} [CommRing K] (W : WeierstrassCurve K) (a b : K) : K :=
  W.a₁ * a + W.a₂ * b + W.a₃ * a ^ 2 + 2 * W.a₄ * a * b +
    3 * W.a₆ * a ^ 2 * b

private def nosLineQ₂ {K : Type*} [CommRing K] (W : WeierstrassCurve K) (l : K) : K :=
  l ^ 2 + W.a₁ * l - W.a₂

private def nosLineQ₁ {K : Type*} [CommRing K] (W : WeierstrassCurve K) (l c : K) : K :=
  2 * l * c + W.a₁ * c + W.a₃ * l - W.a₄

private def nosLineQ₀ {K : Type*} [CommRing K] (W : WeierstrassCurve K) (c : K) : K :=
  c ^ 2 + W.a₃ * c - W.a₆

private lemma nos_local_equation {F : Type*} [Field F] (W : WeierstrassCurve F)
    {x y : F} (h : WeierstrassCurve.Affine.Equation W x y) (hy : y ≠ 0) :
    let z := -x / y
    let w := -1 / y
    nosLocalEquation W z w := by
  rw [WeierstrassCurve.Affine.equation_iff (W := W) x y] at h
  dsimp [nosLocalEquation]
  field_simp [hy]
  linear_combination -h

private lemma nos_chord_identity {K : Type*} [CommRing K] (W : WeierstrassCurve K)
    {z₁ z₂ w₁ w₂ : K} (h₁ : nosLocalEquation W z₁ w₁)
    (h₂ : nosLocalEquation W z₂ w₂) :
    (w₂ - w₁) * nosChordU W z₁ w₁ w₂ =
      (z₂ - z₁) * nosChordV W z₁ z₂ w₂ := by
  dsimp [nosLocalEquation, nosChordU, nosChordV] at h₁ h₂ ⊢
  linear_combination h₂ - h₁

private lemma nos_line_root {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x y l c : K} (h : WeierstrassCurve.Affine.Equation W x y)
    (hline : y = l * x + c) :
    -x ^ 3 + nosLineQ₂ W l * x ^ 2 + nosLineQ₁ W l c * x + nosLineQ₀ W c = 0 := by
  rw [WeierstrassCurve.Affine.equation_iff (W := W) x y] at h
  rw [hline] at h
  dsimp [nosLineQ₂, nosLineQ₁, nosLineQ₀]
  linear_combination h

private lemma nos_secant_symmetric {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x₁ x₂ x₃ l c : K} (hs₁ : nosLineQ₂ W l = x₁ + x₂ + x₃)
    (h₁ : -x₁ ^ 3 + nosLineQ₂ W l * x₁ ^ 2 + nosLineQ₁ W l c * x₁ +
      nosLineQ₀ W c = 0)
    (h₂ : -x₂ ^ 3 + nosLineQ₂ W l * x₂ ^ 2 + nosLineQ₁ W l c * x₂ +
      nosLineQ₀ W c = 0)
    (hx : x₁ ≠ x₂) :
    nosLineQ₁ W l c = -(x₁ * x₂ + x₁ * x₃ + x₂ * x₃) ∧
      nosLineQ₀ W c = x₁ * x₂ * x₃ := by
  have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hdiff : (x₁ - x₂) *
      (-(x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) + nosLineQ₂ W l * (x₁ + x₂) +
        nosLineQ₁ W l c) = 0 := by
    linear_combination h₁ - h₂
  have hs := (mul_eq_zero.mp hdiff).resolve_left hdx
  constructor
  · linear_combination hs - (x₁ + x₂) * hs₁
  · linear_combination h₁ - x₁ * hs + x₁ * x₂ * hs₁

private lemma nos_transformed_leading {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x₁ x₂ x₃ y₁ y₂ y₃ l c : K}
    (hs₁ : nosLineQ₂ W l = x₁ + x₂ + x₃)
    (hs₂ : nosLineQ₁ W l c = -(x₁ * x₂ + x₁ * x₃ + x₂ * x₃))
    (hs₃ : nosLineQ₀ W c = x₁ * x₂ * x₃)
    (hy₁eq : y₁ = l * x₁ + c) (hy₂eq : y₂ = l * x₂ + c)
    (hy₃eq : y₃ = l * x₃ + c) (hc : c ≠ 0) :
    nosLineC₃ W (-l / c) = y₁ * y₂ * y₃ / c ^ 3 := by
  have hD : (l * x₁ + c) * (l * x₂ + c) * (l * x₃ + c) =
      c ^ 3 - W.a₂ * l * c ^ 2 + W.a₄ * l ^ 2 * c - W.a₆ * l ^ 3 := by
    dsimp [nosLineQ₂, nosLineQ₁, nosLineQ₀] at hs₁ hs₂ hs₃
    linear_combination -l * c ^ 2 * hs₁ + l ^ 2 * c * hs₂ - l ^ 3 * hs₃
  rw [hy₁eq, hy₂eq, hy₃eq, hD]
  dsimp [nosLineC₃]
  field_simp [hc]
  ring

private lemma nos_transformed_vieta {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x₁ x₂ x₃ y₁ y₂ y₃ l c : K}
    (hs₁ : nosLineQ₂ W l = x₁ + x₂ + x₃)
    (hs₂ : nosLineQ₁ W l c = -(x₁ * x₂ + x₁ * x₃ + x₂ * x₃))
    (hs₃ : nosLineQ₀ W c = x₁ * x₂ * x₃)
    (hy₁eq : y₁ = l * x₁ + c) (hy₂eq : y₂ = l * x₂ + c)
    (hy₃eq : y₃ = l * x₃ + c)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0) (hc : c ≠ 0) :
    nosLineC₃ W (-l / c) * (-x₁ / y₁ + -x₂ / y₂ + -x₃ / y₃) +
      nosLineC₂ W (-l / c) (-1 / c) = 0 := by
  have hN :
      x₁ * (l * x₂ + c) * (l * x₃ + c) +
          x₂ * (l * x₁ + c) * (l * x₃ + c) +
          x₃ * (l * x₁ + c) * (l * x₂ + c) =
        -W.a₁ * l * c ^ 2 - W.a₂ * c ^ 2 + W.a₃ * l ^ 2 * c +
          2 * W.a₄ * l * c - 3 * W.a₆ * l ^ 2 := by
    dsimp [nosLineQ₂, nosLineQ₁, nosLineQ₀] at hs₁ hs₂ hs₃
    linear_combination -c ^ 2 * hs₁ + 2 * l * c * hs₂ - 3 * l ^ 2 * hs₃
  have hC₂ : nosLineC₂ W (-l / c) (-1 / c) =
      (x₁ * (l * x₂ + c) * (l * x₃ + c) +
          x₂ * (l * x₁ + c) * (l * x₃ + c) +
          x₃ * (l * x₁ + c) * (l * x₂ + c)) / c ^ 3 := by
    rw [hN]
    dsimp [nosLineC₂]
    field_simp [hc]
    ring
  rw [nos_transformed_leading W hs₁ hs₂ hs₃ hy₁eq hy₂eq hy₃eq hc, hC₂]
  rw [hy₁eq] at hy₁ ⊢
  rw [hy₂eq] at hy₂ ⊢
  rw [hy₃eq] at hy₃ ⊢
  field_simp [hy₁, hy₂, hy₃, hc]
  ring

private lemma nos_tangent_symmetric {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x x₃ l c : K} (hs₁ : nosLineQ₂ W l = x + x + x₃)
    (hroot : -x ^ 3 + nosLineQ₂ W l * x ^ 2 + nosLineQ₁ W l c * x +
      nosLineQ₀ W c = 0)
    (hderiv : -3 * x ^ 2 + 2 * nosLineQ₂ W l * x + nosLineQ₁ W l c = 0) :
    nosLineQ₁ W l c = -(x * x + x * x₃ + x * x₃) ∧
      nosLineQ₀ W c = x * x * x₃ := by
  constructor
  · linear_combination hderiv - 2 * x * hs₁
  · linear_combination hroot - x * hderiv + x ^ 2 * hs₁

private lemma nos_tangent_derivative_of_mul {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x y l c : K} (hc : c = y - l * x)
    (hl : l * (2 * y + W.a₁ * x + W.a₃) =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) :
    -3 * x ^ 2 + 2 * nosLineQ₂ W l * x + nosLineQ₁ W l c = 0 := by
  rw [hc]
  dsimp [nosLineQ₂, nosLineQ₁]
  linear_combination hl

private lemma nos_transformed_line {K : Type*} [Field K]
    {x y l c : K} (hy : y ≠ 0) (hc : c ≠ 0) (hline : y = l * x + c) :
    -1 / y = (-l / c) * (-x / y) + -1 / c := by
  field_simp [hy, hc]
  linear_combination hline

private lemma nos_line_slope {K : Type*} [Field K]
    {z₁ z₂ w₁ w₂ a b : K} (hz : z₁ ≠ z₂)
    (h₁ : w₁ = a * z₁ + b) (h₂ : w₂ = a * z₂ + b) :
    a = (w₂ - w₁) / (z₂ - z₁) ∧ b = w₁ - a * z₁ := by
  have hdz : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hz.symm
  constructor
  · apply (eq_div_iff hdz).mpr
    linear_combination h₁ - h₂
  · linear_combination -h₁

private lemma nos_tangent_transform {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x y z w l c : K} (h : WeierstrassCurve.Affine.Equation W x y) (hy : y ≠ 0)
    (hden : 2 * y + W.a₁ * x + W.a₃ ≠ 0)
    (hz : z = -x / y) (hw : w = -1 / y)
    (hlmul : l * (2 * y + W.a₁ * x + W.a₃) =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y)
    (hc : c = y - l * x) (hU : nosChordU W z w w ≠ 0) :
    c ≠ 0 ∧ -l / c = nosChordV W z z w / nosChordU W z w w ∧
      -1 / c = w - (nosChordV W z z w / nosChordU W z w w) * z := by
  have hcurve := (WeierstrassCurve.Affine.equation_iff (W := W) x y).mp h
  have hUy : nosChordU W z w w * y ^ 2 = x ^ 3 - W.a₄ * x - 2 * W.a₆ + W.a₃ * y := by
    rw [hz, hw]
    dsimp [nosChordU]
    field_simp [hy]
    linear_combination hcurve
  have hVy : nosChordV W z z w * y ^ 2 =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [hz, hw]
    dsimp [nosChordV]
    field_simp [hy]
    ring
  have hcD : c * (2 * y + W.a₁ * x + W.a₃) = -(nosChordU W z w w * y ^ 2) := by
    rw [hc]
    linear_combination 2 * hcurve + hUy - x * hlmul
  have hc0 : c ≠ 0 := by
    intro hczero
    rw [hczero, zero_mul] at hcD
    have hzero : nosChordU W z w w * y ^ 2 = 0 := by
      linear_combination hcD
    exact (mul_ne_zero hU (pow_ne_zero 2 hy)) hzero
  have ha : -l / c = nosChordV W z z w / nosChordU W z w w := by
    apply (div_eq_div_iff hc0 hU).mpr
    apply mul_right_cancel₀ hden
    linear_combination -nosChordU W z w w * hlmul - nosChordV W z z w * hcD +
      nosChordU W z w w * hVy
  refine ⟨hc0, ha, ?_⟩
  have hline : y = l * x + c := by
    rw [hc]
    ring
  rw [← ha, hw, hz]
  linear_combination -nos_transformed_line hy hc0 hline

private lemma nos_chord_z_ne {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ : K} (hx : x₁ ≠ x₂)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hz₁ : z₁ = -x₁ / y₁) (hz₂ : z₂ = -x₂ / y₂)
    (hw₁ : w₁ = -1 / y₁) (hw₂ : w₂ = -1 / y₂)
    (h₁ : nosLocalEquation W z₁ w₁) (h₂ : nosLocalEquation W z₂ w₂)
    (hU : nosChordU W z₁ w₁ w₂ ≠ 0) : z₁ ≠ z₂ := by
  intro hz
  have hid := nos_chord_identity W h₁ h₂
  have hzsub : z₂ - z₁ = 0 := sub_eq_zero.mpr hz.symm
  rw [hzsub, zero_mul] at hid
  have hwsub : w₂ - w₁ = 0 := (mul_eq_zero.mp hid).resolve_right hU
  have hw : w₁ = w₂ := (sub_eq_zero.mp hwsub).symm
  apply hx
  rw [hz₁, hz₂] at hz
  rw [hw₁, hw₂] at hw
  field_simp [hy₁, hy₂] at hz hw
  have hyEq : y₁ = y₂ := by
    linear_combination hw
  rw [hyEq] at hz
  apply mul_right_cancel₀ hy₂
  simpa only [neg_inj, mul_comm] using hz

private lemma nos_line_intercept_ne {K : Type*} [Field K]
    {x₁ x₂ y₁ y₂ l c : K} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hy₁eq : y₁ = l * x₁ + c) (hy₂eq : y₂ = l * x₂ + c)
    (hz : -x₁ / y₁ ≠ -x₂ / y₂) : c ≠ 0 := by
  intro hc
  apply hz
  apply (div_eq_div_iff hy₁ hy₂).mpr
  rw [hy₁eq, hy₂eq, hc]
  ring

private lemma nos_chord_U_unit {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {z₁ z₂ w₁ w₂ : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (hz₁ : A.valuation z₁ < 1) (hz₂ : A.valuation z₂ ≤ A.valuation z₁)
    (hw₁ : A.valuation w₁ = A.valuation z₁ ^ 3)
    (hw₂ : A.valuation w₂ = A.valuation z₂ ^ 3) :
    A.valuation (nosChordU W z₁ w₁ w₂) = 1 := by
  let v := A.valuation
  have hz₂' : v z₂ < 1 := hz₂.trans_lt hz₁
  have hw₁' : v w₁ < 1 := hw₁.trans_lt (pow_lt_one₀ zero_le hz₁ (by decide))
  have hw₂' : v w₂ < 1 := hw₂.trans_lt (pow_lt_one₀ zero_le hz₂' (by decide))
  have hz₁A : z₁ ∈ A := A.mem_of_valuation_le_one _ hz₁.le
  have hw₁A : w₁ ∈ A := A.mem_of_valuation_le_one _ hw₁'.le
  have hw₂A : w₂ ∈ A := A.mem_of_valuation_le_one _ hw₂'.le
  rw [show nosChordU W z₁ w₁ w₂ =
      1 - ((W.a₁ + W.a₂ * z₁) * z₁ + (W.a₃ + W.a₄ * z₁ + W.a₆ * w₂) * (w₂ + w₁) +
        W.a₆ * w₁ * w₁) by
      simp only [nosChordU]
      ring]
  apply v.map_one_sub_of_lt
  refine v.map_add_lt (v.map_add_lt ?_ ?_) ?_
  · exact (nos_valuation_mul_le A (add_mem ha₁ (mul_mem ha₂ hz₁A)) _).trans_lt hz₁
  · exact (nos_valuation_mul_le A (add_mem (add_mem ha₃ (mul_mem ha₄ hz₁A))
      (mul_mem ha₆ hw₂A)) _).trans_lt (v.map_add_lt hw₂' hw₁')
  · exact (nos_valuation_mul_le A (mul_mem ha₆ hw₁A) _).trans_lt hw₁'

private lemma nos_chord_V_bound {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {z₁ z₂ w₂ : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₄ : W.a₄ ∈ A)
    (hz₁ : A.valuation z₁ < 1) (hz₂ : A.valuation z₂ ≤ A.valuation z₁)
    (hw₂ : A.valuation w₂ = A.valuation z₂ ^ 3) :
    A.valuation (nosChordV W z₁ z₂ w₂) ≤ A.valuation z₁ ^ 2 := by
  let v := A.valuation
  have hw₂b : v w₂ ≤ v z₁ ^ 2 := by
    rw [hw₂]
    exact (pow_le_pow_left₀ zero_le hz₂ 3).trans
      (pow_right_anti₀ zero_le hz₁.le (by decide : 2 ≤ 3))
  have hz₁A : z₁ ∈ A := A.mem_of_valuation_le_one _ hz₁.le
  have hz₂A : z₂ ∈ A := A.mem_of_valuation_le_one _ (hz₂.trans hz₁.le)
  have hw₂A : w₂ ∈ A :=
    A.mem_of_valuation_le_one _ (hw₂b.trans (pow_le_one₀ zero_le hz₁.le))
  rw [show nosChordV W z₁ z₂ w₂ = z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 +
      (W.a₁ + W.a₂ * (z₂ + z₁) + W.a₄ * w₂) * w₂ by
    simp only [nosChordV]
    ring]
  refine v.map_add_le (v.map_add_le (v.map_add_le ?_ ?_) (v.map_pow _ _).le) ?_
  · exact (v.map_pow _ _).trans_le (pow_le_pow_left₀ zero_le hz₂ 2)
  · rw [v.map_mul, pow_two]
    exact mul_le_mul_of_nonneg_right hz₂ zero_le
  · exact (nos_valuation_mul_le A (add_mem (add_mem ha₁ (mul_mem ha₂ (add_mem hz₂A hz₁A)))
      (mul_mem ha₄ hw₂A)) _).trans hw₂b

private lemma nos_chord_slope_bound {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {z₁ z₂ w₁ w₂ : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (hz₁ : A.valuation z₁ < 1) (hz₂ : A.valuation z₂ ≤ A.valuation z₁)
    (hw₁ : A.valuation w₁ = A.valuation z₁ ^ 3)
    (hw₂ : A.valuation w₂ = A.valuation z₂ ^ 3)
    (h₁ : nosLocalEquation W z₁ w₁) (h₂ : nosLocalEquation W z₂ w₂)
    (hz : z₁ ≠ z₂) :
    A.valuation ((w₂ - w₁) / (z₂ - z₁)) ≤ A.valuation z₁ ^ 2 := by
  let v := A.valuation
  have hU := nos_chord_U_unit W A ha₁ ha₂ ha₃ ha₄ ha₆ hz₁ hz₂ hw₁ hw₂
  have hV := nos_chord_V_bound W A ha₁ ha₂ ha₄ hz₁ hz₂ hw₂
  have hU0 : nosChordU W z₁ w₁ w₂ ≠ 0 := v.ne_zero_iff.mp (hU.trans_ne one_ne_zero)
  have hdz : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hz.symm
  have hslope : (w₂ - w₁) / (z₂ - z₁) =
      nosChordV W z₁ z₂ w₂ / nosChordU W z₁ w₁ w₂ := by
    field_simp [hdz, hU0]
    simpa only [mul_comm] using nos_chord_identity W h₁ h₂
  rw [hslope, v.map_div, hU, div_one]
  exact hV

private lemma nos_tangent_slope_bound {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {z w : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (hz : A.valuation z < 1) (hw : A.valuation w = A.valuation z ^ 3) :
    A.valuation (nosChordV W z z w / nosChordU W z w w) ≤ A.valuation z ^ 2 := by
  rw [A.valuation.map_div, nos_chord_U_unit W A ha₁ ha₂ ha₃ ha₄ ha₆ hz le_rfl hw hw,
    div_one]
  exact nos_chord_V_bound W A ha₁ ha₂ ha₄ hz le_rfl hw

private lemma nos_line_coefficients_bound {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {a b : K} {s : A.ValueGroup}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (hs : s < 1) (ha : A.valuation a ≤ s ^ 2)
    (hb : A.valuation b ≤ s ^ 3) :
    A.valuation (nosLineC₃ W a) = 1 ∧
      A.valuation (nosLineC₂ W a b) ≤ s ^ 2 := by
  let v := A.valuation
  have hs₃₂ : s ^ 3 ≤ s ^ 2 := pow_right_anti₀ zero_le hs.le (by decide)
  have halt : v a < 1 := ha.trans_lt (pow_lt_one₀ zero_le hs (by decide))
  have haA : a ∈ A := A.mem_of_valuation_le_one _ halt.le
  have hbA : b ∈ A :=
    A.mem_of_valuation_le_one _ (hb.trans (pow_le_one₀ zero_le hs.le))
  constructor
  · rw [show nosLineC₃ W a = 1 + (W.a₂ + W.a₄ * a + W.a₆ * a ^ 2) * a by
      simp only [nosLineC₃]
      ring]
    exact v.map_one_add_of_lt ((nos_valuation_mul_le A (add_mem (add_mem ha₂
      (mul_mem ha₄ haA)) (mul_mem ha₆ (pow_mem haA 2))) _).trans_lt halt)
  · rw [show nosLineC₂ W a b = (W.a₁ + W.a₃ * a + (2 : ℕ) * W.a₄ * b +
        (3 : ℕ) * W.a₆ * a * b) * a + W.a₂ * b by
      simp only [nosLineC₂]
      push_cast
      ring]
    refine v.map_add_le ((nos_valuation_mul_le A ?_ _).trans ha)
      ((nos_valuation_mul_le A ha₂ _).trans (hb.trans hs₃₂))
    exact add_mem (add_mem (add_mem ha₁ (mul_mem ha₃ haA))
      (mul_mem (mul_mem (natCast_mem A 2) ha₄) hbA))
      (mul_mem (mul_mem (mul_mem (natCast_mem A 3) ha₆) haA) hbA)

private lemma nos_line_intercept_bound {K : Type*} [Field K]
    (A : ValuationSubring K) {z w a : K} {s : A.ValueGroup}
    (hz : A.valuation z = s) (hw : A.valuation w = s ^ 3)
    (ha : A.valuation a ≤ s ^ 2) :
    A.valuation (w - a * z) ≤ s ^ 3 := by
  let v := A.valuation
  apply v.map_sub_le hw.le
  rw [v.map_mul, hz, pow_succ]
  exact mul_le_mul_of_nonneg_right ha zero_le

private lemma nos_vieta_sum_bound {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {z₁ z₂ z₃ a b : K} {s : A.ValueGroup}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) (hs : s < 1)
    (ha : A.valuation a ≤ s ^ 2) (hb : A.valuation b ≤ s ^ 3)
    (hvieta : nosLineC₃ W a * (z₁ + z₂ + z₃) + nosLineC₂ W a b = 0) :
    A.valuation (z₁ + z₂ + z₃) ≤ s ^ 2 := by
  let v := A.valuation
  obtain ⟨hC₃, hC₂⟩ := nos_line_coefficients_bound W A ha₁ ha₂ ha₃ ha₄ ha₆ hs ha hb
  have heq : nosLineC₃ W a * (z₁ + z₂ + z₃) = -nosLineC₂ W a b := by
    linear_combination hvieta
  have hval := congrArg v heq
  simp only [Valuation.map_mul, Valuation.map_neg] at hval
  change v (nosLineC₃ W a) = 1 at hC₃
  rw [hC₃, one_mul] at hval
  change v (z₁ + z₂ + z₃) ≤ s ^ 2
  rw [hval]
  exact hC₂

private lemma nos_neg_z_formula {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x y : K} (hy : y ≠ 0) (hneg : WeierstrassCurve.Affine.negY W x y ≠ 0) :
    -x / WeierstrassCurve.Affine.negY W x y =
      -(-x / y) / (1 - W.a₁ * (-x / y) - W.a₃ * (-1 / y)) := by
  simp only [WeierstrassCurve.Affine.negY] at hneg ⊢
  have hpos : x * W.a₁ + y + W.a₃ ≠ 0 := by
    intro h
    apply hneg
    linear_combination -h
  field_simp [hy, hneg, hpos]
  rw [show -y - x * W.a₁ - W.a₃ = -(x * W.a₁ + y + W.a₃) by ring,
    show y - -(x * W.a₁) - -W.a₃ = x * W.a₁ + y + W.a₃ by ring, div_neg]
  ring

private lemma nos_neg_parameter {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {z w : K}
    (ha₁ : W.a₁ ∈ A) (ha₃ : W.a₃ ∈ A)
    (hz : A.valuation z < 1) (hz0 : z ≠ 0)
    (hw : A.valuation w = A.valuation z ^ 3) :
    let d := 1 - W.a₁ * z - W.a₃ * w
    A.valuation d = 1 ∧ A.valuation (-z / d + z) < A.valuation z ∧
      A.valuation (-z / d) = A.valuation z := by
  let v := A.valuation
  let d := 1 - W.a₁ * z - W.a₃ * w
  have hw' : v w < 1 := hw.trans_lt (pow_lt_one₀ zero_le hz (by decide))
  have ht : v (W.a₁ * z + W.a₃ * w) < 1 :=
    v.map_add_lt ((nos_valuation_mul_le A ha₁ z).trans_lt hz)
      ((nos_valuation_mul_le A ha₃ w).trans_lt hw')
  have hd : v d = 1 := by
    change v (1 - W.a₁ * z - W.a₃ * w) = 1
    rw [show 1 - W.a₁ * z - W.a₃ * w = 1 - (W.a₁ * z + W.a₃ * w) by ring]
    exact v.map_one_sub_of_lt ht
  have hd0 : d ≠ 0 := v.ne_zero_iff.mp (hd.trans_ne one_ne_zero)
  have hdsub : v (d - 1) < 1 := by
    change v ((1 - W.a₁ * z - W.a₃ * w) - 1) < 1
    rw [show (1 - W.a₁ * z - W.a₃ * w) - 1 =
      -(W.a₁ * z + W.a₃ * w) by ring, v.map_neg]
    exact ht
  refine ⟨hd, ?_, ?_⟩
  · rw [show -z / d + z = z * (d - 1) / d by field_simp [hd0]; ring,
      v.map_div, v.map_mul, hd, div_one]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hdsub (v.pos_iff.mpr hz0)
  · change v (-z / d) = v z
    rw [v.map_div, v.map_neg, hd, div_one]

/-- Let `A` be a valuation subring of a field `K`. If `p` is a monic polynomial over `A` and
`x : K` is a root of `p`, then `x ∈ A`. -/
private lemma nos_mem_of_monic_root {K : Type*} [Field K] (A : ValuationSubring K) {x : K}
    (p : Polynomial A) (hp : p.Monic) (hx : Polynomial.aeval x p = 0) : x ∈ A := by
  obtain ⟨xA, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp ⟨p, hp, hx⟩
  exact xA.property

private def nosIntegralCurve {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A)
    (ha₃ : W.a₃ ∈ A) (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) : WeierstrassCurve A :=
  ⟨⟨W.a₁, ha₁⟩, ⟨W.a₂, ha₂⟩, ⟨W.a₃, ha₃⟩, ⟨W.a₄, ha₄⟩, ⟨W.a₆, ha₆⟩⟩

private lemma nos_y_mem_of_x_mem {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {x y : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) (hx : x ∈ A)
    (hxy : WeierstrassCurve.Affine.Equation W x y) : y ∈ A := by
  let WA := nosIntegralCurve W A ha₁ ha₂ ha₃ ha₄ ha₆
  let xA : A := ⟨x, hx⟩
  refine nos_mem_of_monic_root A (Polynomial.X ^ 2 + Polynomial.C (WA.a₁ * xA + WA.a₃) *
    Polynomial.X - Polynomial.C (xA ^ 3 + WA.a₂ * xA ^ 2 + WA.a₄ * xA + WA.a₆))
    (by monicity!) ?_
  rw [WeierstrassCurve.Affine.equation_iff (W := W) x y] at hxy
  simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  change y ^ 2 + (W.a₁ * x + W.a₃) * y -
    (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0
  linear_combination hxy

private lemma nos_x_mem_of_y_mem {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {x y : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) (hy : y ∈ A)
    (hxy : WeierstrassCurve.Affine.Equation W x y) : x ∈ A := by
  let WA := nosIntegralCurve W A ha₁ ha₂ ha₃ ha₄ ha₆
  let yA : A := ⟨y, hy⟩
  refine nos_mem_of_monic_root A (Polynomial.X ^ 3 + Polynomial.C WA.a₂ * Polynomial.X ^ 2 +
    Polynomial.C (WA.a₄ - WA.a₁ * yA) * Polynomial.X +
      Polynomial.C (WA.a₆ - yA ^ 2 - WA.a₃ * yA)) (by monicity!) ?_
  rw [WeierstrassCurve.Affine.equation_iff (W := W) x y] at hxy
  simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  change x ^ 3 + W.a₂ * x ^ 2 + (W.a₄ - W.a₁ * y) * x +
    (W.a₆ - y ^ 2 - W.a₃ * y) = 0
  linear_combination -hxy

private lemma nos_cubic_dominant {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {x : K} (ha₂ : W.a₂ ∈ A) (ha₄ : W.a₄ ∈ A)
    (ha₆ : W.a₆ ∈ A) (hx : x ∉ A) :
    A.valuation (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) =
      A.valuation (x ^ 3) := by
  let v := A.valuation
  have hxv : 1 < v x := lt_of_not_ge (mt (A.valuation_le_one_iff x).mp hx)
  have hpow {m : ℕ} (hm : m < 3) : v (x ^ m) < v (x ^ 3) := by
    simpa only [v.map_pow] using pow_lt_pow_right₀ hxv hm
  have h₂ := (nos_valuation_mul_le A ha₂ (x ^ 2)).trans_lt (hpow (by decide))
  have h₄ := (nos_valuation_mul_le A ha₄ (x ^ 1)).trans_lt (hpow (by decide))
  have h₆ := (nos_valuation_mul_le A ha₆ (x ^ 0)).trans_lt (hpow (by decide))
  rw [pow_one] at h₄
  rw [pow_zero, mul_one] at h₆
  rw [add_assoc, add_assoc]
  exact v.map_add_eq_of_lt_left (v.map_add_lt h₂ (v.map_add_lt h₄ h₆))

private lemma nos_nonintegral_valuations {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {x y : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) (hx : x ∉ A)
    (hxy : WeierstrassCurve.Affine.Equation W x y) :
    y ∉ A ∧ A.valuation x < A.valuation y ∧
      A.valuation (y ^ 2) = A.valuation (x ^ 3) := by
  let v := A.valuation
  have hy : y ∉ A := fun hy ↦ hx (nos_x_mem_of_y_mem W A ha₁ ha₂ ha₃ ha₄ ha₆ hy hxy)
  have hxv : 1 < v x := lt_of_not_ge (mt (A.valuation_le_one_iff x).mp hx)
  have hyv : 1 < v y := lt_of_not_ge (mt (A.valuation_le_one_iff y).mp hy)
  have ha₁xy : v (W.a₁ * x * y) ≤ v x * v y := by
    rw [mul_assoc, ← v.map_mul]
    exact nos_valuation_mul_le A ha₁ _
  have ha₃y : v (W.a₃ * y) ≤ v y := nos_valuation_mul_le A ha₃ y
  have hrhs := nos_cubic_dominant W A ha₂ ha₄ ha₆ hx
  have heq := congrArg v ((WeierstrassCurve.Affine.equation_iff (W := W) x y).mp hxy)
  have hvxy : v x < v y := by
    by_contra h
    have hyx : v y ≤ v x := le_of_not_gt h
    have hlhs : v (y ^ 2 + W.a₁ * x * y + W.a₃ * y) ≤ v x ^ 2 := by
      refine v.map_add_le (v.map_add_le ?_ (ha₁xy.trans ?_))
        (ha₃y.trans (hyx.trans (le_self_pow₀ hxv.le two_ne_zero)))
      · exact (v.map_pow _ _).trans_le (pow_le_pow_left₀ zero_le hyx 2)
      · rw [pow_two]
        exact mul_le_mul_of_nonneg_left hyx zero_le
    rw [heq, hrhs, v.map_pow] at hlhs
    exact hlhs.not_gt (pow_lt_pow_right₀ hxv (by decide))
  have hrest : v (W.a₁ * x * y + W.a₃ * y) < v (y ^ 2) := by
    rw [v.map_pow, pow_two]
    exact v.map_add_lt
      (ha₁xy.trans_lt (mul_lt_mul_of_pos_right hvxy (zero_lt_one.trans hyv)))
      (ha₃y.trans_lt (lt_mul_self hyv))
  refine ⟨hy, hvxy, ?_⟩
  rw [← v.map_add_eq_of_lt_left hrest, ← add_assoc, heq, hrhs]

private lemma nos_local_coordinate_valuations {K : Type*} [Field K]
    (W : WeierstrassCurve K) (A : ValuationSubring K) {x y : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) (hx : x ∉ A)
    (hxy : WeierstrassCurve.Affine.Equation W x y) :
    y ≠ 0 ∧ -x / y ∈ A.nonunits ∧
      A.valuation (-1 / y) = A.valuation (-x / y) ^ 3 := by
  let v := A.valuation
  obtain ⟨hy, hvxy, hpow⟩ := nos_nonintegral_valuations W A ha₁ ha₂ ha₃ ha₄ ha₆ hx hxy
  have hy0 : y ≠ 0 := fun h ↦ hy (h ▸ A.zero_mem)
  have hvy0 : v y ≠ 0 := v.ne_zero_iff.mpr hy0
  refine ⟨hy0, ?_, ?_⟩
  · rw [A.mem_nonunits_iff]
    simp only [Valuation.map_div, Valuation.map_neg]
    exact (div_lt_one₀ (v.pos_iff.mpr hy0)).mpr hvxy
  · simp only [Valuation.map_div, Valuation.map_neg, Valuation.map_one]
    rw [div_pow]
    have hpow' : (v y) ^ 2 = (v x) ^ 3 := by
      simpa only [v, Valuation.map_pow] using hpow
    rw [← hpow']
    apply (div_eq_div_iff hvy0 (pow_ne_zero 3 hvy0)).mpr
    simp only [one_mul, pow_succ]

private lemma nos_neg_coordinate {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {x y : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) (hx : x ∉ A)
    (h : WeierstrassCurve.Affine.Equation W x y) :
    A.valuation (-x / WeierstrassCurve.Affine.negY W x y + -x / y) <
      A.valuation (-x / y) := by
  obtain ⟨hy, hznonunit, hw⟩ :=
    nos_local_coordinate_valuations W A ha₁ ha₂ ha₃ ha₄ ha₆ hx h
  have hzlt : A.valuation (-x / y) < 1 := A.mem_nonunits_iff.mpr hznonunit
  have hx0 : x ≠ 0 := fun hzero ↦ hx (hzero ▸ A.zero_mem)
  have hz0 : -x / y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx0) hy
  have hneg : WeierstrassCurve.Affine.negY W x y ≠ 0 := by
    intro hzero
    have hyneg : WeierstrassCurve.Affine.negY W x y ∈ A := hzero ▸ A.zero_mem
    exact hx (nos_x_mem_of_y_mem W A ha₁ ha₂ ha₃ ha₄ ha₆ hyneg
      ((WeierstrassCurve.Affine.equation_neg x y).mpr h))
  have hform := nos_neg_z_formula W hy hneg
  obtain ⟨_, herr, _⟩ := nos_neg_parameter W A ha₁ ha₃ hzlt hz0 hw
  rw [hform]
  exact herr

/-- Let `W` be a Weierstrass curve over a field `K` and `A` a valuation subring of `K` with
`a₁, a₂, a₃, a₄, a₆ ∈ A`. Let `(x₃, y₃)` satisfy the equation of `W`, and let the points
`(x₁, y₁)`, `(x₂, y₂)`, `(x₃, y₃)` lie on the line `y = l * x + c` with `c ≠ 0`, `y₁ ≠ 0` and
`y₂ ≠ 0`. Assume that `x₁ + x₂ + x₃`, `-(x₁ * x₂ + x₁ * x₃ + x₂ * x₃)` and `x₁ * x₂ * x₃` are
`nosLineQ₂ W l`, `nosLineQ₁ W l c` and `nosLineQ₀ W c`. If `0 < s < 1`, `v (-x₁ / y₁) = s`,
`v (-x₂ / y₂) ≤ s`, `v (-l / c) ≤ s ^ 2` and `v (-1 / c) ≤ s ^ 3`, where `v = A.valuation`, then
`x₃ ∉ A` and the parameter `-x₃ / negY W x₃ y₃` of the negative of `(x₃, y₃)` differs from
`-x₁ / y₁ + -x₂ / y₂` by an element of valuation less than `s`. -/
private lemma nos_finish_add {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {x₁ x₂ x₃ y₁ y₂ y₃ l c : K} {s : A.ValueGroup}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (h₃ : WeierstrassCurve.Affine.Equation W x₃ y₃)
    (hs₁ : nosLineQ₂ W l = x₁ + x₂ + x₃)
    (hs₂ : nosLineQ₁ W l c = -(x₁ * x₂ + x₁ * x₃ + x₂ * x₃))
    (hs₃ : nosLineQ₀ W c = x₁ * x₂ * x₃)
    (hy₁eq : y₁ = l * x₁ + c) (hy₂eq : y₂ = l * x₂ + c) (hy₃eq : y₃ = l * x₃ + c)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hc : c ≠ 0)
    (hs0 : 0 < s) (hs : s < 1) (hz₁ : A.valuation (-x₁ / y₁) = s)
    (hz₂ : A.valuation (-x₂ / y₂) ≤ s) (ha : A.valuation (-l / c) ≤ s ^ 2)
    (hb : A.valuation (-1 / c) ≤ s ^ 3) :
    x₃ ∉ A ∧ A.valuation
      (-x₃ / WeierstrassCurve.Affine.negY W x₃ y₃ - (-x₁ / y₁) - (-x₂ / y₂)) < s := by
  let v := A.valuation
  have hy₃ : y₃ ≠ 0 := by
    intro hy₃
    have hC₃ := (nos_line_coefficients_bound W A ha₁ ha₂ ha₃ ha₄ ha₆ hs ha hb).1
    rw [nos_transformed_leading W hs₁ hs₂ hs₃ hy₁eq hy₂eq hy₃eq hc, hy₃, mul_zero,
      zero_div, Valuation.map_zero] at hC₃
    exact zero_ne_one hC₃
  have hsum := nos_vieta_sum_bound W A ha₁ ha₂ ha₃ ha₄ ha₆ hs ha hb
    (nos_transformed_vieta W hs₁ hs₂ hs₃ hy₁eq hy₂eq hy₃eq hy₁ hy₂ hy₃ hc)
  have hs₂s : s ^ 2 < s := pow_lt_self_of_lt_one₀ hs0 hs (by decide)
  have hz₃le : v (-x₃ / y₃) ≤ s := by
    rw [show -x₃ / y₃ = (-x₁ / y₁ + -x₂ / y₂ + -x₃ / y₃) - -x₁ / y₁ - -x₂ / y₂ by ring]
    exact v.map_sub_le (v.map_sub_le (hsum.trans hs₂s.le) hz₁.le) hz₂
  have hw₃ : v (-1 / y₃) ≤ s ^ 3 := by
    rw [nos_transformed_line hy₃ hc hy₃eq]
    refine v.map_add_le ?_ hb
    rw [v.map_mul, pow_succ]
    exact mul_le_mul ha hz₃le zero_le (pow_nonneg zero_le 2)
  have hw₃lt : v (-1 / y₃) < 1 :=
    hw₃.trans_lt (pow_lt_one₀ zero_le hs (by decide))
  have hy₃not : y₃ ∉ A := by
    intro hyA
    have hyv : v y₃ ≤ 1 := (A.valuation_le_one_iff y₃).mpr hyA
    have hyv0 : 0 < v y₃ := v.pos_iff.mpr hy₃
    have hone : 1 ≤ v (-1 / y₃) := by
      simp only [v, Valuation.map_div, Valuation.map_neg, Valuation.map_one]
      simpa only [one_div] using (one_le_inv₀ hyv0).mpr hyv
    exact (not_lt_of_ge hone) hw₃lt
  have hx₃not : x₃ ∉ A := fun hxA ↦ hy₃not
    (nos_y_mem_of_x_mem W A ha₁ ha₂ ha₃ ha₄ ha₆ hxA h₃)
  refine ⟨hx₃not, ?_⟩
  have hnegerr := nos_neg_coordinate W A ha₁ ha₂ ha₃ ha₄ ha₆ hx₃not h₃
  rw [show -x₃ / WeierstrassCurve.Affine.negY W x₃ y₃ - -x₁ / y₁ - -x₂ / y₂ =
      (-x₃ / WeierstrassCurve.Affine.negY W x₃ y₃ + -x₃ / y₃) -
        (-x₁ / y₁ + -x₂ / y₂ + -x₃ / y₃) by ring]
  exact v.map_sub_lt (hnegerr.trans_le hz₃le) (hsum.trans_lt hs₂s)

private lemma nos_secant_add {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (A : ValuationSubring K) {x₁ x₂ y₁ y₂ : K}
    {s : A.ValueGroup} (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (h₁ : WeierstrassCurve.Affine.Equation W x₁ y₁)
    (h₂ : WeierstrassCurve.Affine.Equation W x₂ y₂)
    (hx₁ : x₁ ∉ A) (hx₂ : x₂ ∉ A) (hx : x₁ ≠ x₂) (hs0 : 0 < s)
    (hz₁val : A.valuation (-x₁ / y₁) = s) (hz₂val : A.valuation (-x₂ / y₂) ≤ s) :
    let l := WeierstrassCurve.Affine.slope W x₁ x₂ y₁ y₂
    let x₃ := WeierstrassCurve.Affine.addX W x₁ x₂ l
    let y₃ := WeierstrassCurve.Affine.negAddY W x₁ x₂ y₁ l
    x₃ ∉ A ∧ A.valuation
      (-x₃ / WeierstrassCurve.Affine.negY W x₃ y₃ - (-x₁ / y₁) - (-x₂ / y₂)) < s := by
  subst hz₁val
  let v := A.valuation
  let z₁ := -x₁ / y₁
  let z₂ := -x₂ / y₂
  let w₁ := -1 / y₁
  let w₂ := -1 / y₂
  let l := WeierstrassCurve.Affine.slope W x₁ x₂ y₁ y₂
  let c := y₁ - l * x₁
  let x₃ := WeierstrassCurve.Affine.addX W x₁ x₂ l
  let y₃ := WeierstrassCurve.Affine.negAddY W x₁ x₂ y₁ l
  obtain ⟨hy₁, hz₁nonunit, hw₁⟩ :=
    nos_local_coordinate_valuations W A ha₁ ha₂ ha₃ ha₄ ha₆ hx₁ h₁
  obtain ⟨hy₂, _, hw₂⟩ :=
    nos_local_coordinate_valuations W A ha₁ ha₂ ha₃ ha₄ ha₆ hx₂ h₂
  have hs : v z₁ < 1 := A.mem_nonunits_iff.mpr hz₁nonunit
  have hl : l = (y₁ - y₂) / (x₁ - x₂) := by
    exact WeierstrassCurve.Affine.slope_of_X_ne hx
  have hy₁line : y₁ = l * x₁ + c := by simp only [c]; ring
  have hy₂line : y₂ = l * x₂ + c := by
    simp only [c]
    rw [hl]
    field_simp [sub_ne_zero.mpr hx]
    ring
  have hs₁ : nosLineQ₂ W l = x₁ + x₂ + x₃ := by
    simp only [x₃, WeierstrassCurve.Affine.addX, nosLineQ₂]
    ring
  have hy₃line : y₃ = l * x₃ + c := by
    simp only [y₃, WeierstrassCurve.Affine.negAddY, x₃, c]
    ring
  have hlocal₁ : nosLocalEquation W z₁ w₁ := nos_local_equation W h₁ hy₁
  have hlocal₂ : nosLocalEquation W z₂ w₂ := nos_local_equation W h₂ hy₂
  have hU0 : nosChordU W z₁ w₁ w₂ ≠ 0 := v.ne_zero_iff.mp
    ((nos_chord_U_unit W A ha₁ ha₂ ha₃ ha₄ ha₆ hs hz₂val hw₁ hw₂).trans_ne one_ne_zero)
  have hzneq := nos_chord_z_ne W hx hy₁ hy₂ rfl rfl rfl rfl hlocal₁ hlocal₂ hU0
  have hc0 := nos_line_intercept_ne hy₁ hy₂ hy₁line hy₂line hzneq
  obtain ⟨haeq, hbeq⟩ := nos_line_slope hzneq (nos_transformed_line hy₁ hc0 hy₁line)
    (nos_transformed_line hy₂ hc0 hy₂line)
  have habound : v (-l / c) ≤ v z₁ ^ 2 := by
    rw [haeq]
    exact nos_chord_slope_bound W A ha₁ ha₂ ha₃ ha₄ ha₆ hs hz₂val hw₁ hw₂
      hlocal₁ hlocal₂ hzneq
  have hbbound : v (-1 / c) ≤ v z₁ ^ 3 := by
    rw [hbeq]
    exact nos_line_intercept_bound A rfl hw₁ habound
  obtain ⟨hs₂, hs₃⟩ := nos_secant_symmetric W hs₁ (nos_line_root W h₁ hy₁line)
    (nos_line_root W h₂ hy₂line) hx
  exact nos_finish_add W A ha₁ ha₂ ha₃ ha₄ ha₆
    (WeierstrassCurve.Affine.equation_negAdd h₁ h₂ (fun h ↦ hx h.1)) hs₁ hs₂ hs₃
    hy₁line hy₂line hy₃line hy₁ hy₂ hc0 hs0 hs rfl hz₂val habound hbbound

private lemma nos_tangent_add {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (A : ValuationSubring K) {x y : K} {s : A.ValueGroup}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (h : WeierstrassCurve.Affine.Equation W x y) (hx : x ∉ A)
    (hyneg : y ≠ WeierstrassCurve.Affine.negY W x y) (hs0 : 0 < s)
    (hzval : A.valuation (-x / y) = s) :
    let l := WeierstrassCurve.Affine.slope W x x y y
    let x₃ := WeierstrassCurve.Affine.addX W x x l
    let y₃ := WeierstrassCurve.Affine.negAddY W x x y l
    x₃ ∉ A ∧ A.valuation
      (-x₃ / WeierstrassCurve.Affine.negY W x₃ y₃ - (-x / y) - (-x / y)) < s := by
  subst hzval
  let v := A.valuation
  let z := -x / y
  let w := -1 / y
  let l := WeierstrassCurve.Affine.slope W x x y y
  let c := y - l * x
  let x₃ := WeierstrassCurve.Affine.addX W x x l
  let y₃ := WeierstrassCurve.Affine.negAddY W x x y l
  obtain ⟨hy, hznonunit, hw⟩ :=
    nos_local_coordinate_valuations W A ha₁ ha₂ ha₃ ha₄ ha₆ hx h
  have hs : v z < 1 := A.mem_nonunits_iff.mpr hznonunit
  have hden : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    intro hzero
    apply hyneg
    simp only [WeierstrassCurve.Affine.negY]
    linear_combination hzero
  have hlmul : l * (2 * y + W.a₁ * x + W.a₃) =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [← eq_div_iff hden]
    change WeierstrassCurve.Affine.slope W x x y y = _
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg]
    congr 1
    simp only [WeierstrassCurve.Affine.negY]
    ring
  have hyline : y = l * x + c := by simp only [c]; ring
  have hs₁ : nosLineQ₂ W l = x + x + x₃ := by
    simp only [x₃, WeierstrassCurve.Affine.addX, nosLineQ₂]
    ring
  have hy₃line : y₃ = l * x₃ + c := by
    simp only [y₃, WeierstrassCurve.Affine.negAddY, x₃, c]
    ring
  have hU0 : nosChordU W z w w ≠ 0 := v.ne_zero_iff.mp
    ((nos_chord_U_unit W A ha₁ ha₂ ha₃ ha₄ ha₆ hs le_rfl hw hw).trans_ne one_ne_zero)
  obtain ⟨hc0, haeq, hbeq⟩ := nos_tangent_transform W h hy hden rfl rfl hlmul rfl hU0
  have hslope := nos_tangent_slope_bound W A ha₁ ha₂ ha₃ ha₄ ha₆ hs hw
  have habound : v (-l / c) ≤ v z ^ 2 := by
    rw [haeq]
    exact hslope
  have hbbound : v (-1 / c) ≤ v z ^ 3 := by
    rw [hbeq]
    exact nos_line_intercept_bound A rfl hw hslope
  obtain ⟨hs₂, hs₃⟩ := nos_tangent_symmetric W hs₁ (nos_line_root W h hyline)
    (nos_tangent_derivative_of_mul W rfl hlmul)
  exact nos_finish_add W A ha₁ ha₂ ha₃ ha₄ ha₆
    (WeierstrassCurve.Affine.equation_negAdd h h (fun hxy ↦ hyneg hxy.2)) hs₁ hs₂ hs₃
    hyline hyline hy₃line hy hy hc0 hs0 hs rfl le_rfl habound hbbound

private def nosNear {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) : WeierstrassCurve.Affine.Point W → Prop
  | .zero => True
  | .some x _ _ => x ∉ A

private def nosZ {K : Type*} [Field K] (W : WeierstrassCurve K) :
    WeierstrassCurve.Affine.Point W → K
  | .zero => 0
  | .some x y _ => -x / y

private lemma nos_add_parameter {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (A : ValuationSubring K)
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    {P Q : WeierstrassCurve.Affine.Point W} {s : A.ValueGroup}
    (hP : nosNear W A P) (hQ : nosNear W A Q) (hs0 : 0 < s)
    (hzP : A.valuation (nosZ W P) = s) (hzQ : A.valuation (nosZ W Q) ≤ s) :
    nosNear W A (P + Q) ∧
      A.valuation (nosZ W (P + Q) - nosZ W P - nosZ W Q) < s := by
  let v := A.valuation
  cases P with
  | zero =>
      exfalso
      have hz : (0 : A.ValueGroup) = s := by simpa only [nosZ, Valuation.map_zero] using hzP
      exact (ne_of_gt hs0) hz.symm
  | some x₁ y₁ hp₁ =>
    change x₁ ∉ A at hP
    change v (-x₁ / y₁) = s at hzP
    cases Q with
    | zero =>
        constructor
        · exact hP
        · change v ((-x₁ / y₁) - (-x₁ / y₁) - 0) < s
          simpa only [sub_self, zero_sub, Valuation.map_zero] using hs0
    | some x₂ y₂ hp₂ =>
      change x₂ ∉ A at hQ
      change v (-x₂ / y₂) ≤ s at hzQ
      have h₁ : WeierstrassCurve.Affine.Equation W x₁ y₁ := hp₁.1
      have h₂ : WeierstrassCurve.Affine.Equation W x₂ y₂ := hp₂.1
      by_cases hver : x₁ = x₂ ∧ y₁ = WeierstrassCurve.Affine.negY W x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hver.1 hver.2]
        constructor
        · trivial
        · have herr := nos_neg_coordinate W A ha₁ ha₂ ha₃ ha₄ ha₆ hQ h₂
          have herrs := herr.trans_le hzQ
          change v (0 - (-x₁ / y₁) - (-x₂ / y₂)) < s
          rw [hver.1, hver.2]
          rw [show 0 - (-x₂ / WeierstrassCurve.Affine.negY W x₂ y₂) - (-x₂ / y₂) =
            -((-x₂ / WeierstrassCurve.Affine.negY W x₂ y₂) + -x₂ / y₂) by ring,
            v.map_neg]
          exact herrs
      · by_cases hx : x₁ = x₂
        · have hyne : y₁ ≠ WeierstrassCurve.Affine.negY W x₂ y₂ := fun hy ↦ hver ⟨hx, hy⟩
          have hyeq : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ hx hyne
          subst x₂
          subst y₂
          have hadd := nos_tangent_add W A ha₁ ha₂ ha₃ ha₄ ha₆ h₁ hP hyne hs0 hzP
          rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyne]
          simpa only [nosNear, nosZ, WeierstrassCurve.Affine.addY] using hadd
        · have hadd := nos_secant_add W A ha₁ ha₂ ha₃ ha₄ ha₆ h₁ h₂ hP hQ hx hs0 hzP hzQ
          rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
          simpa only [nosNear, nosZ, WeierstrassCurve.Affine.addY] using hadd

private lemma nos_nsmul_parameter {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (A : ValuationSubring K)
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    {P : WeierstrassCurve.Affine.Point W} {s : A.ValueGroup}
    (hP : nosNear W A P) (hs0 : 0 < s) (hzP : A.valuation (nosZ W P) = s) :
    ∀ m : ℕ, nosNear W A (m • P) ∧
      A.valuation (nosZ W (m • P) - (m : K) * nosZ W P) < s ∧
      A.valuation (nosZ W (m • P)) ≤ s := by
  let v := A.valuation
  intro m
  induction m with
  | zero =>
      constructor
      · trivial
      constructor
      · simpa only [zero_nsmul, nosZ, Nat.cast_zero, zero_mul, sub_zero,
          Valuation.map_zero] using hs0
      · simpa only [zero_nsmul, nosZ, Valuation.map_zero] using hs0.le
  | succ m ih =>
      obtain ⟨hnear, herr, hzle⟩ := ih
      obtain ⟨haddnear, hadderr⟩ :=
        nos_add_parameter W A ha₁ ha₂ ha₃ ha₄ ha₆ hP hnear hs0 hzP hzle
      have htotal : v (nosZ W (P + m • P) - ((m + 1 : ℕ) : K) * nosZ W P) < s := by
        rw [show nosZ W (P + m • P) - ((m + 1 : ℕ) : K) * nosZ W P =
          (nosZ W (P + m • P) - nosZ W P - nosZ W (m • P)) +
            (nosZ W (m • P) - (m : K) * nosZ W P) by
          rw [Nat.cast_add, Nat.cast_one]
          ring]
        exact v.map_add_lt hadderr herr
      have hnextle : v (nosZ W (P + m • P)) ≤ s := by
        rw [show nosZ W (P + m • P) =
          (nosZ W (P + m • P) - ((m + 1 : ℕ) : K) * nosZ W P) +
            ((m + 1 : ℕ) : K) * nosZ W P by ring]
        exact v.map_add_le htotal.le
          ((nos_valuation_mul_le A (natCast_mem A (m + 1)) _).trans hzP.le)
      rw [succ_nsmul, add_comm]
      exact ⟨haddnear, htotal, hnextle⟩

/-- A nonzero point near the origin has a parameter `z = -x/y` of positive valuation. -/
private lemma nos_zero_lt_valuation_nosZ {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) {P : WeierstrassCurve.Affine.Point W}
    (hP : nosNear W A P) (hP0 : P ≠ 0) : 0 < A.valuation (nosZ W P) := by
  cases P with
  | zero => exact (hP0 rfl).elim
  | some x y hp =>
      change x ∉ A at hP
      obtain ⟨hy, _, _⟩ := nos_local_coordinate_valuations W A ha₁ ha₂ ha₃ ha₄ ha₆ hP hp.1
      have hz0 : -x / y ≠ 0 :=
        div_ne_zero (neg_ne_zero.mpr fun hx ↦ hP (hx ▸ A.zero_mem)) hy
      exact (A.valuation.ne_zero_iff.mpr hz0).bot_lt

private lemma nos_no_torsion {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (A : ValuationSubring K)
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) (n : ℕ) (hn : A.valuation (n : K) = 1)
    {P : WeierstrassCurve.Affine.Point W} (hP : nosNear W A P)
    (htors : n • P = 0) : P = 0 := by
  by_contra hP0
  have hs0 := nos_zero_lt_valuation_nosZ W A ha₁ ha₂ ha₃ ha₄ ha₆ hP hP0
  obtain ⟨_, herr, _⟩ :=
    nos_nsmul_parameter W A ha₁ ha₂ ha₃ ha₄ ha₆ hP hs0 rfl n
  rw [htors] at herr
  change A.valuation (0 - (n : K) * nosZ W P) < _ at herr
  rw [zero_sub, Valuation.map_neg, Valuation.map_mul, hn, one_mul] at herr
  exact lt_irrefl _ herr

/-- **The points near the origin form a subgroup.** Let `W` be an elliptic curve over a field `K`
and `A` a valuation subring of `K` containing the coefficients of `W`. Then the origin together
with the affine points `(x, y)` with `x ∉ A`, the points that reduce to the origin, form a
subgroup of the group of points of `W`.

Source: J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
Proposition VII.2.2 (cited as stated); the proof by the local parameter `z = -x/y` at the origin
is written out in this file. -/
def nearOriginAddSubgroup {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K)
    [W.IsElliptic] (A : ValuationSubring K) (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) : AddSubgroup (WeierstrassCurve.Affine.Point W) where
  carrier := {P | match P with
    | .zero => True
    | .some x _ _ => x ∉ A}
  zero_mem' := trivial
  add_mem' {P Q} hP hQ := by
    by_cases hP0 : P = 0
    · subst hP0; rwa [zero_add]
    by_cases hQ0 : Q = 0
    · subst hQ0; rwa [add_zero]
    have hsP := nos_zero_lt_valuation_nosZ W A ha₁ ha₂ ha₃ ha₄ ha₆ hP hP0
    have hsQ := nos_zero_lt_valuation_nosZ W A ha₁ ha₂ ha₃ ha₄ ha₆ hQ hQ0
    rcases le_total (A.valuation (nosZ W Q)) (A.valuation (nosZ W P)) with h | h
    · exact (nos_add_parameter W A ha₁ ha₂ ha₃ ha₄ ha₆ hP hQ hsP rfl h).1
    · rw [add_comm]
      exact (nos_add_parameter W A ha₁ ha₂ ha₃ ha₄ ha₆ hQ hP hsQ rfl h).1
  neg_mem' {P} hP := by
    cases P with
    | zero => trivial
    | some x y hp => exact hP

/-- Membership in `MetaMathlibExt.nearOriginAddSubgroup`: an affine point `(x, y)` lies in it
exactly when `x ∉ A`. -/
theorem some_mem_nearOriginAddSubgroup {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (A : ValuationSubring K) (ha₁ : W.a₁ ∈ A)
    (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A) (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) {x y : K}
    (h : W.toAffine.Nonsingular x y) :
    WeierstrassCurve.Affine.Point.some x y h ∈ nearOriginAddSubgroup W A ha₁ ha₂ ha₃ ha₄ ha₆ ↔
      x ∉ A :=
  Iff.rfl

private lemma nos_integral_curve_map {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A)
    (ha₃ : W.a₃ ∈ A) (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) :
    (nosIntegralCurve W A ha₁ ha₂ ha₃ ha₄ ha₆).map A.subtype = W := by
  ext <;> rfl

private lemma nos_partial_unit {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A)
    (ha₃ : W.a₃ ∈ A) (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (hΔ : ∃ d : A, (d : K) = W.Δ ∧ IsUnit d) {x y : K}
    (hx : x ∈ A) (hy : y ∈ A) (h : WeierstrassCurve.Affine.Equation W x y) :
    A.valuation (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) = 1 ∨
      A.valuation (2 * y + W.a₁ * x + W.a₃) = 1 := by
  let WA := nosIntegralCurve W A ha₁ ha₂ ha₃ ha₄ ha₆
  let xA : A := ⟨x, hx⟩
  let yA : A := ⟨y, hy⟩
  let fX : A := WA.a₁ * yA - (3 * xA ^ 2 + 2 * WA.a₂ * xA + WA.a₄)
  let fY : A := 2 * yA + WA.a₁ * xA + WA.a₃
  have hmap : WA.map A.subtype = W :=
    nos_integral_curve_map W A ha₁ ha₂ ha₃ ha₄ ha₆
  have heqA : WeierstrassCurve.Affine.Equation WA xA yA := by
    rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
    apply Subtype.ext
    exact h
  have hΔcoe : ((WA.Δ : A) : K) = W.Δ := by
    calc
      ((WA.Δ : A) : K) = (WA.map A.subtype).Δ := (WA.map_Δ A.subtype).symm
      _ = W.Δ := congrArg WeierstrassCurve.Δ hmap
  obtain ⟨d, hd, hdunit⟩ := hΔ
  have hdWA : d = WA.Δ := Subtype.ext (hd.trans hΔcoe.symm)
  have hWAunit : IsUnit WA.Δ := by
    rw [← hdWA]
    exact hdunit
  let Wred := WA.map (IsLocalRing.residue A)
  have hredΔ : Wred.Δ ≠ 0 := by
    change (WA.map (IsLocalRing.residue A)).Δ ≠ 0
    rw [WA.map_Δ]
    exact (hWAunit.map (IsLocalRing.residue A)).ne_zero
  have heqred : WeierstrassCurve.Affine.Equation Wred
      (IsLocalRing.residue A xA) (IsLocalRing.residue A yA) :=
    heqA.map (IsLocalRing.residue A)
  have hns := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (W := Wred) hredΔ).mp heqred
  rcases ((WeierstrassCurve.Affine.nonsingular_iff' (W := Wred) _ _).mp hns).2 with hX | hY
  · left
    apply (A.valuation_eq_one_iff fX).mp ((IsLocalRing.residue_ne_zero_iff_isUnit fX).mp ?_)
    simpa only [fX, Wred, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₄, map_sub, map_add, map_mul, map_pow, map_ofNat] using hX
  · right
    apply (A.valuation_eq_one_iff fY).mp ((IsLocalRing.residue_ne_zero_iff_isUnit fY).mp ?_)
    simpa only [fY, Wred, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
      map_add, map_mul, map_ofNat] using hY

private lemma nos_secant_alternative {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x₁ y₁ x₂ y₂ : K} (h₁ : WeierstrassCurve.Affine.Equation W x₁ y₁)
    (h₂ : WeierstrassCurve.Affine.Equation W x₂ y₂) :
    (y₂ - y₁) * (-(y₂ + y₁ + W.a₁ * x₂ + W.a₃)) =
      (x₂ - x₁) * (W.a₁ * y₁ -
        (x₂ ^ 2 + x₂ * x₁ + x₁ ^ 2 + W.a₂ * (x₂ + x₁) + W.a₄)) := by
  rw [WeierstrassCurve.Affine.equation_iff (W := W) x₁ y₁] at h₁
  rw [WeierstrassCurve.Affine.equation_iff (W := W) x₂ y₂] at h₂
  linear_combination h₁ - h₂

private lemma nos_addX_nonintegral {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) {x₁ x₂ l : K}
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A)
    (hl : 1 < A.valuation l) : WeierstrassCurve.Affine.addX W x₁ x₂ l ∉ A := by
  let v := A.valuation
  have hle {a : K} (ha : a ∈ A) : v a ≤ v l :=
    ((A.valuation_le_one_iff a).mpr ha).trans hl.le
  have hll : v l < v (l ^ 2) := by
    rw [v.map_pow, pow_two]
    exact lt_mul_self hl
  have hrest : v (W.a₁ * l - W.a₂ - x₁ - x₂) ≤ v l :=
    v.map_sub_le (v.map_sub_le (v.map_sub_le (nos_valuation_mul_le A ha₁ l) (hle ha₂))
      (hle hx₁)) (hle hx₂)
  rw [← A.valuation_le_one_iff, not_le,
    show WeierstrassCurve.Affine.addX W x₁ x₂ l =
      l ^ 2 + (W.a₁ * l - W.a₂ - x₁ - x₂) by simp only [WeierstrassCurve.Affine.addX]; ring,
    Valuation.map_add_eq_of_lt_left _ (hrest.trans_lt hll)]
  exact hl.trans hll

private lemma nos_secant_slope {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (A : ValuationSubring K)
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (hΔ : ∃ d : A, (d : K) = W.Δ ∧ IsUnit d)
    {x₁ y₁ x₂ y₂ : K} (h₁ : WeierstrassCurve.Affine.Equation W x₁ y₁)
    (h₂ : WeierstrassCurve.Affine.Equation W x₂ y₂)
    (hx₁ : x₁ ∈ A) (hy₁ : y₁ ∈ A) (hx₂ : x₂ ∈ A)
    (hx : x₁ ≠ x₂) (hxc : A.valuation (x₂ - x₁) < 1)
    (hyc : A.valuation (y₂ - y₁) < 1) :
    1 < A.valuation
      (WeierstrassCurve.Affine.slope W x₁ x₂ y₁
        (WeierstrassCurve.Affine.negY W x₂ y₂)) := by
  let v := A.valuation
  let N := -(y₂ + y₁ + W.a₁ * x₂ + W.a₃)
  let M := W.a₁ * y₁ -
    (x₂ ^ 2 + x₂ * x₁ + x₁ ^ 2 + W.a₂ * (x₂ + x₁) + W.a₄)
  let fX := W.a₁ * y₁ - (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄)
  let fY := 2 * y₁ + W.a₁ * x₁ + W.a₃
  have hdx0 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.symm
  have hslope : WeierstrassCurve.Affine.slope W x₁ x₂ y₁
      (WeierstrassCurve.Affine.negY W x₂ y₂) = N / (x₂ - x₁) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    simp only [N, WeierstrassCurve.Affine.negY]
    field_simp [hdx0, sub_ne_zero.mpr hx]
    ring
  rcases nos_partial_unit W A ha₁ ha₂ ha₃ ha₄ ha₆ hΔ hx₁ hy₁ h₁ with hXu | hYu
  · have hfX : v fX = 1 := hXu
    have hfactor : x₂ + 2 * x₁ + W.a₂ ∈ A :=
      A.toSubring.add_mem
        (A.toSubring.add_mem hx₂ (A.toSubring.mul_mem (natCast_mem A 2) hx₁)) ha₂
    have hfactorv : v (x₂ + 2 * x₁ + W.a₂) ≤ 1 :=
      (A.valuation_le_one_iff _).mpr hfactor
    have hMerr : v (M - fX) < 1 := by
      rw [show M - fX = -(x₂ - x₁) * (x₂ + 2 * x₁ + W.a₂) by
        simp only [M, fX]
        ring,
        v.map_mul, v.map_neg]
      exact mul_lt_one_of_lt_of_le hxc hfactorv
    have hM : v M = 1 := by
      calc
        v M = v fX := v.map_eq_of_sub_lt (by rwa [hfX])
        _ = 1 := hfX
    have hM0 : M ≠ 0 := v.ne_zero_iff.mp (hM.trans_ne one_ne_zero)
    have halt := nos_secant_alternative W h₁ h₂
    change (y₂ - y₁) * N = (x₂ - x₁) * M at halt
    have hdy0 : y₂ - y₁ ≠ 0 := by
      intro hdy
      rw [hdy, zero_mul] at halt
      exact (mul_ne_zero hdx0 hM0) halt.symm
    have hratio : N / (x₂ - x₁) = M / (y₂ - y₁) := by
      apply (div_eq_div_iff hdx0 hdy0).mpr
      rw [mul_comm N, halt, mul_comm]
    rw [hslope, hratio, v.map_div, hM]
    exact (one_lt_div₀ (v.pos_iff.mpr hdy0)).mpr hyc
  · have hfY : v fY = 1 := hYu
    have ha₁dx : v (W.a₁ * (x₂ - x₁)) < 1 :=
      (nos_valuation_mul_le A ha₁ _).trans_lt hxc
    have hNerr : v (N - (-fY)) < 1 := by
      rw [show N - (-fY) = -(y₂ - y₁) - W.a₁ * (x₂ - x₁) by
        simp only [N, fY]
        ring]
      exact v.map_sub_lt ((v.map_neg _).trans_lt hyc) ha₁dx
    have hN : v N = 1 := by
      calc
        v N = v (-fY) := v.map_eq_of_sub_lt (by
          rw [v.map_neg, hfY]
          exact hNerr)
        _ = 1 := by rw [v.map_neg, hfY]
    rw [hslope, v.map_div, hN]
    exact (one_lt_div₀ (v.pos_iff.mpr hdx0)).mpr hxc

private lemma nos_tangent_slope {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (A : ValuationSubring K)
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (hΔ : ∃ d : A, (d : K) = W.Δ ∧ IsUnit d)
    {x y : K} (h : WeierstrassCurve.Affine.Equation W x y) (hx : x ∈ A) (hy : y ∈ A)
    (hyne : y ≠ WeierstrassCurve.Affine.negY W x y)
    (hyc : A.valuation (WeierstrassCurve.Affine.negY W x y - y) < 1) :
    1 < A.valuation (WeierstrassCurve.Affine.slope W x x y y) := by
  let v := A.valuation
  let fX := W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)
  let fY := 2 * y + W.a₁ * x + W.a₃
  have hdeneq : fY = y - WeierstrassCurve.Affine.negY W x y := by
    simp only [fY, WeierstrassCurve.Affine.negY]
    ring
  have hden : v fY < 1 := by
    rw [hdeneq, v.map_sub_swap]
    exact hyc
  have hden0 : fY ≠ 0 := by
    rw [hdeneq]
    exact sub_ne_zero.mpr hyne
  have hfX : v fX = 1 :=
    (nos_partial_unit W A ha₁ ha₂ ha₃ ha₄ ha₆ hΔ hx hy h).resolve_right hden.ne
  rw [WeierstrassCurve.Affine.slope_of_Y_ne_eq_evalEval rfl hyne,
    WeierstrassCurve.Affine.evalEval_polynomialX,
    WeierstrassCurve.Affine.evalEval_polynomialY]
  change 1 < v (-fX / fY)
  rw [v.map_div, v.map_neg, hfX]
  exact (one_lt_div₀ (v.pos_iff.mpr hden0)).mpr hden

private lemma nos_congruent_sub_near {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (A : ValuationSubring K)
    (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A)
    (hΔ : ∃ d : A, (d : K) = W.Δ ∧ IsUnit d)
    {x₁ y₁ x₂ y₂ : K} {hp₁ : WeierstrassCurve.Affine.Nonsingular W x₁ y₁}
    {hp₂ : WeierstrassCurve.Affine.Nonsingular W x₂ y₂}
    (hx₁ : x₁ ∈ A) (hy₁ : y₁ ∈ A) (hx₂ : x₂ ∈ A) (hy₂ : y₂ ∈ A)
    (hxc : A.valuation (x₂ - x₁) < 1) (hyc : A.valuation (y₂ - y₁) < 1) :
    nosNear W A
      (WeierstrassCurve.Affine.Point.some x₁ y₁ hp₁ -
        WeierstrassCurve.Affine.Point.some x₂ y₂ hp₂) := by
  by_cases hsame : x₁ = x₂ ∧ y₁ = y₂
  · obtain ⟨rfl, rfl⟩ := hsame
    simp only [sub_self]
    trivial
  by_cases hx : x₁ = x₂
  · subst x₂
    have hyne : y₁ ≠ y₂ := fun hy ↦ hsame ⟨rfl, hy⟩
    have hrel : y₁ = WeierstrassCurve.Affine.negY W x₁ y₂ := by
      by_contra hrel
      exact hyne (WeierstrassCurve.Affine.Y_eq_of_Y_ne hp₁.1 hp₂.1 rfl hrel)
    have hrel' : WeierstrassCurve.Affine.negY W x₁ y₁ = y₂ := by
      rw [hrel, WeierstrassCurve.Affine.negY_negY]
    have hyself : y₁ ≠ WeierstrassCurve.Affine.negY W x₁ y₁ := by
      rwa [hrel']
    have hneg : -WeierstrassCurve.Affine.Point.some x₁ y₂ hp₂ =
        WeierstrassCurve.Affine.Point.some x₁ y₁ hp₁ := by
      rw [WeierstrassCurve.Affine.Point.neg_some]
      simp only [WeierstrassCurve.Affine.Point.some.injEq, true_and]
      exact hrel.symm
    rw [sub_eq_add_neg, hneg,
      WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyself]
    change WeierstrassCurve.Affine.addX W x₁ x₁
      (WeierstrassCurve.Affine.slope W x₁ x₁ y₁ y₁) ∉ A
    apply nos_addX_nonintegral W A ha₁ ha₂ hx₁ hx₁
    exact nos_tangent_slope W A ha₁ ha₂ ha₃ ha₄ ha₆ hΔ hp₁.1 hx₁ hy₁ hyself (by rwa [hrel'])
  · rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.add_of_X_ne hx]
    change WeierstrassCurve.Affine.addX W x₁ x₂
      (WeierstrassCurve.Affine.slope W x₁ x₂ y₁
        (WeierstrassCurve.Affine.negY W x₂ y₂)) ∉ A
    apply nos_addX_nonintegral W A ha₁ ha₂ hx₁ hx₂
    exact nos_secant_slope W A ha₁ ha₂ ha₃ ha₄ ha₆ hΔ hp₁.1 hp₂.1
      hx₁ hy₁ hx₂ hx hxc hyc

private lemma nos_inertia_congruent {k K : Type*} [Field k] [Field K] [Algebra k K]
    (A : ValuationSubring K) {σ : A.decompositionSubgroup k}
    (hσ : σ ∈ A.inertiaSubgroup k) {a : K} (ha : a ∈ A) :
    (σ : K ≃ₐ[k] K) a ∈ A ∧ A.valuation ((σ : K ≃ₐ[k] K) a - a) < 1 := by
  let aA : A := ⟨a, ha⟩
  let bA : A := σ • aA
  have hb : (bA : K) = (σ : K ≃ₐ[k] K) a := rfl
  have htriv : ∀ z : IsLocalRing.ResidueField A, σ • z = z := by
    intro z
    change MulSemiringAction.toRingAut (A.decompositionSubgroup k)
      (IsLocalRing.ResidueField A) σ = 1 at hσ
    have hz := DFunLike.congr_fun hσ z
    change σ • z = (1 : RingAut (IsLocalRing.ResidueField A)) z at hz
    simpa only [RingAut.one_apply] using hz
  have hres : IsLocalRing.residue A bA = IsLocalRing.residue A aA := by
    rw [show bA = σ • aA from rfl, IsLocalRing.ResidueField.residue_smul, htriv]
  have hmax : bA - aA ∈ IsLocalRing.maximalIdeal A := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simp only [map_sub, hres, sub_self]
  constructor
  · rw [← hb]
    exact bA.2
  · rw [← hb]
    exact A.mem_nonunits_iff.mp (A.coe_mem_nonunits_iff.mpr hmax)

/-- **Néron–Ogg–Shafarevich criterion, easy direction.** Let $R$ be a discrete valuation ring
with fraction field $k$, and let $E$ be an elliptic curve over $k$ given by a Weierstrass
equation with good reduction at $R$. Let $n$ be a natural number whose image in the residue
field of $R$ is nonzero, let $k^{\mathrm{sep}}$ be a separable closure of $k$, and let
$\mathcal{O}$ be a valuation subring of $k^{\mathrm{sep}}$ whose intersection with $k$ is $R$.
Then every element $\sigma$ of the inertia subgroup of $\mathcal{O}$ in
$\mathrm{Gal}(k^{\mathrm{sep}}/k)$ fixes every point $P \in E(k^{\mathrm{sep}})$ with $nP = 0$.

Proves `Wanted` entry `good_reduction_torsion_unramified`.

Proof: We use Silverman's elementary valuation filtration at the origin in $(z, w)$ coordinates,
together with reduction to the nonsingular residue curve; see *The Arithmetic of Elliptic Curves*,
IV.1, VII.3, and VII.7.

Source: J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed.,
GTM 106, Springer, Theorem VII.7.1.
-/
theorem good_reduction_torsion_unramified (R : Type*)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (k : Type*) [Field k] [Algebra R k] [IsFractionRing R k]
    (E : WeierstrassCurve k) [E.IsElliptic] [E.HasGoodReduction R]
    (n : ℕ) [NeZero (n : IsLocalRing.ResidueField R)]
    (ksep : Type*) [Field ksep] [Algebra k ksep]
    [IsSepClosure k ksep] [DecidableEq ksep]
    (𝒪 : ValuationSubring ksep)
    (h𝒪 : (𝒪.comap (algebraMap k ksep)).toSubring = (algebraMap R k).range) :
    ∀ σ ∈ 𝒪.inertiaSubgroup k, ∀ P : (E⁄ksep).Point, (n : ℤ) • P = 0 →
      WeierstrassCurve.Affine.Point.map (σ : ksep ≃ₐ[k] ksep).toAlgHom P = P := by
  intro σ hσ P htors
  let W : WeierstrassCurve ksep := E⁄ksep
  let _ : W.IsElliptic :=
    ⟨by
      simpa only [W, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_Δ] using E.isUnit_Δ.map (algebraMap k ksep)⟩
  have hcoeff : W.a₁ ∈ 𝒪 ∧ W.a₂ ∈ 𝒪 ∧ W.a₃ ∈ 𝒪 ∧ W.a₄ ∈ 𝒪 ∧
      W.a₆ ∈ 𝒪 ∧ W.Δ ∈ 𝒪 := by
    simpa only [W, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, WeierstrassCurve.map_Δ] using
      nos_coefficients_mem E 𝒪 h𝒪
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆, _⟩ := hcoeff
  have hΔ : ∃ d : 𝒪, (d : ksep) = W.Δ ∧ IsUnit d := by
    simpa only [W, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_Δ] using nos_discriminant_unit E 𝒪 h𝒪
  have hn := nos_nat_unit n 𝒪 h𝒪
  have hnP : n • P = 0 := by
    simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using htors
  cases P with
  | zero => rfl
  | some x y hp =>
      by_cases hx : x ∈ 𝒪
      · have hy := nos_y_mem_of_x_mem W 𝒪 ha₁ ha₂ ha₃ ha₄ ha₆ hx hp.1
        obtain ⟨hσx, hxc'⟩ := nos_inertia_congruent 𝒪 hσ hx
        obtain ⟨hσy, hyc'⟩ := nos_inertia_congruent 𝒪 hσ hy
        let f := (σ : ksep ≃ₐ[k] ksep).toAlgHom
        let Q := WeierstrassCurve.Affine.Point.map f
          (WeierstrassCurve.Affine.Point.some x y hp)
        have hxc : 𝒪.valuation (x - f x) < 1 :=
          (𝒪.valuation.map_sub_swap x (f x)).trans_lt hxc'
        have hyc : 𝒪.valuation (y - f y) < 1 :=
          (𝒪.valuation.map_sub_swap y (f y)).trans_lt hyc'
        have hnear : nosNear W 𝒪
            (Q - WeierstrassCurve.Affine.Point.some x y hp) := by
          change nosNear W 𝒪
            (WeierstrassCurve.Affine.Point.map f
              (WeierstrassCurve.Affine.Point.some x y hp) -
              WeierstrassCurve.Affine.Point.some x y hp)
          rw [WeierstrassCurve.Affine.Point.map_some]
          exact nos_congruent_sub_near W 𝒪 ha₁ ha₂ ha₃ ha₄ ha₆ hΔ
            hσx hσy hx hy hxc hyc
        have hnQ : n • Q = 0 := by
          change n • WeierstrassCurve.Affine.Point.map f
            (WeierstrassCurve.Affine.Point.some x y hp) = 0
          rw [← map_nsmul, hnP, map_zero]
        have hnD : n • (Q - WeierstrassCurve.Affine.Point.some x y hp) = 0 := by
          rw [nsmul_sub, hnQ, hnP, sub_self]
        have hD := nos_no_torsion W 𝒪 ha₁ ha₂ ha₃ ha₄ ha₆ n hn hnear hnD
        exact sub_eq_zero.mp hD
      · have hnear : nosNear W 𝒪 (WeierstrassCurve.Affine.Point.some x y hp) := hx
        have hP := nos_no_torsion W 𝒪 ha₁ ha₂ ha₃ ha₄ ha₆ n hn hnear hnP
        rw [hP, WeierstrassCurve.Affine.Point.map_zero]

/-- **Torsion points whose order is a unit of a valuation subring are integral.** Let $K$ be a
field with decidable equality, $A$ a valuation subring of $K$, and $W$ an elliptic curve over $K$
(`[W.IsElliptic]`) whose coefficients $a_1, a_2, a_3, a_4, a_6$ lie in $A$. Let $n$ be a natural
number that is a unit of $A$ (`(n : K) ∉ A.nonunits`). If an affine point $(x, y)$ of $W$
satisfies $n \cdot (x, y) = 0$, then $x \in A$.

This exposes the integrality step of `good_reduction_torsion_unramified` in this file. -/
theorem x_mem_valuationSubring_of_nsmul_eq_zero {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (A : ValuationSubring K) (ha₁ : W.a₁ ∈ A)
    (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A) (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) {n : ℕ}
    (hn : (n : K) ∉ A.nonunits) {x y : K} (h : WeierstrassCurve.Affine.Nonsingular W x y)
    (htors : n • WeierstrassCurve.Affine.Point.some x y h = 0) : x ∈ A := by
  by_contra hx
  rw [ValuationSubring.mem_nonunits_iff, not_lt] at hn
  have hv := le_antisymm ((A.valuation_le_one_iff _).mpr (natCast_mem A n)) hn
  have hP := nos_no_torsion W A ha₁ ha₂ ha₃ ha₄ ha₆ n hv (P := .some x y h) hx htors
  cases hP

/-- **On a Weierstrass curve with coefficients in a valuation subring, an integral `x` has an
integral `y`.** Let $K$ be a field, $A$ a valuation subring of $K$, and $W$ a Weierstrass curve
over $K$ whose coefficients $a_1, a_2, a_3, a_4, a_6$ lie in $A$. If $(x, y)$ satisfies the
Weierstrass equation of $W$ and $x \in A$, then $y \in A$: it is a root of a monic quadratic
over $A$, and $A$ is integrally closed. -/
theorem y_mem_valuationSubring_of_x_mem {K : Type*} [Field K] (W : WeierstrassCurve K)
    (A : ValuationSubring K) (ha₁ : W.a₁ ∈ A) (ha₂ : W.a₂ ∈ A) (ha₃ : W.a₃ ∈ A)
    (ha₄ : W.a₄ ∈ A) (ha₆ : W.a₆ ∈ A) {x y : K} (hxy : WeierstrassCurve.Affine.Equation W x y)
    (hx : x ∈ A) : y ∈ A :=
  nos_y_mem_of_x_mem W A ha₁ ha₂ ha₃ ha₄ ha₆ hx hxy

end

end MetaMathlibExt
