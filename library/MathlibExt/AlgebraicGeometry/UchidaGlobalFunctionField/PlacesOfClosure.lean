/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.DivisorPushPull
public import MathlibExt.RingTheory.Valuation.FunctionFieldPID
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Places of a global function field from valuation subrings

A proper valuation subring of a global function field `L` over a finite field `F` is a place of `L`
over `F`. The restriction of a proper valuation subring along an algebraic extension of fields is
proper. For two distinct places of a field and a positive integer `p`, some nonzero element has a
negative order congruent to `-1` modulo `p` at the first place and a positive order at the second.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open AlgebraicCurve IntermediateField

-- A root of unity lies in every valuation subring.
theorem mem_valuationSubring_of_pow_eq_one {E : Type*} [Field E] (V : ValuationSubring E) {x : E}
    {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) : x ∈ V := by
  have h : V.valuation x ^ n = 1 := by rw [← map_pow, hx, map_one]
  rw [← ValuationSubring.valuation_le_one_iff, (pow_eq_one_iff_of_nonneg zero_le hn).mp h]

-- The restriction of a proper valuation subring along an integral field extension is proper.
theorem comap_ne_top_of_ne_top {L K' : Type*} [Field L] [Field K'] [Algebra L K']
    [Algebra.IsIntegral L K'] (A : ValuationSubring K') (hA : A ≠ ⊤) :
    A.comap (algebraMap L K') ≠ ⊤ := by
  intro htop
  apply hA
  have hL : ∀ c : L, algebraMap L K' c ∈ A := fun c =>
    ValuationSubring.mem_comap.mp (htop ▸ ValuationSubring.mem_top c)
  refine SetLike.ext fun x => ⟨fun _ => ValuationSubring.mem_top x, fun _ => ?_⟩
  let : Algebra L A := ((algebraMap L K').codRestrict A.toSubring hL).toAlgebra
  let : IsScalarTower L A K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : IsIntegral A x := (Algebra.IsIntegral.isIntegral (R := L) x).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  exact hy ▸ y.2

section GlobalFunctionField

variable {F L : Type*} [Field F] [Finite F] [Field L] [Algebra F L] [Algebra (RatFunc F) L]
  [IsScalarTower F (RatFunc F) L] [FunctionField F L]

/-- A proper valuation subring of a global function field `L` over a finite field `F`, as a place of
`L` over `F`. -/
noncomputable def placeOfValuationSubring (V : ValuationSubring L) (hV : V ≠ ⊤) : Place F L :=
  have : FiniteDimensional F⟮algebraMap (RatFunc F) L RatFunc.X⟯ L :=
    FunctionField.FiniteDimensional.adjoin_algebraMap_X
  have hF : ∀ a : F, algebraMap F L a ∈ V := fun a => by
    classical
    let := Fintype.ofFinite F
    rcases eq_or_ne a 0 with rfl | ha
    · rw [map_zero]; exact zero_mem V
    · refine mem_valuationSubring_of_pow_eq_one V (n := Fintype.card F - 1)
        (Nat.sub_pos_of_lt Fintype.one_lt_card).ne' ?_
      rw [← map_pow, FiniteField.pow_card_sub_one_eq_one a ha, map_one]
  { toValuationSubring := V
    algebraMap_mem' := hF
    ne_top' := hV
    isPrincipalIdealRing' := ValuationSubring.isPrincipalIdealRing_of_finiteDimensional_adjoin
      (algebraMap (RatFunc F) L RatFunc.X) V hF hV }

end GlobalFunctionField

section TwoPlaces

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

-- For nonzero `f`, `g` and `f + g`, the order at a place satisfies the ultrametric inequality.
theorem min_ord_le_ord_add (v : Place K L) {f g : L} (hf : f ≠ 0) (hg : g ≠ 0)
    (hfg : f + g ≠ 0) : min (v.ord f) (v.ord g) ≤ v.ord (f + g) := by
  have h := v.adicValuation.map_add f g
  rw [v.adicValuation_eq_exp_neg_ord hfg, v.adicValuation_eq_exp_neg_ord hf,
    v.adicValuation_eq_exp_neg_ord hg] at h
  rcases le_total (v.ord f) (v.ord g) with hle | hle
  · rw [max_eq_left (WithZero.exp_le_exp.mpr (neg_le_neg hle))] at h
    have := WithZero.exp_le_exp.mp h
    rw [min_eq_left hle]
    omega
  · rw [max_eq_right (WithZero.exp_le_exp.mpr (neg_le_neg hle))] at h
    have := WithZero.exp_le_exp.mp h
    rw [min_eq_right hle]
    omega

private theorem eq_of_toValuationSubring_le {v w : Place K L}
    (h : v.toValuationSubring ≤ w.toValuationSubring) : v = w := by
  obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  set π : L := (π₀ : L) with hπdef
  have hπ0 : π ≠ 0 := by simpa [hπdef, ne_eq, ZeroMemClass.coe_eq_zero] using hπ₀.ne_zero
  have hvπ : v.ord π = 1 := v.ord_coe_irreducible hπ₀
  have hwπ : 0 < w.ord π := by
    have h0 : 0 ≤ w.ord π := w.ord_nonneg_of_mem (h π₀.2)
    rcases h0.lt_or_eq with h1 | h1
    · exact h1
    exfalso
    -- `π` is a `w`-unit, so `w` contains `π⁻¹`, hence every element of `L`
    apply w.ne_top'
    rw [eq_top_iff]
    intro x _
    rcases eq_or_ne x 0 with rfl | hx
    · exact zero_mem _
    obtain ⟨u, hu⟩ := v.exists_unit_mul_zpow hx hπ₀
    rw [hu]
    refine mul_mem (h (u : v.toValuationSubring).2) ?_
    apply w.mem_of_ord_nonneg (zpow_ne_zero _ hπ0)
    rw [w.ord_zpow, ← h1, mul_zero]
  ext x
  constructor
  · exact fun hx => h hx
  · intro hx
    by_contra hxv
    have hx0 : x ≠ 0 := by rintro rfl; exact hxv (zero_mem _)
    obtain ⟨u, hu⟩ := v.exists_unit_mul_zpow hx0 hπ₀
    have hvx : v.ord x < 0 := by
      have := (v.mem_iff_ord_nonneg hx0).not.mp hxv
      omega
    have hu0 : ((u : v.toValuationSubring) : L) ≠ 0 := by simp
    have hwu : w.ord ((u : v.toValuationSubring) : L) = 0 := by
      have h1 : 0 ≤ w.ord ((u : v.toValuationSubring) : L) :=
        w.ord_nonneg_of_mem (h (u : v.toValuationSubring).2)
      have h2 : 0 ≤ w.ord (((u⁻¹ : v.toValuationSubringˣ) : v.toValuationSubring) : L) :=
        w.ord_nonneg_of_mem (h (u⁻¹ : v.toValuationSubringˣ).1.2)
      have hprod : ((u : v.toValuationSubring) : L) *
          (((u⁻¹ : v.toValuationSubringˣ) : v.toValuationSubring) : L) = 1 := by
        exact congrArg Subtype.val (Units.mul_inv u)
      have hu' : (((u⁻¹ : v.toValuationSubringˣ) : v.toValuationSubring) : L) ≠ 0 := by simp
      have h3 := w.ord_mul hu0 hu'
      rw [hprod, w.ord_one] at h3
      omega
    have hwx := w.ord_nonneg_of_mem hx
    rw [hu, w.ord_mul hu0 (zpow_ne_zero _ hπ0), hwu, zero_add, w.ord_zpow] at hwx
    have : v.ord x * w.ord π < 0 := mul_neg_of_neg_of_pos hvx hwπ
    omega

-- For places `v ≠ w` and `p > 0`, some `a ≠ 0` has `v.ord a < 0`, `v.ord a ≡ -1 [ZMOD p]` and
-- `0 < w.ord a`.
theorem exists_ord_neg_ord_pos {v w : Place K L} (hvw : v ≠ w) {p : ℕ} (hp : 0 < p) :
    ∃ a : L, a ≠ 0 ∧ v.ord a < 0 ∧ (p : ℤ) ∣ v.ord a + 1 ∧ 0 < w.ord a := by
  have hvw' : ¬ v.toValuationSubring ≤ w.toValuationSubring := fun h =>
    hvw (eq_of_toValuationSubring_le h)
  have hwv' : ¬ w.toValuationSubring ≤ v.toValuationSubring := fun h =>
    hvw (eq_of_toValuationSubring_le h).symm
  obtain ⟨y, hyv, hyw⟩ := Set.not_subset.mp hvw'
  obtain ⟨x, hxw, hxv⟩ := Set.not_subset.mp hwv'
  have hx0 : x ≠ 0 := by rintro rfl; exact hxv (zero_mem _)
  have hy0 : y ≠ 0 := by rintro rfl; exact hyw (zero_mem _)
  have hvx : v.ord x < 0 := by have := (v.mem_iff_ord_nonneg hx0).not.mp hxv; omega
  have hwy : w.ord y < 0 := by have := (w.mem_iff_ord_nonneg hy0).not.mp hyw; omega
  have hwx : 0 ≤ w.ord x := w.ord_nonneg_of_mem hxw
  have hvy : 0 ≤ v.ord y := v.ord_nonneg_of_mem hyv
  set u := x / y with hudef
  have hu0 : u ≠ 0 := div_ne_zero hx0 hy0
  have hvu : v.ord u < 0 := by
    rw [hudef, div_eq_mul_inv, v.ord_mul hx0 (inv_ne_zero hy0), v.ord_inv]; omega
  have hwu : 0 < w.ord u := by
    rw [hudef, div_eq_mul_inv, w.ord_mul hx0 (inv_ne_zero hy0), w.ord_inv]; omega
  obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  set π : L := (π₀ : L) with hπdef
  have hπ0 : π ≠ 0 := by simpa [hπdef, ne_eq, ZeroMemClass.coe_eq_zero] using hπ₀.ne_zero
  have hvπ : v.ord π = 1 := v.ord_coe_irreducible hπ₀
  set k : ℕ := p * ((w.ord π).natAbs + 1) with hk
  have hpow : ∀ (z : Place K L) (f : L) (n : ℕ), z.ord (f ^ n) = n * z.ord f := fun z f n => by
    rw [← zpow_natCast, z.ord_zpow]
  refine ⟨π⁻¹ * u ^ k, mul_ne_zero (inv_ne_zero hπ0) (pow_ne_zero _ hu0), ?_, ?_, ?_⟩
  · rw [v.ord_mul (inv_ne_zero hπ0) (pow_ne_zero _ hu0), v.ord_inv, hvπ, hpow]
    have : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    nlinarith
  · rw [v.ord_mul (inv_ne_zero hπ0) (pow_ne_zero _ hu0), v.ord_inv, hvπ, hpow, hk]
    exact ⟨((w.ord π).natAbs + 1 : ℤ) * v.ord u, by push_cast; ring⟩
  · rw [w.ord_mul (inv_ne_zero hπ0) (pow_ne_zero _ hu0), w.ord_inv, hpow, hk]
    have h1 : (1 : ℤ) ≤ p := by exact_mod_cast hp
    have h2 : -(w.ord π) ≥ -((w.ord π).natAbs : ℤ) := by
      have := Int.le_natAbs (a := w.ord π); omega
    have hN : (1 : ℤ) ≤ ((w.ord π).natAbs : ℤ) + 1 := by omega
    have hwu1 : (1 : ℤ) ≤ w.ord u := hwu
    have h4 : (1 : ℤ) ≤ (p : ℤ) * w.ord u := by nlinarith
    have h3 : ((w.ord π).natAbs + 1 : ℤ) ≤ (p : ℤ) * ((w.ord π).natAbs + 1) * w.ord u := by
      nlinarith
    push_cast at h2 h3 ⊢
    linarith

end TwoPlaces

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
