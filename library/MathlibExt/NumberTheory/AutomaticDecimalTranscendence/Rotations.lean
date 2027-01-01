/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import MathlibExt.RingTheory.HahnSeries.LaurentExpandDecimate
public import Mathlib.RingTheory.PowerSeries.Expand
import MathlibExt.NumberTheory.NishiokaMahlerRationality
import Mathlib.RingTheory.Localization.Module

/-!
# Rigidity under expansion

A finite subextension of the Laurent series stable under expansion gives a polynomial relation
on the iterates of each power series it contains. Removing zero end terms gives the precise
hypotheses of `MetaMathlibExt.nishioka_algebraic_kMahler_is_rational`, which supplies the
finite-dimensional bound on rotations by trace coordinates and the resulting rationality.
-/

open scoped LaurentSeries PowerSeries Polynomial RatFunc
open Polynomial MetaMathlibExt

namespace AutomaticDecimalTranscendence

variable {K : Type} [Field K]

/-- The `K[X]`-algebra structure on `K((X))` over a field `K` agrees with the composite
through `K[[X]]`, by `RatFunc.coe_coe` and `IsScalarTower.algebraMap_apply`. -/
public theorem polynomialTower (K : Type) [Field K] : IsScalarTower K[X] K⟦X⟧ K⸨X⸩ := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  rw [IsScalarTower.algebraMap_apply K[X] K⟮X⟯ K⸨X⸩, PowerSeries.algebraMap_apply']
  change algebraMap K⟮X⟯ K⸨X⸩ (a : K⟮X⟯) =
    HahnSeries.ofPowerSeries ℤ K (PowerSeries.map (RingHom.id K) (a : K⟦X⟧))
  rw [PowerSeries.map_id, id_eq, RatFunc.coe_coe]

/-- Expansion by a nonzero natural number commutes with embedding power series over a field
in Laurent series. -/
public theorem expand_coe (p : ℕ) [NeZero p] (F : K⟦X⟧) :
    LaurentSeries.expand K p F = (PowerSeries.expand p (NeZero.ne p) F : K⸨X⸩) := by
  ext i
  have hp : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  by_cases hi : i < 0
  · rw [PowerSeries.coeff_coe, ite_eq_left hi]
    by_cases hd : (p : ℤ) ∣ i
    · obtain ⟨j, rfl⟩ := hd
      rw [LaurentSeries.coeff_expand_mul, PowerSeries.coeff_coe,
        ite_eq_left (show j < 0 from lt_of_not_ge fun h => hi.not_ge (mul_nonneg hp.le h))]
    · exact LaurentSeries.coeff_expand_of_not_dvd p _ hd
  lift i to ℕ using le_of_not_gt hi
  rw [LaurentSeries.coeff_coe_powerSeries]
  by_cases hd : p ∣ i
  · obtain ⟨j, rfl⟩ := hd
    rw [Nat.cast_mul, LaurentSeries.coeff_expand_mul, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_expand_mul]
  · rw [LaurentSeries.coeff_expand_of_not_dvd p _ (mt Int.natCast_dvd_natCast.mp hd),
      PowerSeries.coeff_expand_of_not_dvd p _ _ hd]

private theorem decimate_product (p : ℕ) (hp : p ≠ 0) (a : K[X]) :
    ∃ b : K[X], ∀ (F : K⟦X⟧) (n : ℕ),
      PowerSeries.coeff (p * n) ((a : K⟦X⟧) * PowerSeries.expand p hp F) =
        PowerSeries.coeff n ((b : K⟦X⟧) * F) := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    refine ⟨u + v, fun F n => ?_⟩
    simp only [coe_add, add_mul, map_add, hu, hv]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial]
    by_cases hd : p ∣ m
    · obtain ⟨r, rfl⟩ := hd
      refine ⟨C a * X ^ r, fun F n => ?_⟩
      simp only [coe_mul, coe_C, coe_pow, coe_X, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow_mul', Nat.mul_le_mul_left_iff (Nat.pos_of_ne_zero hp),
        ← Nat.mul_sub_left_distrib, PowerSeries.coeff_expand_mul]
    · refine ⟨0, fun F n => ?_⟩
      rw [coe_mul, coe_C, coe_pow, coe_X, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow_mul', coe_zero, zero_mul, map_zero]
      split_ifs with h
      · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _
          (mt (Nat.dvd_sub_iff_right h (dvd_mul_right p n)).mp hd), mul_zero]
      · exact mul_zero _

private theorem contract_relation {ι : Type} [Fintype ι] (p : ℕ) (hp : p ≠ 0)
    (F : ι → K⟦X⟧) (a : ι → K[X]) (ha : ∃ i, a i ≠ 0)
    (h : ∑ i, (a i : K⟦X⟧) * PowerSeries.expand p hp (F i) = 0) :
    ∃ b : ι → K[X], (∃ i, b i ≠ 0) ∧ ∑ i, (b i : K⟦X⟧) * F i = 0 := by
  obtain ⟨j, hj⟩ := ha
  let d := (a j).natDegree
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hp))
  choose b hb using fun i => decimate_product p hp (X ^ m * a i)
  refine ⟨b, ⟨j, ?_⟩, ?_⟩
  · intro hz
    have he := hb j 1 d
    rw [hz, map_one, mul_one, coe_zero, zero_mul, map_zero, Polynomial.coeff_coe, hm,
      Polynomial.coeff_X_pow_mul] at he
    exact leadingCoeff_ne_zero.mpr hj he
  · ext n
    rw [map_sum]
    simp_rw [← hb, coe_mul, mul_assoc, ← map_sum, ← Finset.mul_sum, h, mul_zero, map_zero]

private theorem subst_eq_expand (p : ℕ) (hp : p ≠ 0) (F : ℂ⟦X⟧) (i : ℕ) :
    mahlerSubst F p i = PowerSeries.expand (p ^ i) (pow_ne_zero i hp) F := by
  ext n
  rw [mahlerSubst, PowerSeries.coeff_mk, PowerSeries.coeff_expand]

private theorem mahler_of_relation (p : ℕ) (hp : 1 < p) (F : ℂ⟦X⟧) (d : ℕ)
    (a : Fin (d + 1) → ℂ[X]) (ha : ∃ i, a i ≠ 0)
    (h : ∑ i, (a i : ℂ⟦X⟧) * mahlerSubst F p i.val = 0) : IsKMahlerFunction p F := by
  induction d with
  | zero =>
    have h0 : a 0 ≠ 0 := by
      obtain ⟨i, hi⟩ := ha
      rwa [show i = 0 by omega] at hi
    exact ⟨hp, 0, a, h0, h0, h⟩
  | succ d ih =>
    by_cases h0 : a 0 = 0
    · have hn : ∃ i : Fin (d + 1), a i.succ ≠ 0 := by
        obtain ⟨i, hi⟩ := ha
        cases i using Fin.cases with
        | zero => contradiction
        | succ i => exact ⟨i, hi⟩
      have hp' := (zero_lt_one.trans hp).ne'
      have hs (i : Fin (d + 1)) : mahlerSubst F p i.succ.val =
          PowerSeries.expand p hp' (mahlerSubst F p i.val) := by
        simp only [subst_eq_expand p hp', Fin.val_succ, pow_succ']
        exact PowerSeries.expand_mul p hp' _ (pow_ne_zero i.val hp') F
      rw [Fin.sum_univ_succ, h0, coe_zero, zero_mul, zero_add] at h
      simp_rw [hs] at h
      obtain ⟨b, hb, he⟩ := contract_relation p hp'
        (fun i : Fin (d + 1) => mahlerSubst F p i.val) (fun i => a i.succ) hn h
      exact ih b hb he
    by_cases hl : a (Fin.last (d + 1)) = 0
    · rw [Fin.sum_univ_castSucc, hl, coe_zero, zero_mul, add_zero] at h
      exact ih (fun i => a i.castSucc) ⟨0, h0⟩ h
    exact ⟨hp, d + 1, a, h0, hl, h⟩

private theorem mahler_of_stable (p : ℕ) [NeZero p] (hp : 1 < p)
    (E : IntermediateField ℂ⟮X⟯ ℂ⸨X⸩) [FiniteDimensional ℂ⟮X⟯ E]
    (he : ∀ x ∈ E, LaurentSeries.expand ℂ p x ∈ E)
    (F : ℂ⟦X⟧) (hF : (F : ℂ⸨X⸩) ∈ E) : IsKMahlerFunction p F := by
  have hm (i : ℕ) : (mahlerSubst F p i : ℂ⸨X⸩) ∈ E := by
    rw [subst_eq_expand p (NeZero.ne p)]
    induction i with
    | zero => simpa using hF
    | succ i ih =>
      have ht := he _ ih
      rw [expand_coe, ← PowerSeries.expand_mul] at ht
      simpa only [pow_succ'] using ht
  let d := Module.finrank ℂ⟮X⟯ E
  let f (i : Fin (d + 1)) : E := ⟨_, hm i.val⟩
  have hd : ¬LinearIndependent ℂ[X] (fun i => (f i : ℂ⸨X⸩)) := by
    intro h
    have h' : LinearIndependent ℂ⟮X⟯ f := LinearIndependent.of_comp E.val.toLinearMap
      ((LinearIndependent.iff_fractionRing ℂ[X] ℂ⟮X⟯).mp h)
    have hh := h'.fintype_card_le_finrank
    rw [Fintype.card_fin] at hh
    exact Nat.not_succ_le_self d hh
  obtain ⟨a, h, ha⟩ := Fintype.not_linearIndependent_iff.mp hd
  refine mahler_of_relation p hp F d a ha ?_
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [map_sum, map_zero]
  simp_rw [map_mul, RatFunc.coe_coe]
  simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ[X] ℂ⟮X⟯ ℂ⸨X⸩] at h
  exact h

/-- A finite extension of `ℂ(X)` inside `ℂ((X))` stable under substitution `X ↦ X^p`
with `p > 1` consists of rational functions. This applies
`MetaMathlibExt.nishioka_algebraic_kMahler_is_rational` to the power series parts. -/
public theorem stable_eq_bot (p : ℕ) [NeZero p] (hp : 1 < p)
    (E : IntermediateField ℂ⟮X⟯ ℂ⸨X⸩) [FiniteDimensional ℂ⟮X⟯ E]
    (he : ∀ x ∈ E, LaurentSeries.expand ℂ p x ∈ E) : E = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  let F := x.powerSeriesPart
  have hF : (F : ℂ⸨X⸩) ∈ E := by
    rw [show (F : ℂ⸨X⸩) = _ from x.ofPowerSeries_powerSeriesPart, RatFunc.single_zpow,
      ← RatFunc.coe_X, ← map_zpow₀]
    exact E.mul_mem (E.algebraMap_mem _) hx
  have ht := polynomialTower ℂ
  have hA : IsAlgebraic ℂ[X] F := by
    rw [← isAlgebraic_algebraMap_iff (A := ℂ⸨X⸩) HahnSeries.ofPowerSeries_injective,
      IsFractionRing.isAlgebraic_iff ℂ[X] ℂ⟮X⟯ ℂ⸨X⸩]
    exact IntermediateField.isAlgebraic_iff.mp (IsAlgebraic.of_finite ℂ⟮X⟯ (⟨_, hF⟩ : E))
  obtain ⟨a, b, hb, hab⟩ := nishioka_algebraic_kMahler_is_rational p F
    (mahler_of_stable p hp E he F hF) (by simpa only [IsAlgebraic, aeval_def] using hA)
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℂ) hab
  rw [map_mul, RatFunc.coe_coe, RatFunc.coe_coe] at h
  have hne : algebraMap ℂ⟮X⟯ ℂ⸨X⸩ (b : ℂ⟮X⟯) ≠ 0 := by
    exact (_root_.map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero hb)
  rw [IntermediateField.mem_bot]
  refine ⟨RatFunc.X ^ x.order * (a / b : ℂ⟮X⟯), ?_⟩
  rw [map_mul, map_zpow₀, RatFunc.coe_X, ← RatFunc.single_zpow, map_div₀,
    ← h, mul_div_cancel_left₀ _ hne]
  exact x.single_order_mul_powerSeriesPart

end AutomaticDecimalTranscendence
