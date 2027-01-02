/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.HeckeLowering
public import MathlibExt.NumberTheory.ModularForms.EisensteinTwoGamma0
import MathlibExt.NumberTheory.ModularForms.EisensteinWeightTwoCharacters
import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.JExpansion
import Mathlib.NumberTheory.ModularForms.NormTrace
import MathlibExt.NumberTheory.ModularForms.StrictPeriodsGamma0

/-!
# Triangular families at level three

The divisor sums away from three give a binary series fixed by even extraction and
annihilated by the binary Hecke operators at primes away from six. The three weight-six
series used below reduce to one, this divisor series, and its square.
-/

namespace MetaMathlibExt.RegularOverpartitionDyadicDensity

open UpperHalfPlane ModularForm CongruenceSubgroup PowerSeries
open scoped MatrixGroups

local notation "Z" => PowerSeries ℤ
local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 2))
local notation "liftQ" => PowerSeries.map (Int.castRingHom ℂ)
local notation "V₂" => PowerSeries.expand 2 (by decide : (2 : ℕ) ≠ 0)
local notation "V₃" => PowerSeries.expand 3 (by decide : (3 : ℕ) ≠ 0)

/-- The binary power series with coefficient at `n` the parity of the sum of the
divisors of `n` not divisible by three, with empty sum at zero. -/
@[expose] public noncomputable def levelThreeSeries : PowerSeries (ZMod 2) :=
  mk fun n => (sigmaPrimeTo 3 n : ZMod 2)

private theorem sigmaPrimeTo_rec {p : ℕ} (hp : p.Prime) (h3 : ¬3 ∣ p) (n : ℕ) :
    sigmaPrimeTo 3 (p * n) + p * (if p ∣ n then sigmaPrimeTo 3 (n / p) else 0) =
      (1 + p) * sigmaPrimeTo 3 n := by
  let ψ : DirichletCharacter ℂ 1 := 1
  let φ : DirichletCharacter ℂ 3 := 1
  have hψ (x : ℕ) : ψ x = 1 := by rw [Subsingleton.elim (x : ZMod 1) 1, map_one]
  have hφ (x : ℕ) : φ x = if 3 ∣ x then 0 else 1 := by
    have h : IsUnit (x : ZMod 3) ↔ ¬3 ∣ x := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
    split
    · exact φ.map_nonunit (by tauto)
    · exact MulChar.one_apply (h.mpr (by assumption))
  have eq (m : ℕ) : EisensteinSeries.sigmaChar 1 ψ φ m = (sigmaPrimeTo 3 m : ℂ) := by
    simp only [EisensteinSeries.sigmaChar, sigmaPrimeTo, Nat.cast_sum, Finset.sum_filter,
      hψ, hφ, pow_one, one_mul, ite_not]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp
  have h := (EisensteinSeries.isEigensystem_sigmaChar 1 ψ φ).2 p hp n
  rw [EisensteinSeries.sigmaChar_prime _ _ _ hp, hψ, hφ, ite_eq_right h3] at h
  simp only [hψ, hφ, ite_eq_right h3, one_mul, pow_one, eq] at h
  split at h <;> rename_i hpn <;> simp only [hpn, ite_true, ite_false] <;> exact_mod_cast h

/-- Even extraction fixes the binary divisor series at level three, by the recurrence
`EisensteinSeries.isEigensystem_sigmaChar` at two. -/
public theorem levelThreeSeries_even (n : ℕ) :
    coeff (2 * n) levelThreeSeries = coeff n levelThreeSeries := by
  have h := congrArg (Nat.cast : ℕ → ZMod 2) (sigmaPrimeTo_rec Nat.prime_two (by decide) n)
  simpa [levelThreeSeries, show (2 : ZMod 2) = 0 by decide, show (3 : ZMod 2) = 1 by decide] using h

/-- For any prime `p` coprime to six the binary Hecke operator kills the divisor series
at level three, by `EisensteinSeries.isEigensystem_sigmaChar`. -/
public theorem heckeModTwo_levelThreeSeries {p : ℕ} (hp : p.Prime) (h6 : p.Coprime 6) :
    heckeModTwo p levelThreeSeries = 0 := by
  have h2 : Odd p := Nat.coprime_two_right.mp (h6.of_dvd_right (by decide))
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mp (h6.symm.of_dvd_left (by decide))
  ext n
  rw [coeff_heckeModTwo, map_zero]
  have h := congrArg (Nat.cast : ℕ → ZMod 2) (sigmaPrimeTo_rec hp h3 n)
  simp only [levelThreeSeries, coeff_mk]
  split <;> rename_i hpn <;>
    simpa [hpn, ZMod.natCast_eq_one_iff_odd.mpr h2, CharTwo.add_self_eq_zero] using h

private noncomputable def divisorSeries (k : ℕ) : Z :=
  mk fun n => ∑ d ∈ n.divisors, (d : ℤ) ^ k

private theorem sum_divisors_multiple (p : ℕ) (hp : p ≠ 0) (n : ℕ) :
    (∑ d ∈ n.divisors with p ∣ d, (d : ℤ)) =
      p * coeff n (expand p hp (divisorSeries 1)) := by
  rw [coeff_expand]
  split
  next h =>
    obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp), divisorSeries, coeff_mk, Finset.mul_sum]
    symm
    refine Finset.sum_nbij' (p * ·) (· / p) ?_ ?_ ?_ ?_ ?_
    · simp [Nat.mem_divisors, Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hp), hp]
    · intro i hi
      obtain ⟨⟨hi, hm⟩, ⟨j, rfl⟩⟩ := (by simpa only [Finset.mem_filter, Nat.mem_divisors] using hi :
        (i ∣ p * m ∧ p * m ≠ 0) ∧ p ∣ i)
      rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]
      exact Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hp)).mp hi,
        right_ne_zero_of_mul hm⟩
    · exact fun _ _ => Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)
    · exact fun _ hi => Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2
    · simp
  next h =>
    rw [mul_zero]
    exact Finset.sum_eq_zero fun i hi =>
      (h (dvd_trans (Finset.mem_filter.mp hi).2 (Nat.dvd_of_mem_divisors
        (Finset.mem_filter.mp hi).1))).elim

private noncomputable def R : Z := divisorSeries 1 - 3 * V₃ (divisorSeries 1)

private theorem coeff_R (n : ℕ) : coeff n R = (sigmaPrimeTo 3 n : ℤ) := by
  rw [R, map_sub, show (3 : Z) = C 3 by simp, coeff_C_mul,
    show (3 : ℤ) = ↑(3 : ℕ) by rfl, ← sum_divisors_multiple 3 (by decide),
    divisorSeries, coeff_mk, sigmaPrimeTo, Nat.cast_sum, sub_eq_iff_eq_add, add_comm,
    Finset.sum_filter_add_sum_filter_not]
  simp

-- Only the even divisors contribute to the difference modulo four.
private theorem divisorSeries_congr :
    ∃ c : Z, divisorSeries 1 = divisorSeries 5 + 2 * V₂ (divisorSeries 1) + 4 * c := by
  let a (d : ℕ) : ℤ := d - (d : ℤ) ^ 5 - (if 2 ∣ d then (d : ℤ) else 0)
  have ha (d : ℕ) : 4 ∣ a d := by
    have aux : ∀ x : ZMod 4, x - x ^ 5 - (if x = 0 ∨ x = 2 then x else 0) = 0 := by decide
    have parity : 2 ∣ d ↔ (d : ZMod 4) = 0 ∨ (d : ZMod 4) = 2 := by
      simp only [← (ZMod.val_injective 4).eq_iff]
      simp only [ZMod.val_natCast, ZMod.val_zero, show (2 : ZMod 4).val = 2 by decide]
      omega
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
    simpa [a, parity, apply_ite (Int.cast : ℤ → ZMod 4)] using aux d
  choose b hb using ha
  refine ⟨mk fun n => ∑ d ∈ n.divisors, b d, ?_⟩
  ext n
  rw [map_add, map_add, show (2 : Z) = C 2 by simp, coeff_C_mul,
    show (2 : ℤ) = ↑(2 : ℕ) by rfl, ← sum_divisors_multiple 2 (by decide),
    show (4 : Z) = C 4 by simp, coeff_C_mul, coeff_mk, Finset.mul_sum, Finset.sum_filter]
  simp only [divisorSeries, coeff_mk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h := hb d
  dsimp [a] at h
  linear_combination h

private theorem exists_third_series :
    ∃ b : Z, (1 + 12 * R) ^ 3 - (1 - 504 * V₃ (divisorSeries 5)) -
        36 * (divisorSeries 5 - V₃ (divisorSeries 5)) = 72 * b ∧
      red b = levelThreeSeries ^ 2 := by
  obtain ⟨c, hc⟩ := divisorSeries_congr
  refine ⟨V₂ R + 2 * (c - 3 * V₃ c + 3 * V₃ (divisorSeries 5) + 3 * R ^ 2 + 12 * R ^ 3),
    ?_, ?_⟩
  · have comm : V₂ (V₃ (divisorSeries 1)) = V₃ (V₂ (divisorSeries 1)) := by
      rw [← expand_mul, ← expand_mul]
    have h3 := congrArg V₃ hc
    simp only [map_add, map_mul, map_ofNat] at h3
    rw [R, map_sub, map_mul, map_ofNat, comm]
    linear_combination 36 * hc - 108 * h3
  · have h : red R = levelThreeSeries := by ext; simp [coeff_map, coeff_R, levelThreeSeries]
    have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 2 →+* PowerSeries (ZMod 2))
        (show (2 : ZMod 2) = 0 by decide)
    have he := FiniteField.PowerSeries.expand_card levelThreeSeries
    simp only [ZMod.card] at he
    rw [map_add, map_mul, map_ofNat, h2, zero_mul, add_zero, map_expand, h, he]

private theorem rescaled_E6 :
    ∃ f : ModularForm (Gamma0 3) 6,
      qExpansion 1 f = liftQ (V₃ TateCurve.eisenstein6) := by
  let g := ModularForm.rescaleGamma1 (d := 3) (R := 1) (M := 3) (by decide) 6
    (E₆.restrict (Subgroup.map_le_range _ _))
  let f : ModularForm (Gamma0 3) 6 :=
    { toFun := g
      slash_action_eq' := fun γ hγ => by
        dsimp only [g]
        rw [coe_rescaleGamma1_apply, coe_restrict]
        exact CuspForm.rescaleSlash_slash (R := 1) (d := 3)
          (M := 3) (by decide) 6 (f := E₆)
          (fun δ hδ => E₆.slash_action_eq' δ (Subgroup.map_le_range _ _ hδ)) hγ
      holo' := g.holo'
      bdd_at_cusps' := fun hc => g.bdd_at_cusps' hc.of_isFiniteRelIndex }
  refine ⟨(3 ^ ((6 : ℤ) - 1) : ℂ)⁻¹ • f, ?_⟩
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma0 3),
    map_expand, ← ModularCurve.qExpansion_E6_eq_map_eisenstein6]
  ext n
  rw [coeff_smul, coeff_expand, ← ModularFormClass.qCoeff_eq, ← ModularFormClass.qCoeff_eq]
  change (3 ^ ((6 : ℤ) - 1) : ℂ)⁻¹ • ModularFormClass.qCoeff g n = _
  dsimp only [g]
  rw [ModularForm.qCoeff_rescaleGamma1]
  split <;> simp [smul_eq_mul, ModularForm.coe_restrict]

private theorem qExpansion_A :
    ∃ A : ModularForm (Gamma0 3) 2, qExpansion 1 A = liftQ (1 + 12 * R) := by
  refine ⟨(2 : ℂ)⁻¹ • eisensteinTwoGamma0 3, ?_⟩
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma0 3)]
  ext n
  rw [coeff_smul, ← ModularFormClass.qCoeff_eq, qCoeff_eisensteinTwoGamma0, coeff_map,
    map_add, coeff_one, show (12 : Z) = C 12 by simp, coeff_C_mul, coeff_R]
  by_cases hn : n = 0
  · norm_num [hn, sigmaPrimeTo, eisensteinTwoCoeff_zero]
  rw [eisensteinTwoCoeff_of_ne_zero _ hn, ite_eq_right hn]
  simp [smul_eq_mul]
  ring

private theorem integral_weight_six :
    ∃ (f₀ f₁ f₂ : ModularForm (Gamma0 3) 6) (b : Z),
      qExpansion 1 f₀ = liftQ (1 - 504 * V₃ (divisorSeries 5)) ∧
      qExpansion 1 f₁ = liftQ (divisorSeries 5 - V₃ (divisorSeries 5)) ∧
      qExpansion 1 f₂ = liftQ b ∧ red b = levelThreeSeries ^ 2 ∧
      (1 + 12 * R) ^ 3 - (1 - 504 * V₃ (divisorSeries 5)) -
        36 * (divisorSeries 5 - V₃ (divisorSeries 5)) = 72 * b := by
  have he : TateCurve.eisenstein6 = 1 - 504 * divisorSeries 5 := by
    ext n
    rw [TateCurve.eisenstein6, coeff_mk, map_sub, coeff_one, show (504 : Z) = C 504 by simp,
      coeff_C_mul, divisorSeries, coeff_mk]
    by_cases hn : n = 0 <;> simp [hn]
  obtain ⟨f₀, h₀⟩ := rescaled_E6
  obtain ⟨A, hA⟩ := qExpansion_A
  obtain ⟨b, hb, hr⟩ := exists_third_series
  let g : ModularForm (Gamma0 3) 6 := E₆.restrict (Subgroup.map_le_range _ _)
  have hG : qExpansion 1 g = liftQ (1 - 504 * divisorSeries 5) := by
    rw [← he]
    exact ModularCurve.qExpansion_E6_eq_map_eisenstein6
  rw [he, map_sub, map_one, map_mul, map_ofNat] at h₀
  let f₁ : ModularForm (Gamma0 3) 6 := (504 : ℂ)⁻¹ • (f₀ - g)
  have per := one_mem_strictPeriods_Gamma0 3
  have h₁ : qExpansion 1 f₁ = liftQ (divisorSeries 5 - V₃ (divisorSeries 5)) := by
    dsimp only [f₁]
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos per, FunLike.coe_sub,
      ModularForm.qExpansion_sub one_pos per, h₀, hG, ← map_sub,
      show 1 - 504 * V₃ (divisorSeries 5) - (1 - 504 * divisorSeries 5) =
        504 * (divisorSeries 5 - V₃ (divisorSeries 5)) by ring, map_mul, map_ofNat,
      show (504 : PowerSeries ℂ) = C 504 by rw [map_ofNat], ← smul_eq_C_mul,
      inv_smul_smul₀ (by norm_num : (504 : ℂ) ≠ 0)]
  let A₃ : ModularForm (Gamma0 3) 6 := ModularForm.mcast (by norm_num) (A.pow 3) rfl
  refine ⟨f₀, f₁, (72 : ℂ)⁻¹ • (A₃ - f₀ - (36 : ℂ) • f₁), b, h₀, h₁, ?_, hr, hb⟩
  dsimp only [A₃]
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos per, FunLike.coe_sub,
    ModularForm.qExpansion_sub one_pos per, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos per,
    ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos per, hA, h₀, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos per, h₁, smul_eq_C_mul _ 36, map_ofNat,
    show (36 : PowerSeries ℂ) = liftQ 36 by rw [map_ofNat], ← map_mul, ← map_pow,
    ← map_sub, ← map_sub,
    hb, map_mul, map_ofNat, show (72 : PowerSeries ℂ) = C 72 by rw [map_ofNat], ← smul_eq_C_mul,
    inv_smul_smul₀ (by norm_num : (72 : ℂ) ≠ 0)]

private def Column (d j : ℕ) : Prop :=
  ∃ (f : ModularForm (Gamma0 3) (6 * (d : ℤ))) (a : Z),
    qExpansion 1 f = liftQ a ∧ (j : ℕ∞) ≤ a.order ∧ red a = levelThreeSeries ^ j

private theorem Column.mul {d e i j : ℕ} (hf : Column d i) (hg : Column e j) :
    Column (d + e) (i + j) := by
  obtain ⟨f, a, hf, ha, hra⟩ := hf
  obtain ⟨g, b, hg, hb, hrb⟩ := hg
  refine ⟨ModularForm.mcast (by push_cast; ring) (f.mul g) rfl, a * b, ?_, ?_, ?_⟩
  · rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos
      (one_mem_strictPeriods_Gamma0 3), hf, hg, map_mul]
  · rw [order_mul, Nat.cast_add]
    exact add_le_add ha hb
  · rw [map_mul, hra, hrb, pow_add]

private theorem columns_one : Column 1 0 ∧ Column 1 1 ∧ Column 1 2 := by
  obtain ⟨f₀, f₁, f₂, b, h₀, h₁, h₂, hb, eq⟩ := integral_weight_six
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 2 →+* PowerSeries (ZMod 2))
      (show (2 : ZMod 2) = 0 by decide)
  simp only [Column, Nat.cast_one, pow_zero, pow_one]
  refine ⟨⟨f₀, _, h₀, by simp, ?_⟩, ⟨f₁, _, h₁, ?_, ?_⟩, ⟨f₂, b, h₂, ?_, hb⟩⟩
  · rw [map_sub, map_one, map_mul, map_ofNat, show (504 : PowerSeries (ZMod 2)) = 2 * 252 by
      norm_num, h2, zero_mul, zero_mul, sub_zero]
  · apply nat_le_order _ 1
    intro i hi
    have : i = 0 := by omega
    simp [this]
  · have hr : red R = levelThreeSeries := by ext; simp [coeff_map, coeff_R, levelThreeSeries]
    obtain ⟨c, hc⟩ := divisorSeries_congr
    rw [← hr, R, hc]
    simp only [map_sub, map_mul, map_add, map_ofNat, map_expand, h2,
      show (3 : PowerSeries (ZMod 2)) = 1 by rw [show (3 : PowerSeries (ZMod 2)) = 2 + 1 by
        norm_num, h2, zero_add],
      show (4 : PowerSeries (ZMod 2)) = 0 by rw [show (4 : PowerSeries (ZMod 2)) = 2 * 2 by
        norm_num, h2, zero_mul], zero_mul, one_mul, add_zero]
  · apply nat_le_order _ 2
    intro i hi
    have h := congrArg (coeff i) eq
    rw [show (12 : Z) = C 12 by simp, show (504 : Z) = C 504 by simp,
      show (36 : Z) = C 36 by simp, show (72 : Z) = C 72 by simp, pow_succ, pow_two] at h
    have hs : Finset.HasAntidiagonal.antidiagonal 1 = ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) :=
      by decide
    interval_cases i <;>
      norm_num [map_sub, coeff_C_mul, coeff_mul, hs, Finset.Nat.antidiagonal_zero, coeff_one,
        coeff_R, sigmaPrimeTo, coeff_expand, divisorSeries, Nat.divisors_one,
        Finset.sum_filter] at h
    · simpa only [coeff_zero_eq_constantCoeff] using h
    · exact h

/-- For `0 ≤ j ≤ 2d` there is a weight-`6d` form for `Γ₀(3)` with integral expansion
starting at order `j`, odd leading coefficient and reduction modulo two equal to the
`j`-th power of `levelThreeSeries`. -/
public theorem levelThree_column (d j : ℕ) (hj : j ≤ 2 * d) :
    ∃ (f : ModularForm (Gamma0 3) (6 * (d : ℤ))) (a : Z), qExpansion 1 f = liftQ a ∧
      (∀ i < j, coeff i a = 0) ∧ Odd (coeff j a) ∧ red a = levelThreeSeries ^ j := by
  have cols (e l : ℕ) (hl : l ≤ 2 * e) : Column e l := by
    induction e generalizing l with
    | zero =>
      have : l = 0 := by omega
      subst l
      exact ⟨ModularForm.mcast (by simp) (1 : ModularForm (Gamma0 3) 0) rfl, 1,
        by rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_one, map_one], by simp, by simp⟩
    | succ e ih =>
      obtain ⟨a, b, c⟩ := columns_one
      rcases l with _ | _ | l
      · exact (ih 0 (by omega)).mul a
      · exact (ih 0 (by omega)).mul b
      · exact (ih l (by omega)).mul c
  obtain ⟨f, a, hf, ha, hr⟩ := cols d j hj
  refine ⟨f, a, hf, fun i hi => coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le ha), ?_, hr⟩
  have h : levelThreeSeries.order = ↑(1 : ℕ) := by
    rw [order_eq_nat]
    constructor
    · simp [levelThreeSeries, sigmaPrimeTo, Finset.sum_filter, show ¬3 ∣ 1 by decide]
    · intro i hi
      have : i = 0 := by omega
      simp [this, levelThreeSeries, sigmaPrimeTo]
  have hh : (red a).order = ↑j := by rw [hr, order_pow, h]; simp
  have hn := (order_eq_nat.mp hh).1
  rw [coeff_map, Int.coe_castRingHom] at hn
  exact ZMod.intCast_eq_one_iff_odd.mp ((show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ hn)

end MetaMathlibExt.RegularOverpartitionDyadicDensity
