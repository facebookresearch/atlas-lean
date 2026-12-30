/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.LevelThreeBasis
public import MathlibExt.NumberTheory.ModularForms.HeckeTypeStableCoefficients
import MathlibExt.NumberTheory.ModularForms.Gamma0Index
import MathlibExt.NumberTheory.ModularForms.SturmBoundGamma0
import MathlibExt.NumberTheory.ModularForms.StrictPeriodsGamma0
import Mathlib.NumberTheory.ModularForms.NormTrace

/-!
# Reduction in weights divisible by six at level three

At each elimination step we multiply by the odd leading coefficient of the column,
so that additive errors can be controlled without dividing them by odd numbers.
The same elimination shows that the coefficients of each complex form in these
weights lie in a finitely generated additive group.
-/

namespace MetaMathlibExt.RegularOverpartitionDyadicDensity

open UpperHalfPlane ModularForm CongruenceSubgroup PowerSeries
open scoped MatrixGroups

local notation "Z" => PowerSeries ℤ
local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 2))
local notation "liftQ" => PowerSeries.map (Int.castRingHom ℂ)

private theorem eliminate (d : ℕ) (P : PowerSeries ℂ → Prop) (zero : P 0)
    (step : ∀ (j : ℕ), j ≤ 2 * d → ∀ a : Z, Odd (coeff j a) →
      red a = levelThreeSeries ^ j → ∀ F : PowerSeries ℂ,
      P ((↑(coeff j a : ℤ) : ℂ) • F - coeff j F • liftQ a) → P F)
    (f : ModularForm (Gamma0 3) (6 * (d : ℤ))) : P (qExpansion 1 f) := by
  suffices ∀ i ≤ 2 * d + 1, ∀ g : ModularForm (Gamma0 3) (6 * (d : ℤ)),
      (∀ n < i, coeff n (qExpansion 1 g) = 0) → P (qExpansion 1 g) from
    this 0 (by omega) f (by simp)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    intro g hg
    have hz : g = 0 := by
      apply ModularForm.sturm_bound_Gamma0
      rw [ModularCurve.Gamma0_index, ArithmeticFunction.dedekindPsi_prime Nat.prime_three]
      intro n hn
      apply hg
      omega
    rw [hz, FunLike.coe_zero, qExpansion_zero]
    exact zero
  | of_succ j hj ih =>
    intro g hg
    obtain ⟨h, a, ha, vanish, ho, hr⟩ := levelThree_column d j (by omega)
    have e (n : ℕ) : coeff n (qExpansion 1 h) = (↑(coeff n a : ℤ) : ℂ) := by
      rw [ha, coeff_map]; rfl
    have per := one_mem_strictPeriods_Gamma0 3
    have q (c b : ℂ) : qExpansion 1 (c • g - b • h : ModularForm (Gamma0 3) (6 * (d : ℤ))) =
        c • qExpansion 1 g - b • qExpansion 1 h := by
      rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos per, FunLike.coe_smul,
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos per,
        ModularForm.qExpansion_smul one_pos per]
    apply step j (by omega) a ho hr
    rw [← ha, ← q]
    apply ih
    intro n hn
    rw [q, map_sub, coeff_smul, coeff_smul, e, smul_eq_mul, smul_eq_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · simp [hg n hlt, vanish n hlt]
    · rw [mul_comm, sub_self]

/-- For each form of weight `6d` on `Γ₀(3)` with `d` natural, there is a finitely
generated ℤ-submodule of ℂ containing all its coefficients at infinity. -/
public theorem levelThree_coefficients (d : ℕ) (f : ModularForm (Gamma0 3) (6 * (d : ℤ))) :
    ∃ B : Submodule ℤ ℂ, B.FG ∧ ∀ n, coeff n (qExpansion 1 f) ∈ B := by
  apply eliminate d (fun F => ∃ B : Submodule ℤ ℂ, B.FG ∧ ∀ n, coeff n F ∈ B) _ _ f
  · exact ⟨⊥, Submodule.fg_bot, by simp⟩
  rintro j _ a ha _ F ⟨B, hB, hc⟩
  have hn : (↑(coeff j a : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast (show coeff j a ≠ 0 by rw [Int.odd_iff] at ha; omega)
  let u := LinearMap.mul ℤ ℂ (↑(coeff j a : ℤ) : ℂ)⁻¹
  refine ⟨_, (hB.sup (Submodule.fg_span_singleton (coeff j F))).map u, fun n => ?_⟩
  apply Submodule.mem_map.mpr
  refine ⟨(↑(coeff j a : ℤ) : ℂ) * coeff n F, ?_, inv_mul_cancel_left₀ hn _⟩
  have h := hc n
  rw [map_sub, coeff_smul, coeff_smul, coeff_map, Int.coe_castRingHom,
    smul_eq_mul, smul_eq_mul] at h
  exact Submodule.mem_sup.mpr ⟨_, h, _, Submodule.mem_span_singleton.mpr
    ⟨coeff n a, by rw [zsmul_eq_mul, mul_comm]⟩, sub_add_cancel _ _⟩

/-- Let `f` have weight `6d` on `Γ₀(3)` with `d` natural. Suppose the coefficients of
its expansion at infinity differ from an integral series `a` by elements of an additive
subgroup `B` of ℂ containing no odd integers. The reduction of `a` lies in the span of
the powers of `levelThreeSeries` through degree `2d`. -/
public theorem levelThree_reduction (d : ℕ) (f : ModularForm (Gamma0 3) (6 * (d : ℤ)))
    (B : AddSubgroup ℂ) (hB : ∀ z : ℤ, (z : ℂ) ∈ B → 2 ∣ z) (a : Z)
    (ha : ∀ n, coeff n (qExpansion 1 f) - (↑(coeff n a : ℤ) : ℂ) ∈ B) :
    red a ∈ powerSpan levelThreeSeries (2 * d + 1) := by
  revert a
  let W := powerSpan levelThreeSeries (2 * d + 1)
  apply eliminate d (fun F =>
    ∀ a : Z, (∀ n, coeff n F - (↑(coeff n a : ℤ) : ℂ) ∈ B) → red a ∈ W) _ _ f
  · intro a ha
    have he : red a = 0 := by
      ext n
      rw [coeff_map, Int.coe_castRingHom, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hB _ (by simpa using B.neg_mem (ha n))
    rw [he]
    exact W.zero_mem
  intro j hj b hb hr F ih a ha
  have he := ih (coeff j b • a - coeff j a • b) (by
    intro n
    rw [map_sub, map_sub, coeff_smul, coeff_smul, map_zsmul, map_zsmul, coeff_map,
      Int.coe_castRingHom, smul_eq_mul, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    have h := B.sub_mem (B.zsmul_mem (ha n) (coeff j b)) (B.zsmul_mem (ha j) (coeff n b))
    rw [zsmul_eq_mul, zsmul_eq_mul] at h
    convert h using 1
    ring)
  rw [map_sub, map_zsmul, map_zsmul, zsmul_eq_mul, hr] at he
  have hodd : (↑(coeff j b : ℤ) : PowerSeries (ZMod 2)) = 1 := by
    simpa only [map_intCast, map_one] using congrArg (C : ZMod 2 →+* PowerSeries (ZMod 2))
      (ZMod.intCast_eq_one_iff_odd.mpr hb)
  rw [hodd, one_mul] at he
  have hm : levelThreeSeries ^ j ∈ W := Submodule.subset_span ⟨j, Nat.lt_succ_of_le hj, rfl⟩
  exact (W.sub_mem_iff_left (W.toAddSubgroup.zsmul_mem hm (coeff j a))).mp he

/-- For a positive level `N`, a positive weight and a form of character `ε` on `Γ₁(N)`
with integral expansion `a`, let `p` be an odd prime not dividing `N` with `ε(p) = ±1`.
The form given by `ModularForm.exists_heckeT_of_hasNebentypus` has the same weight
and character and an integral expansion reducing to the binary Hecke image of `a`.
At every index not divisible by `p` its integral coefficient equals that of `a`
at the index multiplied by `p`. -/
public theorem integral_hecke {N p : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k)
    {ε : DirichletCharacter ℂ N} (f : ModularForm (Gamma1 N) k) (hf : HasNebentypus ε f)
    (a : Z) (ha : qExpansion 1 f = liftQ a)
    (hp : p.Prime) (hodd : Odd p) (hpN : ¬p ∣ N) (hε : ε p = 1 ∨ ε p = -1) :
    ∃ (g : ModularForm (Gamma1 N) k) (b : Z), HasNebentypus ε g ∧ qExpansion 1 g = liftQ b ∧
      red b = heckeModTwo p (red a) ∧ ∀ n, ¬p ∣ n → coeff n b = coeff (p * n) a := by
  obtain ⟨g, hg, he⟩ := exists_heckeT_of_hasNebentypus f hf p hp hpN
  obtain ⟨u, hu, eu⟩ : ∃ u : ℤ, Odd u ∧ ε p = (u : ℂ) := by
    rcases hε with h | h
    · exact ⟨1, by decide, by simpa⟩
    · exact ⟨-1, by decide, by simpa⟩
  let c := u * (p : ℤ) ^ (k - 1).toNat
  have hc : Odd c := hu.mul ((show Odd (p : ℤ) by exact_mod_cast hodd).pow)
  have ec : ε p * (p : ℂ) ^ (k - 1) = (c : ℂ) := by
    rw [eu]
    simp only [c, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← zpow_natCast,
      Int.toNat_of_nonneg (show 0 ≤ k - 1 by omega)]
  refine ⟨g, mk fun n => coeff (p * n) a + c * (if p ∣ n then coeff (n / p) a else 0),
    hg, ?_, ?_, ?_⟩
  · ext n
    rw [← ModularFormClass.qCoeff_eq, he, ec]
    by_cases hd : p ∣ n <;> simp [hd, ModularFormClass.qCoeff_eq, ha, coeff_map]
  · ext n
    rw [coeff_heckeModTwo]
    by_cases hd : p ∣ n <;> simp [hd, coeff_map, ZMod.intCast_eq_one_iff_odd.mpr hc]
  · intro n hn
    simp [hn]

private theorem hecke_even_power {p : ℕ} (hp : p.Prime) (h6 : p.Coprime 6)
    (d : ℕ) (hd : 0 < d) :
    heckeModTwo p (levelThreeSeries ^ (2 * d)) ∈ powerSpan levelThreeSeries (2 * d + 1) := by
  obtain ⟨f, a, ha, _, _, hr⟩ := levelThree_column d (2 * d) le_rfl
  let f' := f.restrict (Subgroup.map_mono (Gamma1_in_Gamma0 3))
  have eps (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 3) :
      (1 : DirichletCharacter ℂ 3) ((γ 1 1 : ℤ) : ZMod 3) = 1 :=
    MulChar.one_apply ((Group.isUnit (⟨γ, hγ⟩ : Gamma0 3)).map (Gamma0Map 3))
  have hf' : HasNebentypus 1 f' := by
    rw [hasNebentypus_iff_slash]
    intro γ hγ
    rw [eps γ hγ, one_smul]
    exact f.slash_action_eq' _ (Subgroup.mem_map_of_mem _ hγ)
  have h3 : p.Coprime 3 := h6.of_dvd_right (by decide)
  obtain ⟨g, b, hg, hb, he, _⟩ := integral_hecke (by omega) f' hf' a ha hp
    (Nat.coprime_two_right.mp (h6.of_dvd_right (by decide)))
    (hp.coprime_iff_not_dvd.mp h3) (.inl (MulChar.one_apply ((ZMod.isUnit_iff_coprime p 3).mpr h3)))
  let g₀ : ModularForm (Gamma0 3) (6 * (d : ℤ)) :=
    { toFun := g
      slash_action_eq' := by
        rintro _ ⟨γ, hγ, rfl⟩
        rw [hasNebentypus_iff_slash.mp hg γ hγ, eps γ hγ, one_smul]
      holo' := g.holo'
      bdd_at_cusps' := fun hc => g.bdd_at_cusps' hc.of_isFiniteRelIndex }
  rw [← hr, ← he]
  apply levelThree_reduction d g₀ ⊥
  · intro z hz
    have : z = 0 := by exact_mod_cast (show (z : ℂ) = 0 from hz)
    simp [this]
  · intro n
    change coeff n (qExpansion 1 g) - _ = 0
    rw [hb, coeff_map, Int.coe_castRingHom, sub_self]

/-- For any prime coprime to six, the binary Hecke operator takes every combination
of powers of `levelThreeSeries` through degree `n` to a combination of powers with
exponents strictly below `n`, including the zero result for constants. -/
public theorem heckeModTwo_powerSpan {p : ℕ} (hp : p.Prime) (h6 : p.Coprime 6)
    (n : ℕ) {f : PowerSeries (ZMod 2)} (hf : f ∈ powerSpan levelThreeSeries (n + 1)) :
    heckeModTwo p f ∈ powerSpan levelThreeSeries n :=
  heckeModTwo_lowers (Nat.coprime_two_right.mp (h6.of_dvd_right (by decide))) _
    levelThreeSeries_even (heckeModTwo_levelThreeSeries hp h6) (hecke_even_power hp h6) n hf

end MetaMathlibExt.RegularOverpartitionDyadicDensity
