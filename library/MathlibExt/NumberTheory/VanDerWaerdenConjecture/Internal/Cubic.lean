/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.SmallDegrees
public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.CubicCount

/-!
# Van der Waerden's conjecture: degree three

The residual cubics in `residual 3 H 0 0 0 0 (highPower 3)` number `O(H²)`; we bound their `radPQ`
and apply the square-discriminant count.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open Function Polynomial Filter

noncomputable section

attribute [local instance] algClosureK algClosedK normalK galoisK splitK

open scoped Pointwise ComplexConjugate
open MulAction

variable {a b n H : ℕ} {g : Fin a → K[X]} {p : ℤ[X]}
variable {t : ℕ}
variable {p' : ℤ[X]} {g' : Fin a → K[X]}

open NumberField
open scoped NumberField

attribute [local instance] nf galL

attribute [local instance] field_nf
section Cubic

/-- The quadratic invariant `a² - 3b` of a monic cubic `x³ + a x² + b x + c`. -/
private def invP (p : ℤ[X]) : ℤ := p.coeff 2 ^ 2 - 3 * p.coeff 1

/-- The cubic invariant `2a³ - 9ab + 27c` of a monic cubic `x³ + a x² + b x + c`. -/
private def invQ (p : ℤ[X]) : ℤ := 2 * p.coeff 2 ^ 3 - 9 * p.coeff 2 * p.coeff 1 + 27 * p.coeff 0

private theorem sq_disc {H : ℕ} {p : ℤ[X]} (hp : p ∈ exceptional 3 H) :
    ∃ δ : ℤ, δ ≠ 0 ∧ 4 * invP p ^ 3 - invQ p ^ 2 = 27 * δ ^ 2 := by
  classical
  have hm := hp.1.1
  have hn : p.natDegree = 3 := natDegree_eq_of_degree_eq_some hp.1.2.1
  set a := p.coeff 2
  set b := p.coeff 1
  set c := p.coeff 0
  have hpe : p = X ^ 3 + C a * X ^ 2 + C b * X + C c := by
    have h3c : p.coeff 3 = 1 := by have := hm.coeff_natDegree; rwa [hn] at this
    have hs := p.as_sum_range_C_mul_X_pow
    rw [hn] at hs
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h3c, map_one, one_mul, pow_zero,
      pow_one, mul_one, zero_add] at hs
    rw [hs]; ring
  set O := 𝓞 (L p)
  let e : Fin 3 ≃ R p := (Fintype.equivFinOfCardEq (root_card hp)).symm
  set x : Fin 3 → O := fun i ↦ intRoot hm (e i)
  have hprod : p.map (algebraMap ℤ O) = (X - C (x 0)) * (X - C (x 1)) * (X - C (x 2)) := by
    rw [← intRoot_prod hp, ← Equiv.prod_comp e, Fin.prod_univ_three]
  set A : O := algebraMap ℤ O a
  set B : O := algebraMap ℤ O b
  set Cc : O := algebraMap ℤ O c
  have hexp : X ^ 3 + C A * X ^ 2 + C B * X + C Cc =
      X ^ 3 + C (-(x 0 + x 1 + x 2)) * X ^ 2 + C (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) * X +
        C (-(x 0 * x 1 * x 2)) := by
    have hmap : p.map (algebraMap ℤ O) = X ^ 3 + C A * X ^ 2 + C B * X + C Cc := by
      have := congrArg (Polynomial.map (algebraMap ℤ O)) hpe
      rw [this]; simp [A, B, Cc]
    rw [← hmap, hprod]; simp only [map_neg, map_add, map_mul]; ring
  have hA : A = -(x 0 + x 1 + x 2) := by
    have := congrArg (fun q : O[X] ↦ q.coeff 2) hexp
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at this
    norm_num at this
    linear_combination this
  have hB : B = x 0 * x 1 + x 0 * x 2 + x 1 * x 2 := by
    have := congrArg (fun q : O[X] ↦ q.coeff 1) hexp
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at this
    norm_num at this
    linear_combination this
  have hC : Cc = -(x 0 * x 1 * x 2) := by
    have := congrArg (fun q : O[X] ↦ q.coeff 0) hexp
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C] at this
    norm_num at this
    linear_combination this
  set δ : O := (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2)
  have hid : algebraMap ℤ O (4 * invP p ^ 3 - invQ p ^ 2) = 27 * δ ^ 2 := by
    simp only [invP, invQ, map_sub, map_mul, map_pow, map_add, map_ofNat]
    change 4 * (A ^ 2 - 3 * B) ^ 3 - (2 * A ^ 3 - 9 * A * B + 27 * Cc) ^ 2 = 27 * δ ^ 2
    rw [hA, hB, hC]; simp only [δ]; ring
  -- the roots are distinct, so `δ ≠ 0`
  have hin : Function.Injective (inL (p := p)) :=
    Subtype.val_injective.comp (Gal.rootsEquivRootsAux _ _).symm.injective
  have hx_inj : Function.Injective x := by
    intro i j h
    have h2 : (x i : L p) = x j := congrArg (algebraMap O (L p)) h
    change inL (e i) = inL (e j) at h2
    exact e.injective (hin h2)
  have hne : ∀ i j : Fin 3, i ≠ j → x i - x j ≠ 0 := fun i j hij h ↦
    hij (hx_inj (sub_eq_zero.mp h))
  have hδ0 : δ ≠ 0 := by
    simp only [δ]
    exact mul_ne_zero (mul_ne_zero (hne 0 1 (by decide)) (hne 0 2 (by decide)))
      (hne 1 2 (by decide))
  -- the Galois group has order three
  have hG : Nat.card (qpoly p).Gal = 3 := by
    have hlt : Nat.card (qpoly p).Gal < 6 := hp.2.2
    have := Gal.galAction_isPretransitive (qpoly p) K hp.2.1
    obtain ⟨r⟩ : Nonempty (R p) := ⟨e 0⟩
    have horb : MulAction.orbit (qpoly p).Gal r = Set.univ := by
      ext y; simp only [Set.mem_univ, iff_true]; exact MulAction.exists_smul_eq _ r y
    have h3 : 3 ∣ Nat.card (qpoly p).Gal := by
      have := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (qpoly p).Gal r
      rw [← Nat.card_eq_fintype_card (α := (qpoly p).Gal)] at this
      rw [← this]
      apply Dvd.dvd.mul_right
      rw [show Fintype.card (MulAction.orbit (qpoly p).Gal r) = 3 by
        rw [← Nat.card_eq_fintype_card, horb, Nat.card_univ, Nat.card_eq_fintype_card,
          root_card hp]]
    have hpos : 0 < Nat.card (qpoly p).Gal := Nat.card_pos
    omega
  -- `δ` is fixed by the Galois group
  have hfix : ∀ σ : (qpoly p).Gal, galRestrict ℤ ℚ (L p) O σ δ = δ := by
    intro σ
    set τ := galRestrict ℤ ℚ (L p) O σ
    have hsq : τ δ ^ 2 = δ ^ 2 := by
      have h1 : τ (algebraMap ℤ O (4 * invP p ^ 3 - invQ p ^ 2)) =
          algebraMap ℤ O (4 * invP p ^ 3 - invQ p ^ 2) := τ.commutes _
      rw [hid, map_mul, map_pow] at h1
      have h27 : (27 : O) ≠ 0 := by
        have : ((27 : ℤ) : O) ≠ 0 := by exact_mod_cast (show (27 : ℤ) ≠ 0 by norm_num)
        exact_mod_cast this
      have h27' : τ 27 = 27 := by
        have := τ.commutes (27 : ℤ); simpa using this
      rw [h27'] at h1
      exact mul_left_cancel₀ h27 h1
    have hσ3 : σ ^ 3 = 1 := by rw [← hG]; exact pow_card_eq_one'
    have hσ3' : (show Gal(L p/ℚ) from σ) ^ 3 = 1 := hσ3
    have hτ3' : τ ^ 3 = 1 := by
      have h := map_pow (galRestrict ℤ ℚ (L p) O) (show Gal(L p/ℚ) from σ) 3
      rw [hσ3', map_one] at h
      exact h.symm
    have hτ3 : τ (τ (τ δ)) = δ := by
      have := congrArg (fun f : O ≃ₐ[ℤ] O ↦ f δ) hτ3'
      simpa [pow_succ, AlgEquiv.mul_apply] using this
    have hfac : (τ δ - δ) * (τ δ + δ) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have hneg : τ δ = -δ := by linear_combination h
      have : τ (τ (τ δ)) = -δ := by rw [hneg, map_neg, hneg, neg_neg, hneg]
      rw [hτ3] at this
      have h2 : (2 : O) * δ = 0 := by linear_combination this
      rcases mul_eq_zero.mp h2 with h3 | h3
      · have : ((2 : ℤ) : O) ≠ 0 := by exact_mod_cast (show (2 : ℤ) ≠ 0 by norm_num)
        exact this (by exact_mod_cast h3)
      · exact hδ0 h3
  -- `δ` is a rational integer
  obtain ⟨d, hd⟩ : ∃ d : ℤ, algebraMap ℤ O d = δ := by
    have hfixL : ∀ f : Gal(L p/ℚ), f (δ : L p) = δ := by
      intro f
      have := congrArg (algebraMap O (L p)) (hfix f)
      rw [algebraMap_galRestrict_apply] at this
      exact this
    obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (δ : L p)).mpr hfixL
    have hint : IsIntegral ℤ q := by
      have h1 : IsIntegral ℤ (algebraMap ℚ (L p) q) := by rw [hq]; exact δ.isIntegral_coe
      exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ (L p))
        (algebraMap ℚ (L p)).injective).mp h1
    obtain ⟨d, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    refine ⟨d, ?_⟩
    apply RingOfIntegers.ext
    rw [← hq]
    simp
  refine ⟨d, fun h0 ↦ hδ0 (by rw [← hd, h0, map_zero]), ?_⟩
  have hinj : Function.Injective (algebraMap ℤ O) := (algebraMap ℤ O).injective_int
  apply hinj
  rw [hid, map_mul, map_pow, hd]
  simp

private theorem strong_of_dvd {H : ℕ} {p : ℤ[X]} (hp : p ∈ box 3 H) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (h3 : 3 < ℓ) (hP : (ℓ : ℤ) ∣ invP p) (hQ : (ℓ : ℤ) ∣ invQ p) : strong p 3 ℓ := by
  have := Fact.mk hℓ
  obtain ⟨hm, hd, _⟩ := hp
  have hn : p.natDegree = 3 := natDegree_eq_of_degree_eq_some hd
  set a := p.coeff 2
  set b := p.coeff 1
  set c := p.coeff 0
  have hpe : p = X ^ 3 + C a * X ^ 2 + C b * X + C c := by
    have h3c : p.coeff 3 = 1 := by have := hm.coeff_natDegree; rwa [hn] at this
    have hs := p.as_sum_range_C_mul_X_pow
    rw [hn] at hs
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h3c, map_one, one_mul, pow_zero,
      pow_one, mul_one, zero_add] at hs
    rw [hs]; ring
  have h3 : ((3 : ℕ) : ZMod ℓ) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by norm_num) h; omega
  have h3' : (3 : ZMod ℓ) ≠ 0 := by exact_mod_cast h3
  set ρ : ZMod ℓ := -(a : ZMod ℓ) / 3
  have ha : (a : ZMod ℓ) = -3 * ρ := by simp only [ρ]; field_simp
  have hPm : ((invP p : ℤ) : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hP
  have hQm : ((invQ p : ℤ) : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hQ
  simp only [invP, invQ] at hPm hQm
  push_cast at hPm hQm
  have hb : (b : ZMod ℓ) = 3 * ρ ^ 2 := by
    rw [ha] at hPm
    have : (3 : ZMod ℓ) * (b - 3 * ρ ^ 2) = 0 := by linear_combination -hPm
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h h3'
    · linear_combination h
  have hc : (c : ZMod ℓ) = -ρ ^ 3 := by
    rw [ha, hb] at hQm
    have : (27 : ZMod ℓ) * (c + ρ ^ 3) = 0 := by linear_combination hQm
    have h27 : (27 : ZMod ℓ) ≠ 0 := by
      have : (27 : ZMod ℓ) = 3 ^ 3 := by norm_num
      rw [this]; exact pow_ne_zero 3 h3'
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h h27
    · linear_combination h
  refine ⟨ZMod ℓ, inferInstance, inferInstance, by simp, fun _ ↦ ρ, ?_, ?_⟩
  · rw [hpe, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hA : ∀ z : ℤ, algebraMap ℤ (ZMod ℓ) z = (z : ZMod ℓ) := fun z ↦ by simp
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, hA]
    rw [ha, hb, hc, Polynomial.C_neg, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_mul,
      Polynomial.C_pow, Polynomial.C_pow, show (C (3 : ZMod ℓ)) =
        (3 : (ZMod ℓ)[X]) from map_ofNat C 3]
    ring
  · rw [Set.range_const, Set.ncard_singleton]

private theorem radPQ_le : ∀ᶠ H in atTop, ∀ p ∈ residual 3 H 0 0 0 0 (highPower 3),
    (radPQ (invP p) (invQ p) : ℝ) ≤
      2 * (H : ℝ) ^ ((101 : ℝ) / 100) := by
  classical
  set cW : ℕ := (W 3 (X ^ 3 + X : ℤ[X])).natAbs
  have hcW : 0 < cW := Int.natAbs_pos.mpr (W_sample le_rfl)
  -- eventually `cW * H ^ (1 / 5400) ≤ H ^ (1 / 100)`
  have hev : ∀ᶠ H : ℕ in atTop, (cW : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 5400) ≤
      (H : ℝ) ^ ((1 : ℝ) / 100) := by
    have hlim : Filter.Tendsto (fun H : ℕ ↦ (H : ℝ) ^ ((1 : ℝ) / 100 - 1 / 5400)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually_ge_atTop (cW : ℝ), eventually_ge_atTop 1] with H hH hH1
    have hH0 : (0 : ℝ) < H := by exact_mod_cast hH1
    calc (cW : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 5400) ≤ (H : ℝ) ^ ((1 : ℝ) / 100 - 1 / 5400) *
          (H : ℝ) ^ ((1 : ℝ) / 5400) := mul_le_mul_of_nonneg_right hH (by positivity)
      _ = (H : ℝ) ^ ((1 : ℝ) / 100) := by rw [← Real.rpow_add hH0]; norm_num
  filter_upwards [hev, eventually_ge_atTop 1] with H hev hH1 p hp
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH1
  have hbox : p ∈ box 3 H := (residual_sub hp).1.1
  have hW : W 3 p ≠ 0 := fun h ↦ hp.1.2 (Or.inl ⟨hbox, h⟩)
  have hnw : p ∉ veryWide 3 H (highPower 3) := hp.2
  set S := (Int.gcd (invP p) (invQ p)).primeFactors.filter (3 < ·)
  set Se := S.filter fun ℓ ↦ eligible 3 ℓ
  set Si := S.filter fun ℓ ↦ ¬ eligible 3 ℓ
  have hsplit : radPQ (invP p) (invQ p) =
      (∏ ℓ ∈ Se, ℓ) * ∏ ℓ ∈ Si, ℓ := by
    unfold radPQ
    exact (Finset.prod_filter_mul_prod_filter_not S (fun ℓ ↦ eligible 3 ℓ) (fun ℓ ↦ ℓ)).symm
  have hmemS : ∀ ℓ ∈ S, ℓ.Prime ∧ 3 < ℓ ∧ (ℓ : ℤ) ∣ invP p ∧ (ℓ : ℤ) ∣ invQ p := by
    intro ℓ hℓ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hℓ
    have hp' := Nat.prime_of_mem_primeFactors h1
    have hd := Nat.dvd_of_mem_primeFactors h1
    refine ⟨hp', h2, ?_, ?_⟩
    · exact (Int.natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_left ..)
    · exact (Int.natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_right ..)
  -- the eligible part is small since `p` is not very wide
  have hSe : (Real.log (∏ ℓ ∈ Se, ℓ : ℕ)) ≤ Real.log (2 * (H : ℝ)) + 2 * threshold H
    (highPower 3) := by
    by_contra hlt
    push Not at hlt
    apply hnw
    refine ⟨hbox, hW, Se, hlt, fun ℓ hℓ ↦ ?_⟩
    obtain ⟨hS, hel⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨hpr, h3, hP, hQ⟩ := hmemS ℓ hS
    exact ⟨hel, h3, strong_of_dvd hbox hpr h3 hP hQ⟩
  have hSe_pos : (0 : ℝ) < (∏ ℓ ∈ Se, ℓ : ℕ) := by
    have : 0 < ∏ ℓ ∈ Se, ℓ := Finset.prod_pos fun ℓ hℓ ↦
      (hmemS ℓ (Finset.mem_filter.mp hℓ).1).1.pos
    exact_mod_cast this
  have hSe' : ((∏ ℓ ∈ Se, ℓ : ℕ) : ℝ) ≤ 2 * H * (H : ℝ) ^ ((1 : ℝ) / 5400) := by
    have h1 := Real.exp_le_exp.mpr hSe
    rw [Real.exp_log hSe_pos, Real.exp_add, Real.exp_log (by positivity)] at h1
    have h2 : Real.exp (2 * threshold H (highPower 3)) = (H : ℝ) ^ ((1 : ℝ) / 5400) := by
      rw [threshold, Real.rpow_def_of_pos hH0]
      congr 1
      simp only [highPower]; push_cast; ring
    rw [h2] at h1; exact h1
  -- the ineligible part divides `W 3 (X ^ 3 + X)`
  have hSi : ∏ ℓ ∈ Si, ℓ ≤ cW := by
    apply Nat.le_of_dvd hcW
    apply Finset.prod_primes_dvd
    · intro ℓ hℓ; exact Nat.prime_iff.mp (hmemS ℓ (Finset.mem_filter.mp hℓ).1).1
    · intro ℓ hℓ
      obtain ⟨hS, hnel⟩ := Finset.mem_filter.mp hℓ
      have hpr := (hmemS ℓ hS).1
      unfold eligible at hnel
      push Not at hnel
      exact Int.natCast_dvd.mp (hnel hpr) |>.trans (by simp [cW])
  rw [hsplit, Nat.cast_mul]
  calc ((∏ ℓ ∈ Se, ℓ : ℕ) : ℝ) * ((∏ ℓ ∈ Si, ℓ : ℕ) : ℝ) ≤
        (2 * H * (H : ℝ) ^ ((1 : ℝ) / 5400)) * cW :=
        mul_le_mul hSe' (by exact_mod_cast hSi) (by positivity) (by positivity)
    _ = 2 * H * ((cW : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 5400)) := by ring
    _ ≤ 2 * H * (H : ℝ) ^ ((1 : ℝ) / 100) := mul_le_mul_of_nonneg_left hev (by positivity)
    _ = 2 * (H : ℝ) ^ ((101 : ℝ) / 100) := by
        rw [mul_assoc, ← Real.rpow_one_add' hH0.le (by norm_num)]; norm_num

/-- The number of polynomials in `residual 3 H 0 0 0 0 (highPower 3)` is `O(H ^ (3 - 1))`. -/
theorem cubic_isBigO : (fun H ↦ ((residual 3 H 0 0 0 0 (highPower 3)).ncard : ℝ)) =O[atTop]
    (fun H ↦ (H ^ (3 - 1) : ℝ)) := by
  obtain ⟨C, hC⟩ := cubicSet_card
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [radPQ_le, eventually_ge_atTop 1] with H hrad hH
  set M := ⌊2 * (H : ℝ) ^ ((101 : ℝ) / 100)⌋₊
  have hM : (M : ℝ) ≤ 2 * (H : ℝ) ^ ((101 : ℝ) / 100) := Nat.floor_le (by positivity)
  set f : ℤ[X] → ℤ × ℤ × ℤ := fun p ↦ (p.coeff 2, p.coeff 1, p.coeff 0)
  have hbox : ∀ p ∈ residual 3 H 0 0 0 0 (highPower 3), p ∈ box 3 H := fun p hp ↦
    (residual_sub hp).1.1
  have hinj : Set.InjOn f (residual 3 H 0 0 0 0 (highPower 3)) := by
    intro p hp p' hp' he
    obtain ⟨hm, hd, _⟩ := hbox p hp
    obtain ⟨hm', hd', _⟩ := hbox p' hp'
    simp only [f, Prod.mk.injEq] at he
    have hn : p.natDegree = 3 := natDegree_eq_of_degree_eq_some hd
    have hn' : p'.natDegree = 3 := natDegree_eq_of_degree_eq_some hd'
    ext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 3 < i by omega) with h | h | h | h | h
    · subst h; exact he.2.2
    · subst h; exact he.2.1
    · subst h; exact he.1
    · subst h
      have h1 := hm.coeff_natDegree; have h2 := hm'.coeff_natDegree
      rw [hn] at h1; rw [hn'] at h2; rw [h1, h2]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  have hmaps : Set.MapsTo f (residual 3 H 0 0 0 0 (highPower 3))
      (cubicSet H M) := by
    intro p hp
    obtain ⟨_, _, hc⟩ := hbox p hp
    obtain ⟨δ, hδ, hdisc⟩ := sq_disc (residual_sub hp).1
    refine ⟨hc 2 (by norm_num), hc 1 (by norm_num), hc 0 (by norm_num), ⟨δ, hδ, ?_⟩, ?_⟩
    · simpa [invP, invQ] using hdisc
    · have h := hrad p hp
      have : (radPQ (invP p) (invQ p)) ≤
          M :=
        Nat.le_floor h
      simpa [invP, invQ] using this
  have hfin : (cubicSet H M).Finite := by
    refine ((Set.finite_Icc (-(H : ℤ)) H).prod ((Set.finite_Icc (-(H : ℤ)) H).prod
      (Set.finite_Icc (-(H : ℤ)) H))).subset ?_
    rintro ⟨a, b, c⟩ ⟨ha, hb, hc, _⟩
    exact ⟨abs_le.mp ha, abs_le.mp hb, abs_le.mp hc⟩
  have hle := Set.ncard_le_ncard_of_injOn f hmaps hinj hfin
  have hC' := hC H M hH hM
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  calc ((residual 3 H 0 0 0 0 (highPower 3)).ncard : ℝ)
      ≤ (cubicSet H M).ncard := by
        exact_mod_cast hle
    _ ≤ C * (H : ℝ) ^ 2 := hC'
    _ = C * (H : ℝ) ^ (3 - 1) := by norm_num

end Cubic

end

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal
