/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruences
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Instances.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.ModularForms.QParamProduct
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesTwo

/-!
# Modulo twelve congruences for two-regular tripartitions

The four progressions in `regularTripartitionCount_two_mod_twelve` have tripartition counts
divisible by twelve. The proof uses the three-dissection of the product of Euler series
and its coefficient recurrence modulo four, together with divisibility by three.

Source: Mohammed L. Nadji and Moussa Ahmia, *Congruences for l-Regular Tripartitions for
l in {2,3}*, INTEGERS 24 (2024), Article A86, Theorem 3, eqs. (31)–(34).
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

private def Evaluates (F : ℂ⟦X⟧) (f : ℂ → ℂ) : Prop :=
  ∀ τ : UpperHalfPlane, HasSum
    (fun n : ℕ ↦ coeff n F * Function.Periodic.qParam 1 (τ : ℂ) ^ n)
    (f (Function.Periodic.qParam 1 (τ : ℂ)))

private theorem Evaluates.mul {F G : ℂ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Evaluates F f) (hg : Evaluates G g) :
    Evaluates (F * G) (fun q ↦ f q * g q) :=
  ModularCurve.hasSum_qParam_mul 1 one_pos F G _ _ hf hg

private theorem Evaluates.pow {F : ℂ⟦X⟧} {f : ℂ → ℂ}
    (hf : Evaluates F f) (n : ℕ) : Evaluates (F ^ n) (fun q ↦ f q ^ n) := by
  induction n with
  | zero =>
    intro τ
    simpa +contextual [coeff_one, ite_mul] using (hasSum_ite_eq (0 : ℕ) (1 : ℂ))
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private theorem Evaluates.sub {F G : ℂ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Evaluates F f) (hg : Evaluates G g) :
    Evaluates (F - G) (fun q ↦ f q - g q) := by
  intro τ
  simpa [sub_mul] using (hf τ).sub (hg τ)

private theorem evaluates_C (c : ℂ) : Evaluates (C c) (fun _ ↦ c) := by
  intro τ
  simpa +contextual [coeff_C, ite_mul] using hasSum_ite_eq (0 : ℕ) c

private theorem evaluates_X : Evaluates (X : ℂ⟦X⟧) id := by
  intro τ
  simpa +contextual [coeff_X, ite_mul] using
    hasSum_ite_eq (1 : ℕ) (Function.Periodic.qParam 1 (τ : ℂ))

private theorem evaluates_euler (k : ℕ) (hk : k ≠ 0) :
    Evaluates (map (Int.castRingHom ℂ) (qEulerProduct k))
      (fun q ↦ eulerFunction (q ^ k)) := by
  rw [qEulerProduct_eq_expand k hk]
  intro τ
  let q := Function.Periodic.qParam 1 (τ : ℂ)
  have hq : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _)
      (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos) hk
  have inj : Function.Injective (k * ·) := mul_right_injective₀ hk
  apply (inj.hasSum_iff ?_).mp
  · refine (hasSum_eulerFunction_pentagonalSeries hq).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, coeff_map, coeff_expand_mul, pow_mul,
      Int.coe_castRingHom]
    congr 1
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨m, rfl⟩ := hn
      simp [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    · simp [coeff_pentagonalSeries_eq_zero _ hn]
  · intro n hn
    have hd : ¬ k ∣ n := by simpa [dvd_def, eq_comm] using hn
    simp [coeff_expand_of_not_dvd _ _ _ hd]

private theorem eq_of_evaluates {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Evaluates (map (Int.castRingHom ℂ) F) f)
    (hg : Evaluates (map (Int.castRingHom ℂ) G) g)
    (hfg : ∀ q : ℂ, ‖q‖ < 1 → f q = g q) : F = G := by
  have hz : UpperHalfPlane.cuspFunction 1 (0 : UpperHalfPlane → ℂ) = 0 := by
    simp [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_zero]
  have han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1
      (0 : UpperHalfPlane → ℂ)) 0 := hz ▸ analyticAt_const
  ext n
  have h := UpperHalfPlane.qExpansion_coeff_unique
    (ContinuousMap.const UpperHalfPlane (0 : ℂ)) one_pos han
    (c := fun m ↦ ((coeff m F : ℤ) : ℂ) - ((coeff m G : ℤ) : ℂ)) (fun τ ↦ by
      have he := hfg _ (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)
      simpa [coeff_map, Int.coe_castRingHom, smul_eq_mul, sub_mul, he] using
        (hf τ).sub (hg τ)) n
  simpa [UpperHalfPlane.qExpansion_zero, sub_eq_zero] using h

private theorem euler_nonzero {q : ℂ} (hq : ‖q‖ < 1) : eulerFunction q ≠ 0 := by
  rw [eulerFunction_eq_tprod hq]
  simp_rw [sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n he
    have hp : q ^ (n + 1) = 1 := by linear_combination -he
    have ht := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
    rw [← norm_pow, hp, norm_one] at ht
    exact lt_irrefl _ ht
  · simpa [pow_succ, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right ‖q‖

private theorem product_dissection_cleared :
    (qEulerProduct 1 * qEulerProduct 2 + X * (qEulerProduct 9 * qEulerProduct 18)) *
        (qEulerProduct 3 * qEulerProduct 18 ^ 2 * qEulerProduct 6 * qEulerProduct 9 ^ 2) =
      qEulerProduct 6 ^ 2 * qEulerProduct 9 ^ 6 -
        2 * X ^ 2 * (qEulerProduct 3 ^ 2 * qEulerProduct 18 ^ 6) := by
  let φ := map (Int.castRingHom ℂ)
  have h1 := evaluates_euler 1 (by decide)
  have h2 := evaluates_euler 2 (by decide)
  have h3 := evaluates_euler 3 (by decide)
  have h6 := evaluates_euler 6 (by decide)
  have h9 := evaluates_euler 9 (by decide)
  have h18 := evaluates_euler 18 (by decide)
  have hadd : Evaluates (φ (qEulerProduct 1 * qEulerProduct 2 +
      X * (qEulerProduct 9 * qEulerProduct 18)))
      (fun q ↦ eulerFunction q * eulerFunction (q ^ 2) +
        q * (eulerFunction (q ^ 9) * eulerFunction (q ^ 18))) := by
    intro τ
    simpa [φ, pow_one, add_mul] using
      ((h1.mul h2) τ).add ((evaluates_X.mul (h9.mul h18)) τ)
  have hd := ((h3.mul (h18.pow 2)).mul h6).mul (h9.pow 2)
  have ha := (h6.pow 2).mul (h9.pow 6)
  have hb := ((evaluates_C 2).mul (evaluates_X.pow 2)).mul
    ((h3.pow 2).mul (h18.pow 6))
  apply eq_of_evaluates (by simpa [φ] using hadd.mul hd)
    (by simpa [φ, map_ofNat] using ha.sub hb)
  intro q hq
  have h := qPochhammer_three_dissection_product_one_two q hq
  have hp (k : ℕ) (hk : k ≠ 0) :
      QPochhammer.qPochhammerInfRaw (q ^ k) (q ^ k) = eulerFunction (q ^ k) := by
    rw [QPochhammer.qPochhammerInfRaw_eq_tprod,
      eulerFunction_eq_tprod (by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hq hk)]
    congr 1
    funext m
    rw [← pow_succ']
  have hn (k : ℕ) (hk : k ≠ 0) : eulerFunction (q ^ k) ≠ 0 := by
    apply euler_nonzero
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hk
  have hp1 : QPochhammer.qPochhammerInfRaw q q = eulerFunction q := by
    simpa only [pow_one] using hp 1 (by decide)
  rw [hp1, hp 2 (by decide), hp 3 (by decide),
    hp 6 (by decide), hp 9 (by decide), hp 18 (by decide)] at h
  field_simp [hn 3 (by decide), hn 6 (by decide), hn 9 (by decide), hn 18 (by decide)] at h
  linear_combination h

private theorem product_dissection : ∃ A B : ℤ⟦X⟧,
    qEulerProduct 1 * qEulerProduct 2 = expand 3 (by decide) A -
      X * expand 9 (by decide) (qEulerProduct 1 * qEulerProduct 2) -
      2 * X ^ 2 * expand 3 (by decide) B := by
  let d := qEulerProduct 1 * qEulerProduct 6 ^ 2 * qEulerProduct 2 * qEulerProduct 3 ^ 2
  let u := invOfUnit d 1
  have hd : constantCoeff d = 1 := by
    simp [d, constantCoeff_qEulerProduct]
  have hu : expand 3 (by decide) d * expand 3 (by decide) u = 1 := by
    rw [← map_mul, mul_invOfUnit d 1 hd, map_one]
  have hclear :
      (qEulerProduct 1 * qEulerProduct 2 +
        X * expand 9 (by decide) (qEulerProduct 1 * qEulerProduct 2)) *
          expand 3 (by decide) d =
        expand 3 (by decide) (qEulerProduct 2 ^ 2 * qEulerProduct 3 ^ 6) -
          2 * X ^ 2 * expand 3 (by decide) (qEulerProduct 1 ^ 2 * qEulerProduct 6 ^ 6) := by
    simpa [d, expand_qEulerProduct] using product_dissection_cleared
  refine ⟨qEulerProduct 2 ^ 2 * qEulerProduct 3 ^ 6 * u,
    qEulerProduct 1 ^ 2 * qEulerProduct 6 ^ 6 * u, ?_⟩
  have h := congrArg (· * expand 3 (by decide) u) hclear
  rw [mul_assoc, hu, mul_one] at h
  simp only [sub_mul, map_mul] at h
  simp only [map_mul]
  linear_combination h

private theorem product_coeff_residue_one (n : ℕ) :
    coeff (3 * n + 1) (qEulerProduct 1 * qEulerProduct 2) =
      -coeff (3 * n) (expand 9 (by decide) (qEulerProduct 1 * qEulerProduct 2)) := by
  obtain ⟨A, B, h⟩ := product_dissection
  conv_lhs => rw [h]
  rw [map_sub, map_sub, coeff_expand_of_not_dvd _ _ _ (by omega : ¬ 3 ∣ 3 * n + 1)]
  have hx (F : ℤ⟦X⟧) : coeff (3 * n + 1) (X * F) = coeff (3 * n) F := by
    simpa only [pow_one] using coeff_X_pow_mul F 1 (3 * n)
  rw [hx]
  have hb : coeff (3 * n + 1) (X ^ 2 * expand 3 (by decide) B) = 0 := by
    rcases n with _ | n
    · rw [pow_two, mul_assoc, coeff_succ_X_mul]
      simp
    · rw [show 3 * (n + 1) + 1 = (3 * n + 2) + 2 by omega, coeff_X_pow_mul,
        coeff_expand_of_not_dvd _ _ _ (by omega : ¬ 3 ∣ 3 * n + 2)]
  rw [mul_assoc, coeff_ofNat_mul, hb]
  ring

private theorem product_coeff_nine (n : ℕ) :
    coeff (9 * n + 1) (qEulerProduct 1 * qEulerProduct 2) =
      -coeff n (qEulerProduct 1 * qEulerProduct 2) := by
  have h := product_coeff_residue_one (3 * n)
  simpa only [← mul_assoc, show 3 * 3 = 9 by decide, coeff_expand_mul] using h

private theorem product_coeff_nine_four_seven (n j : ℕ) (hj : j = 1 ∨ j = 2) :
    coeff (9 * n + 1 + 3 * j) (qEulerProduct 1 * qEulerProduct 2) = 0 := by
  have h := product_coeff_residue_one (3 * n + j)
  rw [coeff_expand_of_not_dvd _ _ _ (by rcases hj with rfl | rfl <;> omega)] at h
  simpa only [mul_add, ← mul_assoc, show 3 * 3 = 9 by decide,
    add_assoc, add_comm (3 * j) 1, neg_zero] using h

private theorem product_coeff_progression (r n j : ℕ) (hj : j = 1 ∨ j = 2) :
    coeff (9 ^ (r + 1) * n + ∑ i ∈ Finset.range (r + 1), 9 ^ i +
      3 * j * 9 ^ r) (qEulerProduct 1 * qEulerProduct 2) = 0 := by
  induction r with
  | zero => simpa [mul_comm 3 j] using product_coeff_nine_four_seven n j hj
  | succ r ih =>
    have hsum : (∑ i ∈ Finset.range (r + 2), 9 ^ i) =
        9 * (∑ i ∈ Finset.range (r + 1), 9 ^ i) + 1 := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp [pow_succ', add_comm]
    rw [hsum]
    have he : 9 ^ (r + 1 + 1) * n +
        (9 * (∑ i ∈ Finset.range (r + 1), 9 ^ i) + 1) + 3 * j * 9 ^ (r + 1) =
        9 * (9 ^ (r + 1) * n + ∑ i ∈ Finset.range (r + 1), 9 ^ i +
          3 * j * 9 ^ r) + 1 := by
      simp only [pow_succ]
      ring
    rw [he, product_coeff_nine, ih, neg_zero]

private theorem factor_mod_four (x : (ZMod 4)⟦X⟧) :
    (1 - x) ^ 3 * (1 + x) ^ 3 = (1 - x) ^ 4 * (1 - x ^ 2) := by
  have h4 : (4 : (ZMod 4)⟦X⟧) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (C (R := ZMod 4)) (by decide : (4 : ZMod 4) = 0)
  linear_combination (x * (1 - x) ^ 2 * (1 - x ^ 2)) * h4

open scoped PowerSeries.WithPiTopology in
private theorem euler_one_hasProd_mod_four :
    HasProd (fun i : ℕ ↦ (1 : (ZMod 4)⟦X⟧) - X ^ (i + 1))
      (map (Int.castRingHom (ZMod 4)) (qEulerProduct 1)) := by
  let φ := map (Int.castRingHom (ZMod 4))
  have hc : Continuous (φ : ℤ⟦X⟧ → (ZMod 4)⟦X⟧) :=
    continuous_pi fun n ↦ (continuous_of_discreteTopology
      (f := fun z : ℤ ↦ (z : ZMod 4))).comp (continuous_apply n)
  have he := (WithPiTopology.hasProd_one_sub_X_pow ℤ).map φ hc
  rw [← qEulerProduct_one] at he
  simpa only [Function.comp_def, map_sub, map_one, map_pow, map_X, φ] using he

open scoped PowerSeries.WithPiTopology in
private theorem two_regular_hasProd_mod_four :
    HasProd (fun i : ℕ ↦ (1 : (ZMod 4)⟦X⟧) + X ^ (i + 1))
      (lRegularPartitionSeries (ZMod 4) 2) := by
  have hs : lRegularPartitionSeries (ZMod 4) 2 =
      mk fun n ↦ ((Nat.Partition.countRestricted n 2).card : ZMod 4) := by
    ext n
    rw [coeff_lRegularPartitionSeries, coeff_mk]
    congr 1
    rw [lRegularPartitionCount.eq_def]
    simpa only [Nat.Partition.restricted] using
      Nat.Partition.card_restricted_eq_card_countRestricted n (by decide : 0 < 2)
  rw [hs]
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, mul_one,
    pow_zero, pow_one] using
    Nat.Partition.hasProd_powerSeriesMk_card_countRestricted (ZMod 4) (m := 2) (by decide)

open scoped PowerSeries.WithPiTopology in
private theorem continuous_expand_two_mod_four :
    Continuous (expand 2 (by decide) : (ZMod 4)⟦X⟧ → (ZMod 4)⟦X⟧) := by
  rw [continuous_iff_continuousAt]
  intro F
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  by_cases hn : 2 ∣ n
  · simpa [coeff_expand, hn] using
      (WithPiTopology.continuous_coeff (ZMod 4) (n / 2)).tendsto F
  · simp [coeff_expand, hn]

open scoped PowerSeries.WithPiTopology in
private theorem euler_two_hasProd_mod_four :
    HasProd (fun i : ℕ ↦ (1 : (ZMod 4)⟦X⟧) - (X ^ (i + 1)) ^ 2)
      (map (Int.castRingHom (ZMod 4)) (qEulerProduct 2)) := by
  have h2 := euler_one_hasProd_mod_four.map (expand 2 (by decide))
    continuous_expand_two_mod_four
  rw [← map_expand, expand_qEulerProduct 2 1 (by decide) (by decide)] at h2
  simpa only [Function.comp_def, map_sub, map_one, map_pow, expand_X, ← pow_mul,
    Nat.mul_comm 2, Nat.one_mul, Nat.mul_one] using h2

open scoped PowerSeries.WithPiTopology in
private theorem tripartition_series_mod_four :
    lRegularPartitionSeries (ZMod 4) 2 ^ 3 =
      map (Int.castRingHom (ZMod 4)) (qEulerProduct 1 * qEulerProduct 2) := by
  let φ := map (Int.castRingHom (ZMod 4))
  have he := euler_one_hasProd_mod_four
  have hp := two_regular_hasProd_mod_four
  have he3 : HasProd (fun i : ℕ ↦ ((1 : (ZMod 4)⟦X⟧) - X ^ (i + 1)) ^ 3)
      (φ (qEulerProduct 1) ^ 3) := he.pow 3
  have hp3 : HasProd (fun i : ℕ ↦ ((1 : (ZMod 4)⟦X⟧) + X ^ (i + 1)) ^ 3)
      (lRegularPartitionSeries (ZMod 4) 2 ^ 3) := hp.pow 3
  have hprod := he3.mul hp3
  simp only [factor_mod_four] at hprod
  have h := hprod.unique ((he.pow 4).mul euler_two_hasProd_mod_four)
  have hunit : IsUnit (φ (qEulerProduct 1) ^ 3) := by
    apply IsUnit.pow
    apply IsUnit.map φ
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qEulerProduct (by decide)]
    exact isUnit_one
  apply hunit.mul_left_cancel
  simpa only [φ, map_mul, pow_succ, mul_assoc] using h

private theorem count_mod_four (n : ℕ) :
    (regularTripartitionCount 2 n : ℤ) ≡
      coeff n (qEulerProduct 1 * qEulerProduct 2) [ZMOD 4] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
  have h := congrArg (coeff n) tripartition_series_mod_four
  rw [coeff_lRegularPartitionSeries_pow, coeff_map] at h
  simpa only [Int.cast_natCast, Int.coe_castRingHom,
    regularTripartitionCount_eq_tripleRegularPartitionCount, tripleRegularPartitionCount] using h

private theorem count_progression (r n j : ℕ) (hj : j = 1 ∨ j = 2) :
    12 ∣ regularTripartitionCount 2
      (9 ^ (r + 1) * n + ∑ i ∈ Finset.range (r + 1), 9 ^ i + 3 * j * 9 ^ r) := by
  let k := 9 ^ (r + 1) * n + ∑ i ∈ Finset.range (r + 1), 9 ^ i + 3 * j * 9 ^ r
  have hfour : 4 ∣ regularTripartitionCount 2 k := by
    have h := Int.modEq_iff_dvd.mp (count_mod_four k)
    rw [product_coeff_progression r n j hj] at h
    omega
  have hsum : (∑ i ∈ Finset.range (r + 1), 9 ^ i) =
      9 * (∑ i ∈ Finset.range r, 9 ^ i) + 1 := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ', add_comm]
  have hk : k = 3 * (3 * 9 ^ r * n +
      3 * (∑ i ∈ Finset.range r, 9 ^ i) + j * 9 ^ r) + 1 := by
    dsimp [k]
    rw [hsum, pow_succ]
    ring
  have hthree : 3 ∣ regularTripartitionCount 2 k := by
    rw [hk]
    exact (regularTripartitionCount_two_mod_three_six _).1
  exact (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd hthree hfour

private theorem count_three_progression (r n j : ℕ) (hj : j = 1 ∨ j = 2) :
    12 ∣ regularTripartitionCount 2
      (3 ^ (2 * r + 2) * n + ∑ i ∈ Finset.range (r + 1), 3 ^ (2 * i) +
        j * 3 ^ (2 * r + 1)) := by
  have h := count_progression r n j hj
  have hp (i : ℕ) : 9 ^ i = 3 ^ (2 * i) := by
    rw [show 9 = 3 ^ 2 by decide, pow_mul]
  simp only [hp, Nat.mul_add, Nat.mul_one] at h
  have he : 3 ^ (2 * r + 2) * n + ∑ i ∈ Finset.range (r + 1), 3 ^ (2 * i) +
      j * 3 ^ (2 * r + 1) =
      3 ^ (2 * r + 2) * n + ∑ i ∈ Finset.range (r + 1), 3 ^ (2 * i) +
        3 * j * 3 ^ (2 * r) := by
    rw [pow_succ]
    ring
  rw [he]
  exact h

/-- **Mod 12 congruences for 2-regular tripartitions.** Let $T_2(n)$ be the number of 2-regular
tripartitions of $n$. For all natural numbers $\alpha$ and $n$, put
$A_\alpha = \sum_{i=0}^{2\alpha+1} 3^{2i}$ and $B_\alpha = \sum_{i=0}^{2\alpha} 3^{2i}$. Then $12$
divides each of $T_2(3^{4\alpha+4} n + A_\alpha + 3^{4\alpha+3})$,
$T_2(3^{4\alpha+4} n + A_\alpha + 2 \cdot 3^{4\alpha+3})$,
$T_2(3^{4\alpha+2} n + B_\alpha + 3^{4\alpha+1})$ and
$T_2(3^{4\alpha+2} n + B_\alpha + 2 \cdot 3^{4\alpha+1})$.

Source: Mohammed L. Nadji and Moussa Ahmia, *Congruences for l-Regular Tripartitions for
l in {2,3}*, INTEGERS 24 (2024), Article A86, Theorem 3, eqs. (31)–(34)
(`integers-2024-A86-thm-3`). -/
public theorem regularTripartitionCount_two_mod_twelve (α n : ℕ) :
    12 ∣ regularTripartitionCount 2
        (3 ^ (4 * α + 4) * n + ∑ i ∈ Finset.range (2 * α + 2), 3 ^ (2 * i) +
          3 ^ (4 * α + 3)) ∧
      12 ∣ regularTripartitionCount 2
        (3 ^ (4 * α + 4) * n + ∑ i ∈ Finset.range (2 * α + 2), 3 ^ (2 * i) +
          2 * 3 ^ (4 * α + 3)) ∧
      12 ∣ regularTripartitionCount 2
        (3 ^ (4 * α + 2) * n + ∑ i ∈ Finset.range (2 * α + 1), 3 ^ (2 * i) +
          3 ^ (4 * α + 1)) ∧
      12 ∣ regularTripartitionCount 2
        (3 ^ (4 * α + 2) * n + ∑ i ∈ Finset.range (2 * α + 1), 3 ^ (2 * i) +
          2 * 3 ^ (4 * α + 1))
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc] using
      count_three_progression (2 * α + 1) n 1 (Or.inl rfl)
  · simpa [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc] using
      count_three_progression (2 * α + 1) n 2 (Or.inr rfl)
  · simpa [← Nat.mul_assoc] using
      count_three_progression (2 * α) n 1 (Or.inl rfl)
  · simpa [← Nat.mul_assoc] using
      count_three_progression (2 * α) n 2 (Or.inr rfl)

end

end MetaMathlibExt
