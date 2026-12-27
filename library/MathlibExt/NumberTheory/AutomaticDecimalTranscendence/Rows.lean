/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.Automatic
public import MathlibExt.NumberTheory.AutomaticDecimalTranscendence.Criterion
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Rational rows from the finite kernel of a digit sequence

Use one ordinary power series per kernel sequence and include the constant series `1`.
Grouping the values by residue classes gives rational rows at `10^(-p^n)`, with a common
power of ten clearing the denominators. Multiple residues can select the same kernel element.
-/

open MetaMathlibExt Submodule Finset Filter
open scoped RatFunc LaurentSeries Polynomial PowerSeries Topology

namespace AutomaticDecimalTranscendence

private theorem split_series (p : ℕ) [NeZero p] (a : ℕ → ℚ) :
    PowerSeries.mk a = ∑ r : Fin p, PowerSeries.X ^ r.val *
      PowerSeries.expand p (NeZero.ne p) (PowerSeries.mk fun n => a (p * n + r.val)) := by
  ext n
  let r : Fin p := ⟨n % p, Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne p))⟩
  have hn : p * (n / p) + r.val = n := Nat.div_add_mod n p
  rw [PowerSeries.coeff_mk, map_sum, sum_eq_single_of_mem r (mem_univ _)]
  · conv_rhs => arg 1; rw [← hn]
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk, hn]
  · intro s _ hs
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with h
    · apply PowerSeries.coeff_expand_of_not_dvd
      rintro ⟨k, hk⟩
      have he : n = p * k + s.val := by omega
      apply hs
      apply Fin.ext
      change s.val = n % p
      rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
    · rfl

private noncomputable def family {p : ℕ} {a : ℕ → ℚ} : Option (kKernel p a) → ℚ⟦X⟧
  | none => 1
  | some b => PowerSeries.mk b.val

private theorem kernel_span (p : ℕ) [NeZero p] (a : ℕ → ℚ) (i : Option (kKernel p a)) :
    (family i : ℚ⸨X⸩) ∈ span ℚ⟮X⟯ (Set.range fun j : Option (kKernel p a) =>
      LaurentSeries.expand ℚ p (family j)) := by
  let V := span ℚ⟮X⟯ (Set.range fun j : Option (kKernel p a) => LaurentSeries.expand ℚ p (family j))
  have hm (j : Option (kKernel p a)) : LaurentSeries.expand ℚ p (family j) ∈ V :=
    subset_span ⟨j, rfl⟩
  cases i with
  | none =>
    change (HahnSeries.ofPowerSeries ℤ ℚ) 1 ∈ V
    rw [map_one]
    simpa only [family, map_one] using hm none
  | some b =>
    rw [family, split_series p b.val, map_sum]
    apply V.sum_mem
    intro r _
    let c : kKernel p a := ⟨_, chr_kernel_lam_mem b.property r.isLt⟩
    have h := V.smul_mem (RatFunc.X ^ r.val) (hm (some c))
    rw [Algebra.smul_def, map_pow, RatFunc.coe_X, expand_coe] at h
    rw [map_mul, map_pow, HahnSeries.ofPowerSeries_X]
    exact h

private theorem digit_summable (a : ℕ → ℚ) (ha : ∀ k, |(a k : ℝ)| ≤ 1)
    (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1 / 2) :
    Summable (fun k => (a k : ℝ) * x ^ k) := by
  have hs := summable_geometric_of_lt_one hx.1 (hx.2.trans_lt (by norm_num))
  apply Summable.of_norm_bounded hs
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx.1 k)]
  exact mul_le_of_le_one_left (pow_nonneg hx.1 _) (ha k)

private theorem kernel_summable (p : ℕ) (a : ℕ → ℚ) (ha : ∀ k, |(a k : ℝ)| ≤ 1)
    (i : Option (kKernel p a)) (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1 / 2) :
    Summable (terms (family i) x) := by
  cases i with
  | none =>
    apply (hasSum_single 0 (f := terms (family (p := p) (a := a) none) x) ?_).summable
    intro i hi
    simp [terms, family, PowerSeries.coeff_one, hi]
  | some b =>
    have h (k : ℕ) : |(b.val k : ℝ)| ≤ 1 := by
      obtain ⟨e, r, _, he⟩ := b.property
      rw [he]
      exact ha _
    have he : terms (family (some b)) x = fun k => (b.val k : ℝ) * x ^ k := by
      funext k
      rw [terms, family, PowerSeries.coeff_mk]
      rfl
    rw [he]
    exact digit_summable b.val h x hx

private theorem split_sum (a : ℕ → ℚ) (ha : ∀ k, |(a k : ℝ)| ≤ 1) (q : ℕ) [NeZero q] :
    (∑ r : Fin q, ((10 : ℝ)⁻¹ ^ r.val) *
      ∑' k, (a (q * k + r.val) : ℝ) * ((10 : ℝ)⁻¹ ^ q) ^ k) =
        ∑' k, (a k : ℝ) * (10 : ℝ)⁻¹ ^ k := by
  let f := fun k => (a k : ℝ) * (10 : ℝ)⁻¹ ^ k
  let e := (Equiv.prodComm (Fin q) ℕ).trans (Nat.divModEquiv q).symm
  have hs : Summable (f ∘ e) := e.summable_iff.mpr (digit_summable a ha _ (by norm_num))
  rw [← e.tsum_eq f]
  change _ = ∑' r, (f ∘ e) r
  rw [hs.tsum_prod, tsum_fintype]
  apply sum_congr rfl
  intro r _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  change _ = (a (k * q + r.val) : ℝ) * (10 : ℝ)⁻¹ ^ (k * q + r.val)
  rw [Nat.mul_comm k q, pow_add, pow_mul]
  ring

private theorem row_bound (q : ℕ) (s : Fin q → Prop) [DecidablePred s] :
    |((∑ r : Fin q, if s r then (10 : ℚ)⁻¹ ^ r.val else 0 : ℚ) : ℝ)| ≤ 2 ∧
    IsIntegral ℤ (((10 ^ q : ℕ) : ℚ) * ∑ r : Fin q, if s r then (10 : ℚ)⁻¹ ^ r.val else 0) := by
  constructor
  · rw [Rat.cast_sum]
    have hs := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 10⁻¹) (by norm_num)
    calc
      _ ≤ ∑ r : Fin q, (10 : ℝ)⁻¹ ^ r.val := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
        split <;> push_cast <;> simp [abs_pow]
      _ = ∑ i ∈ range q, (10 : ℝ)⁻¹ ^ i := Fin.sum_univ_eq_sum_range _ _
      _ ≤ ∑' i, (10 : ℝ)⁻¹ ^ i := hs.sum_le_tsum _ (fun _ _ => by positivity)
      _ ≤ 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  · rw [Finset.mul_sum]
    refine IsIntegral.sum _ fun r _ => ?_
    split
    · rw [Nat.cast_pow, Nat.cast_ofNat, inv_pow,
        ← pow_sub₀ _ (by norm_num : (10 : ℚ) ≠ 0) r.isLt.le]
      simpa using (isIntegral_natCast (R := ℤ) (B := ℚ) 10).pow (q - r.val)
    · rw [mul_zero]
      exact isIntegral_zero

private theorem row_pairing {ι : Type} [Fintype ι] [DecidableEq ι] (q : ℕ)
    (u : Fin q → ι) (g : ι → ℝ) :
    (∑ i, ((∑ r : Fin q, if u r = i then (10 : ℚ)⁻¹ ^ r.val else 0 : ℚ) : ℝ) * g i) =
      ∑ r : Fin q, (10 : ℝ)⁻¹ ^ r.val * g (u r) := by
  simp_rw [Rat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single_of_mem (u r) (mem_univ _)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]

/-- For `p ≥ 2`, if a rational-valued sequence bounded in absolute value by one has finite
`p`-kernel, and its sum weighted by `10⁻ᵏ` starting at `k = 0` is irrational, that sum is
transcendental over `ℚ`. -/
public theorem automatic_decimal (p : ℕ) (a : ℕ → ℚ) (ha : ∀ k, |(a k : ℝ)| ≤ 1)
    (h : IsKAutomatic p a)
    (hn : ∀ q : ℚ, (∑' k, (a k : ℝ) * (10 : ℝ)⁻¹ ^ k) ≠ q) :
    Transcendental ℚ (∑' k, (a k : ℝ) * (10 : ℝ)⁻¹ ^ k) := by
  classical
  obtain ⟨hp, hf⟩ := h
  have : NeZero p := ⟨by omega⟩
  let _ := Fintype.ofFinite (kKernel p a)
  let z := fun n : ℕ => (10 : ℚ)⁻¹ ^ (p ^ n)
  let D := fun n : ℕ => (10 : ℕ) ^ (p ^ n)
  let u (n : ℕ) (r : Fin (p ^ n)) : Option (kKernel p a) :=
    some ⟨fun k => a (p ^ n * k + r.val), n, r.val, r.isLt, rfl⟩
  let Y := fun i n => ∑ r : Fin (p ^ n), if u n r = i then (10 : ℚ)⁻¹ ^ r.val else 0
  let g := fun (i : Option (kKernel p a)) n => ∑' k, terms (family i) (z n) k
  have hz (n : ℕ) : 0 < (z n : ℝ) ∧ (z n : ℝ) ≤ 1 / 2 := by
    simp only [z, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
    refine ⟨by positivity, ?_⟩
    exact (pow_le_of_le_one (by norm_num) (by norm_num) (pow_ne_zero n (NeZero.ne p))).trans
      (by norm_num)
  have he : Function.Injective z :=
    (pow_right_strictAnti₀ (by norm_num : (0 : ℚ) < 10⁻¹) (by norm_num)).injective.comp
      (pow_right_strictMono₀ (show 1 < p from hp)).injective
  have ht : Tendsto (fun n => (z n : ℝ)) atTop (𝓝 0) := by
    simp only [z, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 10⁻¹)
      (by norm_num)).comp (tendsto_pow_atTop_atTop_of_one_lt (show 1 < p from hp))
  have hy (i : Option (kKernel p a)) (n : ℕ) := row_bound (p ^ n) (fun r => u n r = i)
  refine transcendental_of_rows p hp family (kernel_span p a) none rfl
    (fun i => kernel_summable p a ha i _ (by norm_num)) z he hz ht Y
    (fun i n => (hy i n).1) D ?_ (fun i n => (hy i n).2) g ?_ _ ?_ hn
  · intro n
    simp only [D, z, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  · exact fun i n => (kernel_summable p a ha i _ ⟨(hz n).1.le, (hz n).2⟩).hasSum
  · intro n
    refine (row_pairing (p ^ n) (u n) (fun i => g i n)).trans ?_
    have hcast (r : ℚ) : algebraMap ℚ ℝ r = (r : ℝ) := rfl
    simpa only [g, terms, u, family, PowerSeries.coeff_mk, z, Rat.cast_pow, Rat.cast_inv,
      Rat.cast_ofNat, hcast] using split_sum a ha (p ^ n)

end AutomaticDecimalTranscendence
