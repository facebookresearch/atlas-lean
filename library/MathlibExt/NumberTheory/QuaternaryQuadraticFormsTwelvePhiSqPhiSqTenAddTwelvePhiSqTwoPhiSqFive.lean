/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.PhiSqMulPhiSqTenEisenstein
public import MathlibExt.NumberTheory.QuaternaryQuadraticFormsPhiSqTwoMulPhiSqFiveEisenstein
import MathlibExt.NumberTheory.SumSquares.JacobiFourSquares
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanSummability
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection

/-!
# A theta identity for two quaternary forms

We prove `MetaMathlibExt.twelve_phi_sq_phi_sq_ten_add_twelve_phi_sq_two_phi_sq_five`
by combining the two Eisenstein formulas with Jacobi's four-square formula.
-/

open scoped ArithmeticFunction.sigma BigOperators

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" x:max => QPochhammer.qPochhammerInfRaw x x
local notation "φ" x:max => ramanujanThetaRaw x x
local notation "𝐏" x:max =>
  (1 - 24 * tsum fun m : ℕ => ((m + 1 : ℕ) : ℂ) * x ^ (m + 1) / (1 - x ^ (m + 1)))

section Helpers

private def squaredNorm (x : Fin 4 → ℤ) : ℕ := ∑ i, (x i * x i).toNat

private lemma squaredNorm_cast (x : Fin 4 → ℤ) :
    (squaredNorm x : ℤ) = dotProduct x x := by
  simp [squaredNorm, dotProduct, Int.toNat_of_nonneg (mul_self_nonneg _)]

private def tupleEquiv : (Fin 4 → ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) where
  toFun x := ((x 0, x 1), (x 2, x 3))
  invFun x := ![x.1.1, x.1.2, x.2.1, x.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by rfl

private lemma phi_four_series (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (SumSquares.representationNumber 4 n : ℂ) * q ^ n) ((φ q) ^ 4) := by
  let f := ramanujanThetaTerm q q
  have hn : Summable (fun n => ‖f n‖) :=
    ramanujanTheta_summable q q (by simpa only [← sq] using f1_mul_f3_two_dissection.norm_pow_lt_one hq two_ne_zero)
  have hfn : HasSum f (φ q) := hn.of_norm.hasSum
  have hreal : Summable (fun n => ‖(‖f n‖ : ℝ)‖) := by
    simpa only [norm_norm] using hn
  have hpn : Summable (fun x : ℤ × ℤ => ‖f x.1 * f x.2‖) := by
    simpa only [norm_mul] using summable_mul_of_summable_norm hreal hreal
  have hp := hfn.mul hfn hpn.of_norm
  have hppn := summable_mul_of_summable_norm hpn hpn
  have hpp := hp.mul hp hppn
  have ht : HasSum (fun x : Fin 4 → ℤ => q ^ squaredNorm x) ((φ q) ^ 4) := by
    have he := tupleEquiv.hasSum_iff.mpr hpp
    convert he using 1
    · funext x
      simp only [Function.comp_apply, tupleEquiv, f, phi_sq_mul_phi_sq_ten_eisenstein.square_term, squaredNorm,
        Fin.sum_univ_four, pow_add]
      change _ = q ^ (x 0 * x 0).toNat * q ^ (x 1 * x 1).toNat *
        (q ^ (x 2 * x 2).toNat * q ^ (x 3 * x 3).toNat)
      ring
    · ring
  have hf := ht.tsum_fiberwise squaredNorm
  convert hf using 1
  funext n
  have hs : squaredNorm ⁻¹' {n} = SumSquares.solutions 4 n := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SumSquares.mem_solutions]
    exact ⟨fun h => by rw [← squaredNorm_cast, h], fun h => by
      exact_mod_cast (squaredNorm_cast x).trans h⟩
  rw [hs]
  have he : (∑' x : SumSquares.solutions 4 n, q ^ squaredNorm x.1) =
      ∑' _x : SumSquares.solutions 4 n, q ^ n := by
    apply tsum_congr
    intro x
    congr 1
    exact_mod_cast (squaredNorm_cast x.1).trans x.2
  rw [he, tsum_const]
  simp only [SumSquares.representationNumber, SumSquares.solutions, Set.ncard_ofPred,
    nsmul_eq_mul]
  rfl

private lemma sigma_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (σ 1 n : ℂ) * q ^ n) := by
  apply Summable.of_norm_bounded
    (summable_pow_mul_geometric_of_norm_lt_one 2 (by simpa using hq : ‖(‖q‖ : ℝ)‖ < 1))
  intro n
  simp only [norm_mul, norm_pow, Complex.norm_natCast]
  have h : (σ 1 n : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 1 n
  exact mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg _) _)

private lemma eisenstein_sigma (q : ℂ) (hq : ‖q‖ < 1) :
    𝐏 q = 1 - 24 * ∑' n : ℕ, (σ 1 n : ℂ) * q ^ n := by
  have h := tsum_pow_div_one_sub_eq_tsum_sigma hq 1
  have hs : Summable (fun n : ℕ => (n : ℂ) * q ^ n / (1 - q ^ n)) := by
    simpa only [pow_one] using summable_norm_pow_mul_geometric_div_one_sub 1 hq
  have h₁ := tsum_zero_pnat_eq_tsum_nat hs
  have h₂ := tsum_zero_pnat_eq_tsum_nat (sigma_summable q hq)
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, pow_one,
    ArithmeticFunction.map_zero] at h₁ h₂ h
  rw [← h₂, ← h, h₁, hs.tsum_eq_zero_add]
  simp

private lemma four_divisor_sum (n : ℕ) :
    (∑ d ∈ n.divisors with 4 ∣ d, d) =
      if 4 ∣ n then 4 * σ 1 (n / 4) else 0 := by
  classical
  by_cases hn : 4 ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by decide),
      ArithmeticFunction.sigma_one_apply, Finset.mul_sum]
    by_cases hm : m = 0
    · simp [hm]
    · apply Finset.sum_bij (fun d _ => d / 4)
      · intro d hd
        obtain ⟨hd, h4⟩ := Finset.mem_filter.mp hd
        obtain ⟨k, rfl⟩ := h4
        rw [Nat.mul_div_cancel_left k (by decide : 0 < 4)]
        exact Nat.mem_divisors.mpr
          ⟨Nat.dvd_of_mul_dvd_mul_left (by decide) (Nat.mem_divisors.mp hd).1,
          hm⟩
      · intro a ha b hb he
        have h4a := (Finset.mem_filter.mp ha).2
        have h4b := (Finset.mem_filter.mp hb).2
        omega
      · intro k hk
        refine ⟨4 * k, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hk).1, by omega⟩,
          dvd_mul_right _ _⟩, ?_⟩
        exact Nat.mul_div_cancel_left _ (by decide)
      · intro d hd
        exact (Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2).symm
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro d hd
    exact False.elim (hn ((Finset.mem_filter.mp hd).2.trans
      (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1))

private lemma four_count (n : ℕ) (hn : n ≠ 0) :
    (SumSquares.representationNumber 4 n : ℂ) =
      8 * (σ 1 n : ℂ) - 32 * (if 4 ∣ n then (σ 1 (n / 4) : ℂ) else 0) := by
  have hc := SumSquares.representationNumber_four n (Nat.pos_of_ne_zero hn)
  have hs := Finset.sum_filter_add_sum_filter_not n.divisors (fun d => 4 ∣ d) (fun d => d)
  rw [← ArithmeticFunction.sigma_one_apply, four_divisor_sum] at hs
  by_cases h4 : 4 ∣ n
  · rw [ite_eq_left h4] at hs ⊢
    have h := congrArg (fun n : ℕ => (n : ℂ)) hs
    have h' := congrArg (fun n : ℕ => (n : ℂ)) hc
    push_cast at h h'
    linear_combination h' + 8 * h
  · rw [ite_eq_right h4] at hs ⊢
    have h := congrArg (fun n : ℕ => (n : ℂ)) hs
    have h' := congrArg (fun n : ℕ => (n : ℂ)) hc
    push_cast at h h'
    linear_combination h' + 8 * h

private lemma phi_four (q : ℂ) (hq : ‖q‖ < 1) :
    (φ q) ^ 4 = (4 * 𝐏 (q ^ 4) - 𝐏 q) / 3 := by
  let f (n : ℕ) : ℂ := (if 4 ∣ n then (σ 1 (n / 4) : ℂ) else 0) * q ^ n
  have hi : Function.Injective (fun n : ℕ => 4 * n) := by
    intro a b h
    change 4 * a = 4 * b at h
    omega
  have hf : Function.support f ⊆ Set.range (fun n : ℕ => 4 * n) := by
    intro n hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, hm⟩ := h4
      exact ⟨m, hm.symm⟩
    · simp [f, h4] at hn
  have he : (fun n : ℕ => f (4 * n)) = fun n => (σ 1 n : ℂ) * (q ^ 4) ^ n := by
    funext n
    simp only [f, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left n (by decide : 0 < 4),
      pow_mul]
  have hs : Summable f := by
    apply (hi.summable_iff (fun n hn => by
      by_contra hne
      exact hn (hf hne))).mp
    change Summable (fun n => f (4 * n))
    rw [he]
    exact sigma_summable (q ^ 4) (f1_mul_f3_two_dissection.norm_pow_lt_one hq (by decide))
  have ht : ∑' n, f n = ∑' n : ℕ, (σ 1 n : ℂ) * (q ^ 4) ^ n := by
    rw [← hi.tsum_eq hf, he]
  have hc := (phi_four_series q hq).tsum_eq
  have hz : SumSquares.solutions 4 0 = {0} := by
    ext x
    simp only [SumSquares.mem_solutions, Set.mem_singleton_iff]
    constructor
    · intro hx
      funext i
      have h : x i * x i ≤ dotProduct x x :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
      rw [hx] at h
      have he : x i = 0 := by
        change x i * x i ≤ 0 at h
        exact mul_self_eq_zero.mp (le_antisymm h (mul_self_nonneg _))
      exact he
    · rintro rfl
      simp [dotProduct]
  have hzero : SumSquares.representationNumber 4 0 = 1 := by
    simp [SumSquares.representationNumber, hz]
  have hcoeff (n : ℕ) : (SumSquares.representationNumber 4 n : ℂ) * q ^ n =
      (if n = 0 then 1 else 0) + 8 * ((σ 1 n : ℂ) * q ^ n) - 32 * f n := by
    by_cases hn : n = 0
    · simp [hn, hzero, f]
    · rw [four_count n hn]
      simp only [ite_eq_right hn, zero_add, f]
      ring
  have hd : Summable (fun n : ℕ => if n = 0 then (1 : ℂ) else 0) := by
    apply summable_of_hasFiniteSupport
    apply Set.Finite.subset (Set.finite_singleton 0)
    intro n hn
    by_contra hne
    have hn0 : n ≠ 0 := by simpa only [Set.mem_singleton_iff] using hne
    change (if n = 0 then (1 : ℂ) else 0) ≠ 0 at hn
    rw [ite_eq_right hn0] at hn
    exact hn rfl
  simp_rw [hcoeff] at hc
  rw [((hd).add ((sigma_summable q hq).mul_left 8)).tsum_sub
    (hs.mul_left 32), (hd).tsum_add ((sigma_summable q hq).mul_left 8),
    tsum_ite_eq 0 (fun _ => (1 : ℂ)), tsum_mul_left, tsum_mul_left, ht] at hc
  rw [eisenstein_sigma q hq, eisenstein_sigma (q ^ 4) (f1_mul_f3_two_dissection.norm_pow_lt_one hq (by decide))]
  linear_combination -hc

private lemma phi_quartic_combination (q : ℂ) (hq : ‖q‖ < 1) :
    (φ q) ^ 4 + 4 * (φ (q ^ 2)) ^ 4 - (φ (-q)) ^ 4 =
      -(2 / 3) * (𝐏 q - 𝐏 (q ^ 2) + 2 * 𝐏 (q ^ 4) - 8 * 𝐏 (q ^ 8)) := by
  have he := phi_four q hq
  have h₂ := phi_four (q ^ 2) (f1_mul_f3_two_dissection.norm_pow_lt_one hq two_ne_zero)
  have hn := phi_four (-q) (by simpa using hq)
  have hneg := eisenstein_neg q hq
  simp only [(by decide : Even 4).neg_pow] at hn
  norm_num only [← pow_mul, Nat.reduceMul] at he h₂ hn hneg ⊢
  linear_combination he + 4 * h₂ - hn + hneg / 3

end Helpers

/-- **A theta identity for $12\varphi(q)^2\varphi(q^{10})^2 + 12\varphi(q^2)^2\varphi(q^5)^2$.**
Let $q$ be a complex number with $|q| < 1$. Write $\varphi(x) = \sum_{n \in \mathbb{Z}} x^{n^2}$
for Ramanujan's theta function and $f_k = \prod_{m \ge 1} (1 - q^{km})$. Then
$$
12\varphi(q)^2\varphi(q^{10})^2 + 12\varphi(q^2)^2\varphi(q^5)^2 = \varphi(q)^4 + 5\varphi(q^5)^4 +
4\varphi(q^2)^4 + 20\varphi(q^{10})^4 - \varphi(-q)^4 - 5\varphi(-q^5)^4 +
32q f_2^2 f_{10}^2 + 64q^2 f_4^2 f_{20}^2.
$$

Source: K. R. Vasuki and P. Nagendra, *On Certain Quaternary Quadratic Forms*, INTEGERS 25
(2025), Article A24, Lemma 3.2. -/
public theorem twelve_phi_sq_phi_sq_ten_add_twelve_phi_sq_two_phi_sq_five
    (q : ℂ) (hq : ‖q‖ < 1) :
    12 * (φ q) ^ 2 * (φ (q ^ 10)) ^ 2 + 12 * (φ (q ^ 2)) ^ 2 * (φ (q ^ 5)) ^ 2 =
      (φ q) ^ 4 + 5 * (φ (q ^ 5)) ^ 4 + 4 * (φ (q ^ 2)) ^ 4 + 20 * (φ (q ^ 10)) ^ 4
        - (φ (-q)) ^ 4 - 5 * (φ (-q ^ 5)) ^ 4
        + 32 * q * (𝔣 (q ^ 2)) ^ 2 * (𝔣 (q ^ 10)) ^ 2
        + 64 * q ^ 2 * (𝔣 (q ^ 4)) ^ 2 * (𝔣 (q ^ 20)) ^ 2
    := by
  have hA := phi_sq_mul_phi_sq_ten_eisenstein q hq
  have hB := phi_sq_two_mul_phi_sq_five_eisenstein q hq
  have hC := phi_quartic_combination q hq
  have hq5 := f1_mul_f3_two_dissection.norm_pow_lt_one hq (by decide : 5 ≠ 0)
  have hD := phi_quartic_combination (q ^ 5) hq5
  norm_num only [← pow_mul, Nat.reduceMul] at hA hB hC hD ⊢
  linear_combination 12 * hA + 12 * hB - hC - 5 * hD

end

end MetaMathlibExt
