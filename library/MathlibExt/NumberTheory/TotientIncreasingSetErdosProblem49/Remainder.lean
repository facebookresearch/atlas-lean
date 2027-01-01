/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TotientIncreasingSetErdosProblem49.Products
public import MathlibExt.NumberTheory.TotientIncreasingSetErdosProblem49.Cofactors
import MathlibExt.NumberTheory.ArithmeticFunction.DivisorSummatoryBound
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Increasing totient chains with large cofactors
-/

@[expose] public section

open Finset

namespace MathlibExt.NumberTheory.TotientChains

/-- Threshold for the cofactor left after removing the largest prime. -/
def cutoff (D : ℕ) := D ^ 2 * (D ^ 14) ^ (Nat.log 2 D)

private def IsProduct (D a n : ℕ) : Prop :=
  ∃ q p : ℕ, D ^ 14 ≤ q ∧ q ≤ p ∧ n = a * (q * p) ∧
    n.totient = a.totient * ((q - 1) * (p - 1))

private theorem bound_smooth {m n D : ℕ} (hD : 2 ≤ D) (hn : 0 < n) (hm : 0 < m)
    (hd : m ∣ n) (hdiv : n.divisors.card ≤ D) (hsq : ∀ d : ℕ, d ^ 2 ∣ n → d ≤ D)
    (hs : ∀ p ∈ m.primeFactors, p ≤ D ^ 14) : m ≤ cutoff D := by
  obtain ⟨r,d,hr,_,he,hfree⟩ := Nat.sq_mul_squarefree_of_pos hm
  have hrm : r ∣ m := ⟨d ^ 2, by rw [← he, mul_comm]⟩
  have hdd : d ≤ D := hsq d (dvd_trans (show d ^ 2 ∣ m from ⟨r, he.symm⟩) hd)
  have hcard : 2 ^ r.primeFactors.card ≤ D := by
    refine le_trans ?_
      ((card_le_card (Nat.divisors_subset_of_dvd hn.ne' (hrm.trans hd))).trans hdiv)
    rw [Nat.card_divisors hr.ne', ← prod_const]
    apply Finset.prod_le_prod
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hr.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hbound : r ≤ (D ^ 14) ^ Nat.log 2 D := by
    calc r = ∏ p ∈ r.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hfree).symm
      _ ≤ ∏ _p ∈ r.primeFactors, D ^ 14 := Finset.prod_le_prod fun p hp =>
        hs p (Nat.primeFactors_mono hrm hm.ne' hp)
      _ = (D ^ 14) ^ r.primeFactors.card := prod_const _
      _ ≤ (D ^ 14) ^ Nat.log 2 D :=
        pow_le_pow_right₀ (one_le_pow₀ (by omega)) (Nat.le_log_of_pow_le (by decide) hcard)
  rw [← he, cutoff]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hdd _) hbound

private theorem isProduct_of_large {D n : ℕ} (hD : 2 ≤ D) (hn : 0 < n)
    (hm : cutoff D < n / largestPrimeFactor n) (hdiv : n.divisors.card ≤ D)
    (hsq : ∀ d : ℕ, d ^ 2 ∣ n → d ≤ D) : ∃ a ∈ Icc 1 n, IsProduct D a n := by
  let p := largestPrimeFactor n
  let m := n / p
  have hm0 : 0 < m := (Nat.zero_le _).trans_lt hm
  have hD0 : 1 ≤ D := by omega
  have hc : 1 ≤ cutoff D := Nat.mul_pos (one_le_pow₀ hD0) (one_le_pow₀ (one_le_pow₀ hD0))
  have hn2 : 2 ≤ n := (hc.trans_lt hm).trans_le (Nat.div_le_self _ _)
  have he : m * p = n := div_largestPrimeFactor_mul hn2
  have hd : m ∣ n := ⟨p, he.symm⟩
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (largestPrimeFactor_mem hn2)
  have hlarge : ¬ ∀ q ∈ m.primeFactors, q ≤ D ^ 14 :=
    fun h => hm.not_ge (bound_smooth hD hn hm0 hd hdiv hsq h)
  push Not at hlarge
  obtain ⟨q,hqm,hq⟩ := hlarge
  have hqp : q ≤ p := Finset.le_sup (f := id) (Nat.primeFactors_mono hd hn.ne' hqm)
  have hqD : D < q := (show D ≤ D ^ 14 by simpa using
    (pow_le_pow_right₀ hD0 (by decide : 1 ≤ 14))).trans_lt hq
  have hqpr := Nat.prime_of_mem_primeFactors hqm
  obtain ⟨a,ha⟩ := Nat.dvd_of_mem_primeFactors hqm
  have ha' : n = a * (q * p) := by rw [← he, ha]; ring
  have hap : 1 ≤ a := Nat.pos_of_ne_zero (fun h => by simp [h] at ha'; omega)
  have han : a ≤ n := Nat.le_of_dvd hn ⟨_,ha'⟩
  have hmp : p.Coprime m := hp.coprime_iff_not_dvd.mpr fun h => by
    have hpp : p ^ 2 ∣ n := by rw [← he, sq]; exact mul_dvd_mul h dvd_rfl
    have := hsq p hpp; omega
  have haq : q.Coprime a := hqpr.coprime_iff_not_dvd.mpr fun h => by
    have hqq : q ^ 2 ∣ m := by rw [ha, sq]; exact mul_dvd_mul dvd_rfl h
    exact hqD.not_ge (hsq q (hqq.trans hd))
  refine ⟨a, mem_Icc.mpr ⟨hap, han⟩, q, p, hq.le, hqp, ha', ?_⟩
  rw [← he, Nat.totient_mul hmp.symm, Nat.totient_prime hp, ha, Nat.totient_mul haq,
    Nat.totient_prime hqpr]
  ring

private theorem card_square {N D : ℕ} (d : ℕ) (hd : 1 ≤ d) :
    D * ((Icc 1 N).filter fun n => D < d ∧ d ^ 2 ∣ n).card ≤ N / d := by
  by_cases h : D < d
  · have hcard : ((Icc 1 N).filter fun n => D < d ∧ d ^ 2 ∣ n).card ≤ N / d ^ 2 := by
      rw [← show (Icc 1 (N / d ^ 2)).card = N / d ^ 2 by simp]
      apply card_le_card_of_injOn (fun n => n / d ^ 2)
      · intro n hn
        obtain ⟨hn,_,he⟩ := mem_filter.mp hn
        obtain ⟨hn1,hnN⟩ := mem_Icc.mp hn
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 he) (by positivity),
          Nat.div_le_div_right hnN⟩
      · intro n hn n' hn' heq
        change n / d ^ 2 = n' / d ^ 2 at heq
        rw [← Nat.div_mul_cancel (mem_filter.mp hn).2.2,
          ← Nat.div_mul_cancel (mem_filter.mp hn').2.2, heq]
    refine (Nat.mul_le_mul h.le hcard).trans ((Nat.le_div_iff_mul_le hd).mpr ?_)
    calc d * (N / d ^ 2) * d = N / d ^ 2 * d ^ 2 := by ring
      _ ≤ N := Nat.div_mul_le_self _ _
  · simp [h]

private theorem card_products {N D a : ℕ} (hD : 2 ≤ D) (ha : 1 ≤ a) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hmono : StrictMonoOn Nat.totient (A : Set ℕ))
    [DecidablePred (IsProduct D a)] :
    D * (A.filter (IsProduct D a)).card ≤ 14 * (N / a) := by
  apply card_product_chain (a := a) hD _ (hmono.mono (coe_subset.mpr (filter_subset _ _)))
  intro n hn
  obtain ⟨hn,q,p,hq,hqp,he,he'⟩ := mem_filter.mp hn
  refine ⟨q,p,hq,hqp,(Nat.le_div_iff_mul_le ha).mpr ?_,he,he'⟩
  rw [mul_comm, ← he]; exact (mem_Icc.mp (hA hn)).2

/-- For `D ≥ 2`, if `φ` is strictly increasing on `A ⊆ [1, N]` with all cofactors
`n / P⁺(n) > cutoff D`, then `D |A| ≤ 20 N (1 + log N)`. -/
theorem large_cofactors {N D : ℕ} (hD : 2 ≤ D) {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hM : ∀ n ∈ A, cutoff D < n / largestPrimeFactor n)
    (hmono : StrictMonoOn Nat.totient (A : Set ℕ)) :
    (D : ℝ) * A.card ≤ 20 * (N * (1 + Real.log N)) := by
  classical
  let I := Icc 1 N
  let B := I.filter fun n => D < n.divisors.card
  let C := fun d : ℕ => I.filter fun n => D < d ∧ d ^ 2 ∣ n
  let F := fun a : ℕ => A.filter (IsProduct D a)
  have hsub : A ⊆ B ∪ I.biUnion C ∪ I.biUnion F := by
    intro n hn
    have hnI := hA hn
    obtain ⟨hn1,hnN⟩ := mem_Icc.mp hnI
    rw [mem_union, mem_union]
    by_cases hd : D < n.divisors.card
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨hnI,hd⟩))
    by_cases hs : ∀ d : ℕ, d ^ 2 ∣ n → d ≤ D
    · obtain ⟨a,ha,hp⟩ := isProduct_of_large hD hn1 (hM n hn) (not_lt.mp hd) hs
      exact Or.inr (mem_biUnion.mpr ⟨a,Icc_subset_Icc_right hnN ha, mem_filter.mpr ⟨hn,hp⟩⟩)
    push Not at hs
    obtain ⟨d,hdv,hdD⟩ := hs
    have hd2 := (Nat.le_of_dvd hn1 hdv).trans hnN
    exact Or.inl (Or.inr (mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨by omega,by nlinarith⟩,
      mem_filter.mpr ⟨hnI,hdD,hdv⟩⟩))
  have hsum : ∑ n ∈ I, n.divisors.card = ∑ a ∈ I, N / a := by
    unfold I
    rw [show Icc 1 N = Ioc 0 N from Icc_add_one_left_eq_Ioc 0 N]
    simpa only [ArithmeticFunction.sigma_zero_apply] using
      ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div N
  have hB : D * B.card ≤ ∑ n ∈ I, n.divisors.card := by
    calc D * B.card = ∑ _ ∈ B, D := by simp [mul_comm]
      _ ≤ ∑ n ∈ B, n.divisors.card := sum_le_sum fun _ hn => (mem_filter.mp hn).2.le
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have hC : D * (I.biUnion C).card ≤ ∑ a ∈ I, N / a := by
    refine (Nat.mul_le_mul_left D card_biUnion_le).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun d hd => card_square d (mem_Icc.mp hd).1
  have hF : D * (I.biUnion F).card ≤ 14 * ∑ a ∈ I, N / a := by
    refine (Nat.mul_le_mul_left D card_biUnion_le).trans ?_
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun a ha => card_products hD (mem_Icc.mp ha).1 hA hmono
  have h : D * A.card ≤ 20 * ∑ n ∈ I, n.divisors.card := by
    refine (Nat.mul_le_mul_left D ((card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)))).trans ?_
    rw [mul_add, mul_add]
    omega
  calc (D : ℝ) * A.card ≤ 20 * ∑ n ∈ I, (n.divisors.card : ℝ) := by exact_mod_cast h
    _ ≤ _ := mul_le_mul_of_nonneg_left (MetaMathlibExt.sum_card_divisors_le N) (by norm_num)

end MathlibExt.NumberTheory.TotientChains
