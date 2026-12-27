/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmoothPrimePairsEH.Box
public import MathlibExt.NumberTheory.DirichletPolynomial.DivisorMoments
import MathlibExt.NumberTheory.UnitaryDivisorCount
import Mathlib.Tactic

/-!
# Collecting errors by active and inactive prime products

For fixed products `r,s`, the pair of sieve divisors is a pair of divisors of `r*s`.
It determines the whole index because the active set is precisely the primes of `r`.
-/

namespace MetaMathlibExt.SmoothPrimePairsEH

open Finset Real DirichletPolynomial

noncomputable section

/-- The bound on the error after summing over all divisor pairs, with per-class error
`G r` for active product `r`. -/
@[expose] public def totalError (X : ℝ) (G : ℕ → ℝ) : ℝ :=
  169 * ((∑ r ∈ Icc 1 ⌊X ^ 2⌋₊, (r.divisors.card : ℝ) ^ 5 * G r) * (1 + 2 * log X) ^ 32)

/-- The sum of majorants for a pair with prime union `s`, indexed by its active subsets. -/
@[expose] public def pairError (s : Finset ℕ) (G : ℕ → ℝ) : ℝ :=
  ∑ t ∈ s.powerset,
    let r := ∏ p ∈ t, p
    let u := ∏ p ∈ s \ t, p
    (r.divisors.card : ℝ) ^ 3 * (u.divisors.card : ℝ) ^ 3 * G r / u

/-- For positive `n`, the divisor count is at least two to the number of distinct prime
divisors: `card_unitaryDivisors` already gives this many unitary divisors. -/
public theorem two_pow_le {n : ℕ} (hn : 0 < n) :
    (2 : ℝ) ^ n.primeFactors.card ≤ n.divisors.card := by
  have h : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    rw [← card_unitaryDivisors n hn.ne']
    exact card_filter_le _ _
  exact_mod_cast h

/-- Six choices per prime in a finite set cost at most the cube of the divisor count
of their product. -/
public theorem six_pow_le {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) :
    (6 : ℝ) ^ s.card ≤ (((∏ p ∈ s, p).divisors.card : ℝ) ^ 3) := by
  have h := two_pow_le (prod_pos (s := s) (f := id) fun p h => (hp p h).pos)
  simp only [id_eq, Nat.primeFactors_prod hp] at h
  apply le_trans _ (pow_le_pow_left₀ (by positivity) h 3)
  rw [← pow_mul, mul_comm s.card, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

private theorem fibers {α : Type} (A : Finset α) (M : ℕ) (r s d e : α → ℕ)
    (hr : ∀ i ∈ A, r i ∈ Icc 1 M) (hs : ∀ i ∈ A, s i ∈ Icc 1 M)
    (hd : ∀ i ∈ A, d i ∣ r i * s i) (he : ∀ i ∈ A, e i ∣ r i * s i)
    (hinj : ∀ i ∈ A, ∀ j ∈ A, r i = r j → s i = s j → d i = d j → e i = e j → i = j)
    (G : ℕ → ℝ) (hG : ∀ n, 0 ≤ G n) :
    (∑ i ∈ A, ((r i).divisors.card : ℝ) ^ 3 * ((s i).divisors.card : ℝ) ^ 3 * G (r i) / s i) ≤
      (∑ n ∈ Icc 1 M, (n.divisors.card : ℝ) ^ 5 * G n) *
      ∑ n ∈ Icc 1 M, (n.divisors.card : ℝ) ^ 5 / n := by
  classical
  let f (i : α) := (r i, s i)
  let τ (n : ℕ) := (n.divisors.card : ℝ)
  let B := Icc 1 M ×ˢ Icc 1 M
  have hf : ∀ i ∈ A, f i ∈ B := fun i hi => mem_product.mpr ⟨hr i hi, hs i hi⟩
  rw [← sum_fiberwise_of_maps_to hf, sum_mul_sum]
  unfold B
  rw [sum_product]
  apply sum_le_sum
  intro u hu
  apply sum_le_sum
  intro v hv
  let T := A.filter fun i => f i = (u, v)
  have huv : u * v ≠ 0 := (mul_pos (mem_Icc.mp hu).1 (mem_Icc.mp hv).1).ne'
  have hc : T.card ≤ (u * v).divisors.card * (u * v).divisors.card := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun i => (d i, e i)) ?_ ?_
    · intro i hi
      obtain ⟨h1, h2⟩ := mem_filter.mp hi
      have hr' : r i = u := congrArg Prod.fst h2
      have hs' : s i = v := congrArg Prod.snd h2
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨by simpa [hr', hs'] using hd i h1, huv⟩,
        Nat.mem_divisors.mpr ⟨by simpa [hr', hs'] using he i h1, huv⟩⟩
    · intro i hi j hj hij
      obtain ⟨h1, h2⟩ := mem_filter.mp hi
      obtain ⟨h3, h4⟩ := mem_filter.mp hj
      exact hinj i h1 j h3 (congrArg Prod.fst (h2.trans h4.symm))
        (congrArg Prod.snd (h2.trans h4.symm)) (congrArg Prod.fst hij) (congrArg Prod.snd hij)
  have hc' : (T.card : ℝ) ≤ (τ u * τ v) ^ 2 := by
    dsimp only [τ]
    have h := hc.trans (Nat.mul_le_mul (card_divisors_mul_le u v) (card_divisors_mul_le u v))
    rw [sq]
    exact_mod_cast h
  calc
    _ = ∑ _i ∈ T, τ u ^ 3 * τ v ^ 3 * G u / v := by
      apply sum_congr rfl
      intro i hi
      have hx := (mem_filter.mp hi).2
      rw [show r i = u from congrArg Prod.fst hx, show s i = v from congrArg Prod.snd hx]
    _ = (T.card : ℝ) * (τ u ^ 3 * τ v ^ 3 * G u / v) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (τ u * τ v) ^ 2 * (τ u ^ 3 * τ v ^ 3 * G u / v) := by
      have hg := hG u
      apply mul_le_mul_of_nonneg_right hc'
      unfold τ
      positivity
    _ = _ := by unfold τ; ring

private theorem factors {W d e : ℕ} {X : ℝ} {t : Finset ℕ} (hd : d ∈ sift W X)
    (he : e ∈ sift W X) (ht : t ⊆ d.primeFactors ∪ e.primeFactors) :
    let r := ∏ p ∈ t, p
    let s := ∏ p ∈ (d.primeFactors ∪ e.primeFactors) \ t, p
    r ∈ Icc 1 ⌊X ^ 2⌋₊ ∧ s ∈ Icc 1 ⌊X ^ 2⌋₊ ∧ d ∣ r * s ∧ e ∣ r * s ∧ r.primeFactors = t := by
  obtain ⟨hr, hds⟩ := mem_filter.mp hd
  obtain ⟨ht', hes⟩ := mem_filter.mp he
  have h0 := (mem_reduced.mp hr).1
  have h1 := (mem_reduced.mp ht').1
  have heq := Nat.primeFactors_mul h0.ne' h1.ne'
  let U := d.primeFactors ∪ e.primeFactors
  have hp (p) (h : p ∈ U) : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors (heq.symm ▸ h : p ∈ (d * e).primeFactors)
  have hb : ∏ p ∈ U, p ≤ ⌊X ^ 2⌋₊ := by
    apply le_trans (b := d * e)
    · unfold U
      rw [← heq]
      exact Nat.le_of_dvd (mul_pos h0 h1) (Nat.prod_primeFactors_dvd _)
    · apply Nat.le_floor
      rw [Nat.cast_mul, sq]
      exact mul_le_mul (mem_reduced.mp hr).2.1 (mem_reduced.mp ht').2.1 (by positivity)
        (le_trans (Nat.cast_nonneg _) (mem_reduced.mp hr).2.1)
  have hmem (s : Finset ℕ) (hs : s ⊆ U) : ∏ p ∈ s, p ∈ Icc 1 ⌊X ^ 2⌋₊ := by
    apply mem_Icc.mpr
    refine ⟨prod_pos fun p h => (hp p (hs h)).pos, le_trans ?_ hb⟩
    exact Nat.le_of_dvd (prod_pos fun p h => (hp p h).pos) (prod_dvd_prod_of_subset s U _ hs)
  refine ⟨hmem t ht, hmem _ sdiff_subset, ?_, ?_, Nat.primeFactors_prod fun p h => hp p (ht h)⟩
  · rw [mul_comm, prod_sdiff ht]
    have hh := prod_dvd_prod_of_subset d.primeFactors U id subset_union_left
    simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hds] using hh
  · rw [mul_comm, prod_sdiff ht]
    have hh := prod_dvd_prod_of_subset e.primeFactors U id subset_union_right
    simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hes] using hh

private theorem regroup (W : ℕ) (X : ℝ) (G : ℕ → ℝ) (hG : ∀ n, 0 ≤ G n) :
    (∑ d ∈ sift W X, ∑ e ∈ sift W X, pairError (d.primeFactors ∪ e.primeFactors) G) ≤
      (∑ n ∈ Icc 1 ⌊X ^ 2⌋₊, (n.divisors.card : ℝ) ^ 5 * G n) *
      ∑ n ∈ Icc 1 ⌊X ^ 2⌋₊, (n.divisors.card : ℝ) ^ 5 / n := by
  let S (z : ℕ × ℕ) := z.1.primeFactors ∪ z.2.primeFactors
  let A := (sift W X ×ˢ sift W X).sigma (fun z => (S z).powerset)
  let r (i : Σ _ : ℕ × ℕ, Finset ℕ) := ∏ p ∈ i.2, p
  let s (i : Σ _ : ℕ × ℕ, Finset ℕ) := ∏ p ∈ S i.1 \ i.2, p
  have h (i) (hi : i ∈ A) : r i ∈ Icc 1 ⌊X ^ 2⌋₊ ∧ s i ∈ Icc 1 ⌊X ^ 2⌋₊ ∧
      i.1.1 ∣ r i * s i ∧ i.1.2 ∣ r i * s i ∧ (r i).primeFactors = i.2 := by
    obtain ⟨hz, ht⟩ := mem_sigma.mp hi
    obtain ⟨hd, he⟩ := mem_product.mp hz
    exact factors hd he (mem_powerset.mp ht)
  have hinj (i) (hi : i ∈ A) (j) (hj : j ∈ A) (hr : r i = r j) (_ : s i = s j)
      (hd : i.1.1 = j.1.1) (he : i.1.2 = j.1.2) : i = j := by
    have heq := (h i hi).2.2.2.2.symm.trans
      ((congrArg Nat.primeFactors hr).trans (h j hj).2.2.2.2)
    exact Sigma.ext (Prod.ext hd he) (heq_of_eq heq)
  have hf := fibers A ⌊X ^ 2⌋₊ r s (fun i => i.1.1) (fun i => i.1.2)
    (fun i hi => (h i hi).1) (fun i hi => (h i hi).2.1)
    (fun i hi => (h i hi).2.2.1) (fun i hi => (h i hi).2.2.2.1) hinj G hG
  unfold A at hf
  rw [sum_sigma, sum_product] at hf
  exact hf

/-- Summing the pairwise error majorants with the profile bound `13²`, for `X > 1` and
nonnegative per-class errors, costs at most `totalError X G`. -/
public theorem sum_pairError (W : ℕ) {X : ℝ} (hx : 1 < X) (G : ℕ → ℝ) (hG : ∀ n, 0 ≤ G n) :
    (∑ d ∈ sift W X, ∑ e ∈ sift W X, 169 * pairError (d.primeFactors ∪ e.primeFactors) G) ≤
      totalError X G := by
  simp only [← Finset.mul_sum, totalError]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (regroup W X G hG).trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun n _ => mul_nonneg (by positivity) (hG n))
  apply (sum_divisor_pow_div_le 5 _).trans
  have hm := Nat.floor_pos.mpr (one_le_pow₀ hx.le (n := 2))
  have hm' : (1 : ℝ) ≤ ⌊X ^ 2⌋₊ := by exact_mod_cast hm
  have hl := log_le_log (by positivity : (0 : ℝ) < ⌊X ^ 2⌋₊) (Nat.floor_le (sq_nonneg X))
  rw [log_pow, Nat.cast_ofNat] at hl
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg hm')) (by linarith) 32

end

end MetaMathlibExt.SmoothPrimePairsEH
