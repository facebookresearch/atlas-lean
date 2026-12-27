/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Primorial

/-!
# Elementary prime sums for the proof of the Duffin–Schaeffer conjecture

The proof of Koukoulopoulos–Maynard Theorem 1 from their Proposition 5.4 (D. Koukoulopoulos and
J. Maynard, *On the Duffin–Schaeffer conjecture*, Ann. of Math. 192 (2020), Section 5) bounds the
Pollington–Vaughan product $P(q, r)$ by splitting the primes at the thresholds $\exp\exp(j)$.
We use the thresholds $t_j = 2^{2^j}$ instead, for which the needed Mertens-type estimates follow
from the Chebyshev bound `primorial_le_four_pow`.

## Main results

* `sum_inv_primes_block_le`: $\sum_{2^A \le p < 2^{2A}} 1/p \le 5$.
* `prod_one_add_inv_primes_lt_le`: $\prod_{p < t_j} (1 + 1/p) \le e^{5j}$.
* `pvProduct_le`: $P(q, r) \le e^{15}(1 + \sum_j \mathbf{1}_{\mathcal{E}_{t_j}}(q, r)
  \prod_{p < t_j}(1 + 1/p))$.
* `sum_primeProdLt_div_primeThr_le`: $\sum_j \prod_{p < t_j}(1 + 1/p)/t_j \le 2^{65}$.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer

open Finset

/-- **Chebyshev-type bound on a dyadic block.** For $m \ge 1$,
$\sum_{2^m < p \le 2^{m+1}} 1/p \le 4/m$, the sum over primes $p$. Deduced from
`primorial_le_four_pow`: the product of these primes is at most $4^{2^{m+1}}$. -/
private theorem sum_inv_primes_dyadic_le {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ (Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime, (1 : ℝ) / p ≤ 4 / m := by
  set S := (Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime with hS
  have hlow : ∀ p ∈ S, 2 ^ m ≤ p := fun p hp ↦ (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1.le
  have hprod : (2 ^ m) ^ S.card ≤ ∏ p ∈ S, p := Finset.pow_card_le_prod _ _ _ hlow
  have hsub : S ⊆ (range (2 ^ (m + 1) + 1)).filter Nat.Prime := by
    intro p hp
    simp only [hS, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hprim : ∏ p ∈ S, p ≤ primorial (2 ^ (m + 1)) :=
    Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ ↦ (Finset.mem_filter.1 hp).2.one_lt.le
  have h4 := primorial_le_four_pow (2 ^ (m + 1))
  have hpow : 2 ^ (m * S.card) ≤ 2 ^ (2 ^ (m + 2)) := by
    calc 2 ^ (m * S.card) = (2 ^ m) ^ S.card := by rw [pow_mul]
      _ ≤ 4 ^ 2 ^ (m + 1) := hprod.trans (hprim.trans h4)
      _ = 2 ^ (2 ^ (m + 2)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ 2 (m + 1)]; ring_nf
  have hcard : m * S.card ≤ 2 ^ (m + 2) := (Nat.pow_le_pow_iff_right (by norm_num)).1 hpow
  have hsum : ∑ p ∈ S, (1 : ℝ) / p ≤ S.card / 2 ^ m := by
    calc ∑ p ∈ S, (1 : ℝ) / p ≤ ∑ _p ∈ S, (1 : ℝ) / 2 ^ m := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have : ((2 ^ m : ℕ) : ℝ) ≤ p := by exact_mod_cast hlow p hp
          push_cast at this
          exact one_div_le_one_div_of_le (by positivity) this
      _ = S.card / 2 ^ m := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  refine hsum.trans ?_
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_div_iff₀ (by positivity) hm']
  have : ((m * S.card : ℕ) : ℝ) ≤ ((2 ^ (m + 2) : ℕ) : ℝ) := by exact_mod_cast hcard
  push_cast at this
  have h2 : (2 : ℝ) ^ (m + 2) = 4 * 2 ^ m := by ring
  linarith [mul_comm (m : ℝ) (S.card : ℝ)]

/-- For $1 \le a \le b$, $\sum_{2^a < p \le 2^b} 1/p \le \sum_{a \le m < b} 4/m$, the sum over
primes $p$. -/
private theorem sum_inv_primes_Ioc_pow_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Ioc (2 ^ a) (2 ^ b)).filter Nat.Prime, (1 : ℝ) / p ≤ ∑ m ∈ Ico a b, (4 : ℝ) / m := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hsplit : (Ioc (2 ^ a) (2 ^ (b + 1))).filter Nat.Prime =
        (Ioc (2 ^ a) (2 ^ b)).filter Nat.Prime ∪ (Ioc (2 ^ b) (2 ^ (b + 1))).filter Nat.Prime := by
      rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc
        (Nat.pow_le_pow_right (by norm_num) hab)
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ b))]
    have hdisj : Disjoint ((Ioc (2 ^ a) (2 ^ b)).filter Nat.Prime)
        ((Ioc (2 ^ b) (2 ^ (b + 1))).filter Nat.Prime) := by
      refine Finset.disjoint_filter_filter ?_
      exact Finset.disjoint_left.2 fun x h1 h2 ↦ by
        simp only [Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_Ico_succ_top hab]
    exact add_le_add ih (sum_inv_primes_dyadic_le (ha.trans hab))

/-- For $A \ge 1$, $\sum_{A \le m < 2A} 4/m \le 4$. -/
private theorem sum_four_div_Ico_le {A : ℕ} (hA : 1 ≤ A) :
    ∑ m ∈ Ico A (2 * A), (4 : ℝ) / m ≤ 4 := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  calc ∑ m ∈ Ico A (2 * A), (4 : ℝ) / m ≤ ∑ _m ∈ Ico A (2 * A), (4 : ℝ) / A := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have : (A : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ico.1 hm).1
        exact div_le_div_of_nonneg_left (by norm_num) hA' this
    _ = 4 := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        rw [show 2 * A - A = A by omega]; field_simp

/-- **Prime reciprocals over $[y, y^2)$ for $y = 2^A$.** For $A \ge 1$,
$\sum_{2^A \le p < 2^{2A}} 1/p \le 5$, the sum over primes $p$ (a crude form of Mertens'
theorem, as used in the proof of Koukoulopoulos–Maynard Theorem 1, Section 5). -/
theorem sum_inv_primes_block_le {A : ℕ} (hA : 1 ≤ A) :
    ∑ p ∈ (Ico (2 ^ A) (2 ^ (2 * A))).filter Nat.Prime, (1 : ℝ) / p ≤ 5 := by
  have hsub : (Ico (2 ^ A) (2 ^ (2 * A))).filter Nat.Prime ⊆
      insert (2 ^ A) ((Ioc (2 ^ A) (2 ^ (2 * A))).filter Nat.Prime) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioc] at hp ⊢
    rcases eq_or_lt_of_le hp.1.1 with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨⟨h, hp.1.2.le⟩, hp.2⟩
  calc ∑ p ∈ (Ico (2 ^ A) (2 ^ (2 * A))).filter Nat.Prime, (1 : ℝ) / p
      ≤ ∑ p ∈ insert (2 ^ A) ((Ioc (2 ^ A) (2 ^ (2 * A))).filter Nat.Prime), (1 : ℝ) / p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (1 : ℝ) / ((2 ^ A : ℕ) : ℝ) +
        ∑ p ∈ (Ioc (2 ^ A) (2 ^ (2 * A))).filter Nat.Prime, (1 : ℝ) / p :=
        Finset.sum_insert (by simp)
    _ ≤ 1 + 4 := by
        refine add_le_add ?_ ((sum_inv_primes_Ioc_pow_le hA (by omega)).trans
          (sum_four_div_Ico_le hA))
        rw [div_le_one (by positivity)]
        exact_mod_cast Nat.one_le_two_pow
    _ = 5 := by norm_num

/-- For every $j$, $\sum_{p < 2^{2^j}} 1/p \le 5j$, the sum over primes $p$. -/
theorem sum_inv_primes_lt_le (j : ℕ) :
    ∑ p ∈ (range (2 ^ 2 ^ j)).filter Nat.Prime, (1 : ℝ) / p ≤ 5 * j := by
  induction j with
  | zero =>
    have : (range (2 ^ 2 ^ 0)).filter Nat.Prime = ∅ := by decide
    rw [this]; simp
  | succ j ih =>
    have h1 : 2 ^ 2 ^ j ≤ 2 ^ 2 ^ (j + 1) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
    have hsplit : (range (2 ^ 2 ^ (j + 1))).filter Nat.Prime =
        (range (2 ^ 2 ^ j)).filter Nat.Prime ∪ (Ico (2 ^ 2 ^ j) (2 ^ (2 * 2 ^ j))).filter Nat.Prime
        := by
      rw [← Finset.filter_union, ← pow_succ', Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) h1]
    have hdisj : Disjoint ((range (2 ^ 2 ^ j)).filter Nat.Prime)
        ((Ico (2 ^ 2 ^ j) (2 ^ (2 * 2 ^ j))).filter Nat.Prime) := by
      refine Finset.disjoint_filter_filter ?_
      exact Finset.disjoint_left.2 fun x h1 h2 ↦ by
        simp only [Finset.mem_Ico, Finset.mem_range] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have := sum_inv_primes_block_le (A := 2 ^ j) Nat.one_le_two_pow
    push_cast
    linarith

/-- For every $j$, $\prod_{p < 2^{2^j}} (1 + 1/p) \le e^{5j}$, the product over primes $p$. -/
theorem prod_one_add_inv_primes_lt_le (j : ℕ) :
    ∏ p ∈ (range (2 ^ 2 ^ j)).filter Nat.Prime, (1 + (1 : ℝ) / p) ≤ Real.exp (5 * j) := by
  calc ∏ p ∈ (range (2 ^ 2 ^ j)).filter Nat.Prime, (1 + (1 : ℝ) / p)
      ≤ ∏ p ∈ (range (2 ^ 2 ^ j)).filter Nat.Prime, Real.exp ((1 : ℝ) / p) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ ?_
        linarith [Real.add_one_le_exp ((1 : ℝ) / p)]
    _ = Real.exp (∑ p ∈ (range (2 ^ 2 ^ j)).filter Nat.Prime, (1 : ℝ) / p) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp (5 * j) := Real.exp_le_exp.2 (sum_inv_primes_lt_le j)

/-- **The thresholds $t_j = 2^{2^j}$**, as real numbers. They replace the thresholds
$\exp\exp(j)$ of Koukoulopoulos–Maynard, Section 5. -/
noncomputable def primeThr (j : ℕ) : ℝ := ((2 ^ 2 ^ j : ℕ) : ℝ)

/-- **The product $\prod_{p < 2^{2^j}} (1 + 1/p)$** over the primes $p < t_j$. -/
noncomputable def primeProdLt (j : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (2 ^ 2 ^ j)).filter Nat.Prime, (1 + (1 : ℝ) / p)

/-- The product $\prod_{p < 2^{2^j}} (1 + 1/p)$ is at least $1$. -/
lemma one_le_primeProdLt (j : ℕ) : 1 ≤ primeProdLt j :=
  Finset.one_le_prod₀ fun p _ ↦ by simp only [le_add_iff_nonneg_right]; positivity

/-- The threshold $t_j = 2^{2^j}$ is at least $1$. -/
lemma one_le_primeThr (j : ℕ) : 1 ≤ primeThr j := by
  unfold primeThr; exact_mod_cast Nat.one_le_two_pow

/-- If $qr/\gcd(q,r)^2 < 2^{2^j}$, then $L_{t_j}(q, r) = 0$. -/
private lemma primeSumL_eq_zero_of_lt {q r j : ℕ} (h : coreQuot q r < 2 ^ 2 ^ j) :
    primeSumL (primeThr j) q r = 0 := by
  unfold primeSumL
  rw [Finset.sum_eq_zero]
  intro p hp
  rw [Finset.mem_filter] at hp
  exfalso
  have h1 : p ≤ coreQuot q r := Nat.le_of_mem_primeFactors hp.1
  have h2 : 2 ^ 2 ^ j ≤ p := by have := hp.2; unfold primeThr at this; exact_mod_cast this
  omega

/-- **The bound on the Pollington–Vaughan product by the dyadic decomposition**
(Koukoulopoulos–Maynard, proof of Theorem 1 assuming Proposition 5.4). For $q \ge 1$ and any
$N$ with $qr/\gcd(q,r)^2 < 2^{2^N}$,
$P(q, r) \le e^{15}\bigl(1 + \sum_{j < N} \mathbf{1}_{(q, r) \in \mathcal{E}_{t_j}}
\prod_{p < t_j}(1 + 1/p)\bigr)$, where $(q, r) \in \mathcal{E}_t$ means
$M(q, r)/t \le \gcd(q, r)$ and $L_t(q, r) \ge 10$. The index $j$ that contributes is the largest
one with $L_{t_j}(q, r) \ge 10$. -/
theorem pvProduct_le (ψ : ℕ → ℝ) {q r : ℕ} (hq : 0 < q) {N : ℕ}
    (hN : coreQuot q r < 2 ^ 2 ^ N) :
    pvProduct ψ q r ≤ Real.exp 15 * (1 + ∑ j ∈ Finset.range N,
      if overlapM ψ q r / primeThr j ≤ Nat.gcd q r ∧ 10 ≤ primeSumL (primeThr j) q r then
        primeProdLt j
      else 0) := by
  set F := (coreQuot q r).primeFactors with hF
  set D := overlapM ψ q r / Nat.gcd q r with hD
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range N,
      (if overlapM ψ q r / primeThr j ≤ Nat.gcd q r ∧ 10 ≤ primeSumL (primeThr j) q r then
        primeProdLt j
        else 0) :=
    Finset.sum_nonneg fun j _ ↦ by
      split_ifs
      · exact (zero_le_one.trans (one_le_primeProdLt j))
      · exact le_rfl
  have hfac : ∀ p : ℕ, 1 ≤ 1 + (1 : ℝ) / p := fun p ↦ by
    simp only [le_add_iff_nonneg_right]; positivity
  have hthr : ∀ j (p : ℕ), (primeThr j ≤ p ↔ 2 ^ 2 ^ j ≤ p) := fun j p ↦ by
    unfold primeThr; exact Nat.cast_le
  have hthr' : ∀ j (p : ℕ), ((p : ℝ) < primeThr j ↔ p < 2 ^ 2 ^ j) := fun j p ↦ by
    unfold primeThr; exact Nat.cast_lt
  -- the whole product is at most `exp (L_2)`
  have hall : pvProduct ψ q r ≤ Real.exp (primeSumL (primeThr 0) q r) := by
    have h1 : pvProduct ψ q r ≤ ∏ p ∈ F, (1 + (1 : ℝ) / p) :=
      Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
        (fun p _ ↦ by positivity) fun p _ _ ↦ hfac p
    refine h1.trans ((Real.prod_one_add_le_exp_sum (f := fun p : ℕ ↦ (1 : ℝ) / p) F
      fun _ ↦ by positivity).trans (le_of_eq ?_))
    unfold primeSumL
    rw [Finset.filter_true_of_mem]
    intro p hp
    rw [hthr]
    exact (Nat.prime_of_mem_primeFactors hp).two_le
  set J := (Finset.range N).filter (fun j ↦ 10 ≤ primeSumL (primeThr j) q r) with hJ
  by_cases hJne : J.Nonempty
  swap
  · -- every `L_{t_j}` is below 10, in particular `L_2`
    have h0 : primeSumL (primeThr 0) q r < 10 := by
      rcases Nat.eq_zero_or_pos N with hN0 | hN0
      · subst hN0
        rw [primeSumL_eq_zero_of_lt hN]; norm_num
      · by_contra hc
        exact hJne ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hN0, not_lt.1 hc⟩⟩
    calc pvProduct ψ q r ≤ Real.exp 15 * 1 := by
          rw [mul_one]; exact hall.trans (Real.exp_le_exp.2 (by linarith))
      _ ≤ _ := by gcongr; linarith
  set j := J.max' hJne with hj
  have hjJ : j ∈ J := Finset.max'_mem J hJne
  rw [hJ, Finset.mem_filter, Finset.mem_range] at hjJ
  have hnext : primeSumL (primeThr (j + 1)) q r < 10 := by
    by_cases hlt : j + 1 < N
    · by_contra hc
      have : j + 1 ∈ J := Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, not_lt.1 hc⟩
      have := Finset.le_max' J _ this
      omega
    · rw [primeSumL_eq_zero_of_lt (hN.trans_le (Nat.pow_le_pow_right (by norm_num)
        (Nat.pow_le_pow_right (by norm_num) (by omega))))]
      norm_num
  -- `L_{t_j} ≤ 15`
  have hTj : primeSumL (primeThr j) q r ≤ 15 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (F.filter (fun p : ℕ ↦ primeThr j ≤ (p : ℝ))) (fun p : ℕ ↦ (p : ℝ) < primeThr (j + 1))
      (fun p : ℕ ↦ (1 : ℝ) / p)
    have hblock : ∑ p ∈ (F.filter (fun p : ℕ ↦ primeThr j ≤ (p : ℝ))).filter
        (fun p : ℕ ↦ (p : ℝ) < primeThr (j + 1)), (1 : ℝ) / p ≤ 5 := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity)
        (sum_inv_primes_block_le (A := 2 ^ j) Nat.one_le_two_pow)
      intro p hp
      simp only [Finset.mem_filter, hF] at hp
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨(hthr j p).1 hp.1.2, ?_⟩, Nat.prime_of_mem_primeFactors hp.1.1⟩
      have := (hthr' (j + 1) p).1 hp.2
      rwa [pow_succ', ] at this
    have htail : ∑ p ∈ (F.filter (fun p : ℕ ↦ primeThr j ≤ (p : ℝ))).filter
        (fun p : ℕ ↦ ¬ (p : ℝ) < primeThr (j + 1)), (1 : ℝ) / p =
          primeSumL (primeThr (j + 1)) q r := by
      unfold primeSumL
      rw [Finset.filter_filter]
      refine Finset.sum_congr (Finset.filter_congr fun p _ ↦ ?_) fun _ _ ↦ rfl
      have hmono : primeThr j ≤ primeThr (j + 1) := by
        unfold primeThr
        exact_mod_cast Nat.pow_le_pow_right (by norm_num)
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
      constructor
      · rintro ⟨_, h⟩; exact not_lt.1 h
      · intro h; exact ⟨hmono.trans h, not_lt.2 h⟩
    have : primeSumL (primeThr j) q r =
        ∑ p ∈ F.filter (fun p : ℕ ↦ primeThr j ≤ (p : ℝ)), (1 : ℝ) / p := rfl
    rw [this, ← hsplit, htail]
    linarith
  -- split the product at `t_j`
  rw [pvProduct, ← Finset.prod_filter_mul_prod_filter_not _ (fun p : ℕ ↦ (p : ℝ) < primeThr j)]
  have hsecond : ∏ p ∈ (F.filter (fun p : ℕ ↦ D < (p : ℝ))).filter
      (fun p : ℕ ↦ ¬ (p : ℝ) < primeThr j), (1 + (1 : ℝ) / p) ≤ Real.exp 15 := by
    have hsub : (F.filter (fun p : ℕ ↦ D < (p : ℝ))).filter (fun p : ℕ ↦ ¬ (p : ℝ) < primeThr j) ⊆
        F.filter (fun p : ℕ ↦ primeThr j ≤ (p : ℝ)) := by
      intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1.1, not_lt.1 hp.2⟩
    refine (Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun p _ ↦ by positivity)
      fun p _ _ ↦ hfac p).trans ?_
    exact (Real.prod_one_add_le_exp_sum (f := fun p : ℕ ↦ (1 : ℝ) / p) _
      fun _ ↦ by positivity).trans (Real.exp_le_exp.2 hTj)
  have hfirst_nonneg : 0 ≤ ∏ p ∈ (F.filter (fun p : ℕ ↦ D < (p : ℝ))).filter
      (fun p : ℕ ↦ (p : ℝ) < primeThr j), (1 + (1 : ℝ) / p) :=
    Finset.prod_nonneg fun p _ ↦ by positivity
  by_cases hDt : primeThr j ≤ D
  · have hempty : (F.filter (fun p : ℕ ↦ D < (p : ℝ))).filter
        (fun p : ℕ ↦ (p : ℝ) < primeThr j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      have := (Finset.mem_filter.1 hp).2
      linarith
    rw [hempty, Finset.prod_empty, one_mul]
    refine hsecond.trans ?_
    nlinarith [Real.exp_pos 15]
  · replace hDt := not_le.1 hDt
    have hg : (0 : ℝ) < Nat.gcd q r := by exact_mod_cast Nat.gcd_pos_of_pos_left r hq
    have hcond : overlapM ψ q r / primeThr j ≤ Nat.gcd q r ∧ 10 ≤ primeSumL (primeThr j) q r := by
      refine ⟨?_, hjJ.2⟩
      have ht := one_le_primeThr j
      rw [hD, div_lt_iff₀ hg] at hDt
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hfirst : ∏ p ∈ (F.filter (fun p : ℕ ↦ D < (p : ℝ))).filter
        (fun p : ℕ ↦ (p : ℝ) < primeThr j), (1 + (1 : ℝ) / p) ≤ primeProdLt j := by
      refine Finset.prod_le_prod_of_subset_of_one_le₀ ?_ (fun p _ ↦ by positivity)
        fun p _ _ ↦ hfac p
      intro p hp
      simp only [Finset.mem_filter, hF] at hp
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨(hthr' j p).1 hp.2, Nat.prime_of_mem_primeFactors hp.1.1⟩
    have hterm : primeProdLt j ≤ ∑ j ∈ Finset.range N,
        (if overlapM ψ q r / primeThr j ≤ Nat.gcd q r ∧ 10 ≤ primeSumL (primeThr j) q r then
          primeProdLt j
          else 0) := by
      have := Finset.single_le_sum (f := fun j ↦ if overlapM ψ q r / primeThr j ≤ Nat.gcd q r ∧
          10 ≤ primeSumL (primeThr j) q r then primeProdLt j else 0)
        (fun i _ ↦ by
          split_ifs
          · exact (zero_le_one.trans (one_le_primeProdLt i))
          · exact le_rfl) (Finset.mem_range.2 hjJ.1)
      simpa [hcond] using this
    calc _ ≤ primeProdLt j * Real.exp 15 :=
          mul_le_mul hfirst hsecond (Finset.prod_nonneg fun p _ ↦ by positivity)
            (zero_le_one.trans (one_le_primeProdLt j))
      _ ≤ _ := by nlinarith [Real.exp_pos 15]

/-- For every $j$, $9j \le 2^j + 64$. -/
private theorem nine_mul_le_two_pow_add (j : ℕ) : 9 * j ≤ 2 ^ j + 64 := by
  rcases Nat.lt_or_ge j 7 with h | h
  · interval_cases j <;> norm_num
  · have : 9 * j ≤ 2 ^ j := by
      induction j, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have : 9 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)
        rw [pow_succ]; omega
    omega

/-- **Summability of the dyadic weights.** For every $N$,
$\sum_{j < N} \prod_{p < t_j}(1 + 1/p) / t_j \le 2^{65}$. -/
theorem sum_primeProdLt_div_primeThr_le (N : ℕ) :
    ∑ j ∈ Finset.range N, primeProdLt j / primeThr j ≤ 2 ^ 65 := by
  have he : Real.exp 5 ≤ 2 ^ 8 := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    rw [show Real.exp 5 = Real.exp 1 ^ 5 by rw [← Real.exp_nat_mul]; norm_num]
    calc Real.exp 1 ^ 5 ≤ (2.7182818286 : ℝ) ^ 5 := by gcongr
      _ ≤ 2 ^ 8 := by norm_num
  have hterm : ∀ j, primeProdLt j / primeThr j ≤ 2 ^ 64 * (1 / 2 : ℝ) ^ j := by
    intro j
    have hp : primeProdLt j ≤ (2 : ℝ) ^ (8 * j) := by
      refine (prod_one_add_inv_primes_lt_le j).trans ?_
      rw [show Real.exp (5 * j) = Real.exp 5 ^ j by rw [← Real.exp_nat_mul]; ring_nf, pow_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 5).le he j
    have ht : 0 < primeThr j := lt_of_lt_of_le zero_lt_one (one_le_primeThr j)
    rw [div_le_iff₀ ht]
    refine hp.trans ?_
    have h9 : (2 : ℝ) ^ (9 * j) ≤ 2 ^ (2 ^ j + 64) :=
      pow_le_pow_right₀ (by norm_num) (nine_mul_le_two_pow_add j)
    have : primeThr j = (2 : ℝ) ^ 2 ^ j := by unfold primeThr; push_cast; ring
    rw [this]
    have e1 : (2 : ℝ) ^ (9 * j) = 2 ^ (8 * j) * 2 ^ j := by rw [← pow_add]; ring_nf
    have e2 : (2 : ℝ) ^ (2 ^ j + 64) = 2 ^ 64 * 2 ^ 2 ^ j := by rw [pow_add]; ring
    have e3 : (2 : ℝ) ^ 64 * (1 / 2) ^ j * 2 ^ 2 ^ j * 2 ^ j = 2 ^ 64 * 2 ^ 2 ^ j := by
      rw [one_div, inv_pow]; field_simp
    have hpos : (0 : ℝ) < 2 ^ j := by positivity
    nlinarith
  calc ∑ j ∈ Finset.range N, primeProdLt j / primeThr j
      ≤ ∑ j ∈ Finset.range N, 2 ^ 64 * (1 / 2 : ℝ) ^ j := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 2 ^ 64 * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ 2 ^ 64 * 2 := by gcongr; exact sum_geometric_two_le N
    _ = 2 ^ 65 := by norm_num

end MathlibExt.NumberTheory.DuffinSchaeffer
