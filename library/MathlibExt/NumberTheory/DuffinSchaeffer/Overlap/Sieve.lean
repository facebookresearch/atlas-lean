/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.Overlap.Mertens

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.NumberTheory.Chebyshev

/-!
# A weighted upper bound sieve for integers coprime to `n`

For $n \ne 0$, a finite set $G$ of primes and $N \ge 1$, the sum over $1 \le c \le N$
with $\gcd(c, n) = 1$ of the weight $\prod_{p \in G,\ p \mid c} p/(p-1)$ is at most a constant
multiple of $N \prod_{p \mid n,\ p \le N} (1 - 1/p)$. This is the sieve bound used in the
overlap estimate of A. D. Pollington and R. C. Vaughan (*The $k$-dimensional Duffin and
Schaeffer conjecture*, Mathematika 37 (1990), 190–200, pp. 195–196).

## Main results

* `sum_coprime_prod_div_sub_one_le`: the sieve bound.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer

open Finset

-- The weight `∏_{q ∈ G, q ∣ c} q / (q - 1)`, written as a product over all of `G`.
private noncomputable def wt (G : Finset ℕ) (c : ℕ) : ℝ :=
  ∏ q ∈ G, if q ∣ c then (q : ℝ) / ((q : ℝ) - 1) else 1

private theorem one_le_div_sub_one {q : ℕ} (hq : q.Prime) : 1 ≤ (q : ℝ) / ((q : ℝ) - 1) := by
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  rw [le_div_iff₀ (by linarith)]
  linarith

private theorem div_sub_one_le_two {q : ℕ} (hq : q.Prime) : (q : ℝ) / ((q : ℝ) - 1) ≤ 2 := by
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  rw [div_le_iff₀ (by linarith)]
  linarith

private theorem one_le_wt {G : Finset ℕ} (hG : ∀ p ∈ G, p.Prime) (c : ℕ) : 1 ≤ wt G c := by
  refine one_le_prod₀ fun q hq ↦ ?_
  split_ifs
  · exact one_le_div_sub_one (hG q hq)
  · exact le_rfl

private theorem wt_one {G : Finset ℕ} (hG : ∀ p ∈ G, p.Prime) : wt G 1 = 1 :=
  prod_eq_one fun q hq ↦ by simp [Nat.dvd_one, (hG q hq).ne_one]

private theorem wt_mul {G : Finset ℕ} (hG : ∀ p ∈ G, p.Prime) {a b : ℕ} (hab : a.Coprime b) :
    wt G (a * b) = wt G a * wt G b := by
  unfold wt
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun q hq ↦ ?_
  have hqp := hG q hq
  by_cases ha : q ∣ a <;> by_cases hb : q ∣ b
  · exact absurd (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left ha hab) hb)
      hqp.ne_one
  · simp [ha, hb, dvd_mul_of_dvd_left ha]
  · simp [ha, hb, dvd_mul_of_dvd_right hb]
  · simp [ha, hb, hqp.dvd_mul]

private theorem wt_mul_pow_le {G : Finset ℕ} (hG : ∀ p ∈ G, p.Prime) (a : ℕ) {p : ℕ}
    (hp : p.Prime) (k : ℕ) : wt G (a * p ^ k) ≤ wt G a * ((p : ℝ) / ((p : ℝ) - 1)) := by
  have h : wt G (a * p ^ k) ≤
      wt G a * ∏ q ∈ G, (if q = p then (q : ℝ) / ((q : ℝ) - 1) else 1) := by
    unfold wt
    rw [← prod_mul_distrib]
    refine prod_le_prod₀ (fun q hq ↦ ?_) fun q hq ↦ ?_
    · split_ifs
      · linarith [one_le_div_sub_one (hG q hq)]
      · exact zero_le_one
    · have hqp := hG q hq
      have h1 := one_le_div_sub_one hqp
      have key : q ∣ a * p ^ k → q ∣ a ∨ q = p := fun h ↦ (hqp.dvd_mul.mp h).imp_right
        fun h ↦ (Nat.prime_dvd_prime_iff_eq hqp hp).mp (hqp.dvd_of_dvd_pow h)
      split_ifs with h₁ h₂ h₃ h₃ h₂ h₃ h₃ <;> first | nlinarith | (exfalso; tauto)
  rw [prod_ite_eq'] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (one_le_wt hG a)))
  split_ifs
  · exact le_rfl
  · exact one_le_div_sub_one hp

-- Chebyshev's trick: `∑_{c} w(c) log c ≤ 2 ∑_{a} w(a) ψ(N / a)`, using `log = Λ * 1`.
private theorem sum_wt_mul_log_le (n : ℕ) {G : Finset ℕ} (hG : ∀ p ∈ G, p.Prime) (N : ℕ) :
    ∑ c ∈ (Icc 1 N).filter (fun c ↦ c.Coprime n), wt G c * Real.log c ≤
      ∑ a ∈ (Icc 1 N).filter (fun c ↦ c.Coprime n),
        2 * wt G a * Chebyshev.psi ((N : ℝ) / a) := by
  have hexpand (c : ℕ) : Real.log c =
      ∑ x ∈ c.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt x.2 := by
    rw [Nat.sum_divisorsAntidiagonal' (fun _ d ↦ ArithmeticFunction.vonMangoldt d),
      ArithmeticFunction.vonMangoldt_sum]
  simp_rw [hexpand, Chebyshev.psi, mul_sum]
  rw [sum_sigma', sum_sigma']
  apply sum_le_sum_of_injOn (fun x : (Σ _ : ℕ, ℕ × ℕ) ↦ (⟨x.2.1, x.2.2⟩ : Σ _ : ℕ, ℕ))
  · rintro ⟨c, a, b⟩ hc ⟨c', a', b'⟩ hc' h
    obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa using h
    have h₁ := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hc).2).1
    have h₂ := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hc').2).1
    obtain rfl : c = c' := h₁.symm.trans h₂
    rfl
  · intro t ht
    obtain ⟨⟨c, a, b⟩, hc, rfl⟩ := mem_image.mp ht
    obtain ⟨hc, hab⟩ := mem_sigma.mp hc
    obtain ⟨hc, hcop⟩ := mem_filter.mp hc
    obtain ⟨heq, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hab
    change a * b = c at heq
    subst c
    have ha : 0 < a := Nat.pos_of_ne_zero fun h ↦ hne (by simp [h])
    have hb : 0 < b := Nat.pos_of_ne_zero fun h ↦ hne (by simp [h])
    have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
    have hle := (mem_Icc.mp hc).2
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, (Nat.le_mul_of_pos_right _ hb).trans hle⟩,
      Nat.Coprime.coprime_dvd_left (dvd_mul_right a b) hcop⟩, mem_Ioc.mpr ⟨hb, ?_⟩⟩
    apply (Nat.le_floor_iff (by positivity)).mpr
    rw [le_div_iff₀ ha', mul_comm]
    exact_mod_cast hle
  · rintro ⟨c, a, b⟩ hc
    obtain ⟨heq, -⟩ := Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hc).2
    change a * b = c at heq
    subst c
    dsimp only
    by_cases hb : ArithmeticFunction.vonMangoldt b = 0
    · simp [hb]
    obtain ⟨p, k, hp, -, rfl⟩ :=
      (isPrimePow_nat_iff b).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hb)
    have h1 := wt_mul_pow_le hG a hp k
    have h2 := div_sub_one_le_two hp
    have h3 := one_le_wt hG a
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt (p ^ k) := ArithmeticFunction.vonMangoldt_nonneg
    have h4 : wt G (a * p ^ k) ≤ 2 * wt G a := by nlinarith
    exact mul_le_mul_of_nonneg_right h4 hΛ
  · intro _ _ _
    exact mul_nonneg (mul_nonneg zero_le_two (zero_le_one.trans (one_le_wt hG _)))
      ArithmeticFunction.vonMangoldt_nonneg

-- `log N · ∑_{c} w(c) ≤ (2 log 4 + 9) N ∑_{c} w(c) / c`.
private theorem log_mul_sum_wt_le (n : ℕ) {G : Finset ℕ} (hG : ∀ p ∈ G, p.Prime) {N : ℕ}
    (hN : 1 ≤ N) :
    Real.log N * ∑ c ∈ (Icc 1 N).filter (fun c ↦ c.Coprime n), wt G c ≤
      (2 * Real.log 4 + 9) * N * ∑ c ∈ (Icc 1 N).filter (fun c ↦ c.Coprime n), wt G c / c := by
  set S := (Icc 1 N).filter (fun c ↦ c.Coprime n)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  calc Real.log N * ∑ c ∈ S, wt G c = ∑ c ∈ S, wt G c * Real.log N := by
        rw [mul_sum]
        exact sum_congr rfl fun c _ ↦ mul_comm _ _
    _ ≤ ∑ c ∈ S, (wt G c * Real.log c + N * (wt G c / c)) := by
        refine sum_le_sum fun c hc ↦ ?_
        have hc1 := (mem_Icc.mp (mem_filter.mp hc).1).1
        have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
        have h := Real.log_le_sub_one_of_pos (div_pos hN0 hc0)
        rw [Real.log_div hN0.ne' hc0.ne'] at h
        have hw := one_le_wt hG c
        calc wt G c * Real.log N ≤ wt G c * (Real.log c + N / c) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = wt G c * Real.log c + N * (wt G c / c) := by ring
    _ = ∑ c ∈ S, wt G c * Real.log c + N * ∑ c ∈ S, wt G c / c := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ ∑ a ∈ S, 2 * wt G a * Chebyshev.psi ((N : ℝ) / a) + N * ∑ c ∈ S, wt G c / c := by
        linarith [sum_wt_mul_log_le n hG N]
    _ ≤ ∑ a ∈ S, 2 * wt G a * ((Real.log 4 + 4) * ((N : ℝ) / a)) +
          N * ∑ c ∈ S, wt G c / c := by
        have : ∑ a ∈ S, 2 * wt G a * Chebyshev.psi ((N : ℝ) / a) ≤
            ∑ a ∈ S, 2 * wt G a * ((Real.log 4 + 4) * ((N : ℝ) / a)) := by
          refine sum_le_sum fun a _ ↦ ?_
          refine mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (by positivity)) ?_
          exact mul_nonneg zero_le_two (zero_le_one.trans (one_le_wt hG a))
        linarith
    _ = (2 * Real.log 4 + 9) * N * ∑ c ∈ S, wt G c / c := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun a _ ↦ by ring

-- Euler product upper bound for a nonnegative multiplicative function.
private theorem sum_Icc_le_prod_primesLE (F : ℕ → ℝ) (h0 : ∀ c, 0 ≤ F c) (h1 : F 1 = 1)
    (hmul : ∀ a b, a.Coprime b → F (a * b) = F a * F b) (N : ℕ) :
    ∑ c ∈ Icc 1 N, F c ≤ ∏ p ∈ Nat.primesLE N, ∑ e ∈ range (N + 1), F (p ^ e) := by
  have key : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      ∑ c ∈ (Icc 1 N).filter (fun c ↦ c.primeFactors ⊆ P), F c ≤
        ∏ p ∈ P, ∑ e ∈ range (N + 1), F (p ^ e) := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      intro _
      rw [prod_empty]
      calc ∑ c ∈ (Icc 1 N).filter (fun c ↦ c.primeFactors ⊆ ∅), F c
          ≤ ∑ c ∈ ({1} : Finset ℕ), F c := by
            refine sum_le_sum_of_subset_of_nonneg (fun c hc ↦ ?_) fun c _ _ ↦ h0 c
            obtain ⟨hc, hP⟩ := mem_filter.mp hc
            rcases Nat.primeFactors_eq_empty.mp (subset_empty.mp hP) with rfl | rfl
            · simp at hc
            · simp
        _ = 1 := by rw [sum_singleton, h1]
    | insert q P hqP ih =>
      intro hP
      have hq : q.Prime := hP q (mem_insert_self q P)
      have ih := ih fun p hp ↦ hP p (mem_insert_of_mem hp)
      rw [prod_insert hqP]
      calc ∑ c ∈ (Icc 1 N).filter (fun c ↦ c.primeFactors ⊆ insert q P), F c
          ≤ ∑ x ∈ range (N + 1) ×ˢ (Icc 1 N).filter (fun c ↦ c.primeFactors ⊆ P),
              F (q ^ x.1) * F x.2 := by
            refine sum_le_sum_of_injOn
              (fun c ↦ (c.factorization q, c / q ^ c.factorization q)) ?_ ?_ ?_ ?_
            · intro c _ c' _ h
              simp only [Prod.mk.injEq] at h
              calc c = q ^ c.factorization q * (c / q ^ c.factorization q) :=
                    (Nat.ordProj_mul_ordCompl_eq_self c q).symm
                _ = q ^ c'.factorization q * (c' / q ^ c'.factorization q) := by rw [h.2, h.1]
                _ = c' := Nat.ordProj_mul_ordCompl_eq_self c' q
            · intro t ht
              obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
              obtain ⟨hc, hcP⟩ := mem_filter.mp hc
              obtain ⟨hc1, hcN⟩ := mem_Icc.mp hc
              have hc0 : c ≠ 0 := by omega
              refine mem_product.mpr ⟨mem_range.mpr ?_, mem_filter.mpr
                ⟨mem_Icc.mpr ⟨Nat.ordCompl_pos q hc0, (Nat.ordCompl_le c q).trans hcN⟩, ?_⟩⟩
              · have h1 : q ^ c.factorization q ≤ N := (Nat.ordProj_le q hc0).trans hcN
                have h2 : c.factorization q < q ^ c.factorization q := Nat.lt_pow_self hq.one_lt
                omega
              · intro p hp
                obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
                have hpc : p ∣ c := hpd.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd c q))
                have hne : p ≠ q := by
                  rintro rfl
                  exact Nat.not_dvd_ordCompl hq hc0 hpd
                exact (mem_insert.mp (hcP (Nat.mem_primeFactors.mpr ⟨hpp, hpc, hc0⟩))).resolve_left
                  hne
            · intro c hc
              have hc0 : c ≠ 0 := by
                have := (mem_Icc.mp (mem_filter.mp hc).1).1
                omega
              have := hmul _ _ ((Nat.coprime_ordCompl hq hc0).pow_left (c.factorization q))
              rw [Nat.ordProj_mul_ordCompl_eq_self] at this
              exact this.le
            · intro x _ _
              exact mul_nonneg (h0 _) (h0 _)
        _ = (∑ e ∈ range (N + 1), F (q ^ e)) *
              ∑ c ∈ (Icc 1 N).filter (fun c ↦ c.primeFactors ⊆ P), F c := by
            rw [sum_product, sum_mul_sum]
        _ ≤ (∑ e ∈ range (N + 1), F (q ^ e)) * ∏ p ∈ P, ∑ e ∈ range (N + 1), F (p ^ e) :=
            mul_le_mul_of_nonneg_left ih (sum_nonneg fun _ _ ↦ h0 _)
  have hfil : (Icc 1 N).filter (fun c ↦ c.primeFactors ⊆ Nat.primesLE N) = Icc 1 N := by
    refine filter_true_of_mem fun c hc p hp ↦ ?_
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hc).2,
      Nat.prime_of_mem_primeFactors hp⟩
  have := key (Nat.primesLE N) fun p hp ↦ Nat.prime_of_mem_primesLE hp
  rwa [hfil] at this

-- `∑_{p ≤ N} 1 / (p (p - 1)) ≤ 1 - 1 / N`, by telescoping.
private theorem sum_primesLE_inv_mul_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 - 1 / N := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h1 : Nat.primesLE 1 = ∅ := by
      ext p
      simp only [Nat.mem_primesLE, Finset.notMem_empty, iff_false, not_and]
      intro h hp
      exact absurd (hp.two_le.trans h) (by norm_num)
    simp [h1]
  | succ N hN ih =>
    have hsplit : ∀ f : ℕ → ℝ, ∑ p ∈ Nat.primesLE (N + 1), f p =
        ∑ p ∈ Nat.primesLE N, f p + if (N + 1).Prime then f (N + 1) else 0 := fun f ↦ by
      rw [Nat.primesLE_eq_filter_range, Nat.primesLE_eq_filter_range, sum_filter, sum_filter,
        sum_range_succ]
    rw [hsplit]
    push_cast
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hNne : (N : ℝ) ≠ 0 := hN0.ne'
    have e : 1 / (((N : ℝ) + 1) * ((N : ℝ) + 1 - 1)) = 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) := by
      rw [show (N : ℝ) + 1 - 1 = N by ring]
      field_simp
      ring
    split_ifs
    · rw [e]
      linarith
    · have : 0 ≤ 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) := by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le hN0 (by linarith)
      linarith

-- The local factor at a prime `p` of the Euler product for `c ↦ [gcd(c, n) = 1] w(c) / c`.
private theorem sum_local_le (n : ℕ) {G : Finset ℕ} (hG : ∀ p ∈ G, p.Prime) {p : ℕ}
    (hp : p.Prime) (N : ℕ) :
    ∑ e ∈ range (N + 1), (if (p ^ e).Coprime n then wt G (p ^ e) / ((p ^ e : ℕ) : ℝ) else 0) ≤
      (p : ℝ) / ((p : ℝ) - 1) * (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) *
        (if p ∣ n then 1 - 1 / (p : ℝ) else 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  rw [sum_range_succ']
  simp only [pow_zero, Nat.coprime_one_left_eq_true, ite_true, wt_one hG, Nat.cast_one,
    div_one]
  split_ifs with hpn
  · have hz : ∀ e ∈ range N, (if (p ^ (e + 1)).Coprime n then
        wt G (p ^ (e + 1)) / ((p ^ (e + 1) : ℕ) : ℝ) else 0) = 0 := by
      intro e _
      rw [ite_eq_right_iff]
      intro h
      exfalso
      revert h
      rw [Nat.coprime_pow_left_iff (Nat.succ_pos e), Nat.Prime.coprime_iff_not_dvd hp]
      exact not_not.mpr hpn
    rw [sum_eq_zero hz, zero_add]
    have e : (p : ℝ) / ((p : ℝ) - 1) * (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) * (1 - 1 / (p : ℝ)) =
        1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp
    rw [e]
    have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by positivity
    linarith
  · have hcop : ∀ e, (p ^ e).Coprime n := fun e ↦
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn).pow_left e
    have hterm : ∀ e ∈ range N, (if (p ^ (e + 1)).Coprime n then
        wt G (p ^ (e + 1)) / ((p ^ (e + 1) : ℕ) : ℝ) else 0) ≤
          (p : ℝ) / ((p : ℝ) - 1) * (1 / (p : ℝ)) * (1 / (p : ℝ)) ^ e := by
      intro e _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hcop _) h]
      have hw := wt_mul_pow_le hG 1 hp (e + 1)
      rw [one_mul, wt_one hG, one_mul] at hw
      rw [show (p : ℝ) / ((p : ℝ) - 1) * (1 / (p : ℝ)) * (1 / (p : ℝ)) ^ e =
        (p : ℝ) / ((p : ℝ) - 1) / ((p ^ (e + 1) : ℕ) : ℝ) by
          push_cast
          rw [pow_succ, one_div_pow]
          field_simp]
      exact div_le_div_of_nonneg_right hw (by positivity)
    have hgeom : ∑ e ∈ range N, (1 / (p : ℝ)) ^ e ≤ 1 / (1 - 1 / (p : ℝ)) := by
      have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) (x := 1 / (p : ℝ)) (by positivity)
        (by rw [div_lt_one hp0]; linarith)
      rwa [← range_eq_Ico, pow_zero] at h
    have hsum := sum_le_sum hterm
    rw [← mul_sum] at hsum
    have hc : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) * (1 / (p : ℝ)) := by positivity
    have h3 := mul_le_mul_of_nonneg_left hgeom hc
    have e : 1 + (p : ℝ) / ((p : ℝ) - 1) * (1 / (p : ℝ)) * (1 / (1 - 1 / (p : ℝ))) =
        (p : ℝ) / ((p : ℝ) - 1) * (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) * 1 := by
      have : (1 : ℝ) - 1 / p = ((p : ℝ) - 1) / p := by field_simp
      rw [this]
      field_simp
      ring
    linarith

/-- **Weighted sieve bound for integers coprime to $n$.** There is a constant $C > 0$ such that for
every natural number $n \ne 0$, every finite set $G$ of primes and every $N \ge 1$,
$$\sum_{\substack{1 \le c \le N \\ \gcd(c, n) = 1}} \prod_{p \in G,\ p \mid c} \frac{p}{p - 1}
\le C N \prod_{p \mid n,\ p \le N} \left(1 - \frac1p\right),$$
the last product running over the primes $p \le N$ dividing $n$ (the sieve step of
Pollington–Vaughan, Mathematika 37 (1990), pp. 195–196). -/
theorem sum_coprime_prod_div_sub_one_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → ∀ G : Finset ℕ, (∀ p ∈ G, p.Prime) →
      ∀ N : ℕ, 1 ≤ N →
        ∑ c ∈ (Finset.Icc 1 N).filter (fun c ↦ Nat.Coprime c n),
            ∏ p ∈ G.filter (fun p ↦ p ∣ c), ((p : ℝ) / ((p : ℝ) - 1)) ≤
          C * N * ∏ p ∈ n.primeFactors.filter (fun p ↦ p ≤ N), (1 - 1 / (p : ℝ)) := by
  obtain ⟨CM, hCM, hM⟩ := prod_primesLE_div_sub_one_le_mul_log
  have hK : 0 < 2 * Real.log 4 + 9 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    linarith
  refine ⟨(2 * Real.log 4 + 9) * CM * Real.exp 1 + 1, by positivity,
    fun n hn G hG N hN ↦ ?_⟩
  set S := (Icc 1 N).filter (fun c ↦ c.Coprime n)
  have hLHS : ∑ c ∈ S, ∏ p ∈ G.filter (fun p ↦ p ∣ c), ((p : ℝ) / ((p : ℝ) - 1)) =
      ∑ c ∈ S, wt G c := sum_congr rfl fun c _ ↦ prod_filter _ _
  rw [hLHS]
  set P := ∏ p ∈ n.primeFactors.filter (fun p ↦ p ≤ N), (1 - 1 / (p : ℝ))
  have hP0 : 0 ≤ P := prod_nonneg fun p hp ↦ by
    have : (1 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_le
    have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact this
    linarith
  have hC0 : 0 ≤ (2 * Real.log 4 + 9) * CM * Real.exp 1 := by positivity
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have hS : S = {1} := by
      simp only [S, Icc_self, filter_singleton, Nat.coprime_one_left_eq_true, ite_true]
    have hP : P = 1 := by
      refine prod_eq_one fun p hp ↦ ?_
      obtain ⟨hp, hp1⟩ := mem_filter.mp hp
      exact absurd ((Nat.prime_of_mem_primeFactors hp).two_le.trans hp1) (by norm_num)
    rw [hS, hP, sum_singleton, wt_one hG]
    push_cast
    linarith
  · have hN2 : 2 ≤ N := hN2
    have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hA := log_mul_sum_wt_le n hG hN
    -- The Euler product step.
    set F : ℕ → ℝ := fun c ↦ if c.Coprime n then wt G c / c else 0 with hF
    have hF0 : ∀ c, 0 ≤ F c := fun c ↦ by
      simp only [F]
      split_ifs
      · exact div_nonneg (zero_le_one.trans (one_le_wt hG c)) (Nat.cast_nonneg c)
      · exact le_rfl
    have hF1 : F 1 = 1 := by simp [F, wt_one hG]
    have hFmul : ∀ a b, a.Coprime b → F (a * b) = F a * F b := by
      intro a b hab
      simp only [F, Nat.coprime_mul_iff_left, wt_mul hG hab, Nat.cast_mul]
      split_ifs <;> first | exact mul_div_mul_comm _ _ _ _ | simp_all
    have hE := sum_Icc_le_prod_primesLE F hF0 hF1 hFmul N
    have hSF : ∑ c ∈ S, wt G c / c = ∑ c ∈ Icc 1 N, F c := by
      rw [sum_filter]
    have hloc : ∏ p ∈ Nat.primesLE N, ∑ e ∈ range (N + 1), F (p ^ e) ≤
        ∏ p ∈ Nat.primesLE N, ((p : ℝ) / ((p : ℝ) - 1) *
          (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) * (if p ∣ n then 1 - 1 / (p : ℝ) else 1)) :=
      prod_le_prod₀ (fun p _ ↦ sum_nonneg fun e _ ↦ hF0 _)
        fun p hp ↦ sum_local_le n hG (Nat.prime_of_mem_primesLE hp) N
    rw [prod_mul_distrib, prod_mul_distrib] at hloc
    have hite : ∏ p ∈ Nat.primesLE N, (if p ∣ n then 1 - 1 / (p : ℝ) else 1) = P := by
      rw [← prod_filter]
      refine prod_congr ?_ fun _ _ ↦ rfl
      ext p
      simp only [mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
      tauto
    have hδ : ∏ p ∈ Nat.primesLE N, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ Real.exp 1 := by
      calc ∏ p ∈ Nat.primesLE N, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)))
          ≤ ∏ p ∈ Nat.primesLE N, Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
            refine prod_le_prod₀ (fun p hp ↦ ?_) fun p _ ↦ ?_
            · have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
              have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
                apply div_nonneg zero_le_one
                exact mul_nonneg (by linarith) (by linarith)
              linarith
            · rw [add_comm]
              exact Real.add_one_le_exp _
        _ = Real.exp (∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
            (Real.exp_sum _ _).symm
        _ ≤ Real.exp 1 := by
            refine Real.exp_le_exp.mpr ?_
            have := sum_primesLE_inv_mul_le (N := N) (by omega)
            have : 0 ≤ 1 / (N : ℝ) := by positivity
            linarith
    have hδ0 : 0 ≤ ∏ p ∈ Nat.primesLE N, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
      prod_nonneg fun p hp ↦ by
        have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
        have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          apply div_nonneg zero_le_one
          exact mul_nonneg (by linarith) (by linarith)
        linarith
    have hMN := hM N hN2
    have hg0 : 0 ≤ ∏ p ∈ Nat.primesLE N, ((p : ℝ) / ((p : ℝ) - 1)) :=
      prod_nonneg fun p hp ↦ by
        have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
        exact div_nonneg (by linarith) (by linarith)
    have hB : ∑ c ∈ S, wt G c / c ≤ CM * Real.log N * Real.exp 1 * P := by
      rw [hSF]
      refine hE.trans (hloc.trans ?_)
      rw [hite]
      gcongr
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hmain : Real.log N * ∑ c ∈ S, wt G c ≤
        Real.log N * ((2 * Real.log 4 + 9) * CM * Real.exp 1 * N * P) := by
      calc Real.log N * ∑ c ∈ S, wt G c
          ≤ (2 * Real.log 4 + 9) * N * ∑ c ∈ S, wt G c / c := hA
        _ ≤ (2 * Real.log 4 + 9) * N * (CM * Real.log N * Real.exp 1 * P) := by gcongr
        _ = Real.log N * ((2 * Real.log 4 + 9) * CM * Real.exp 1 * N * P) := by ring
    have h := le_of_mul_le_mul_left hmain hlog
    have : 0 ≤ (N : ℝ) * P := mul_nonneg hN0 hP0
    nlinarith

end MathlibExt.NumberTheory.DuffinSchaeffer
