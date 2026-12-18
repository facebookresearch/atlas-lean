/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Defs
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Arith
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Basic
import Mathlib.Tactic

/-!
# Maynard's `y^{(m)}` in terms of `y`

The algebraic part of the proof of Lemma 5.3 of J. Maynard, *Small gaps between primes*
(arXiv:1311.4600): for `r` in the box with `∏ rᵢ` squarefree and `r_m = 1`,
`y_r^{(m)} = (∏_{i ≠ m} sieveG(rᵢ) rᵢ / φ(rᵢ)²) ∑_{a ≤ M} y_{r_1, …, a, …, r_k} / φ(a)` up to
an error at most `k y_max (∏_{i ≠ m} sieveG(rᵢ) rᵢ / φ(rᵢ)²) T σ_D σ^k`, with
`T = ∑_{u ≤ M, (u, W) = 1} μ(u)²/φ(u)`, `σ = ∑_{s ≤ M} μ(s)²/φ(s)²` and `σ_D` the part of `σ`
over `s > 1` with all prime factors above `D`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset

variable {k M W : ℕ} {y : (Fin k → ℕ) → ℝ}

/-- `μ(n) n / φ(n)` as a real-valued multiplicative arithmetic function. -/
private noncomputable def mobIdTotAF : ArithmeticFunction ℝ :=
  ⟨fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ) * n / (n.totient : ℝ), by simp⟩

private theorem isMultiplicative_mobIdTotAF : mobIdTotAF.IsMultiplicative := by
  refine ⟨by simp [mobIdTotAF], fun {m n} h => ?_⟩
  simp only [mobIdTotAF, ArithmeticFunction.coe_mk,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h, Nat.totient_mul h]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- `μ(n) / φ(n)` as a real-valued multiplicative arithmetic function. -/
private noncomputable def mobTotAF : ArithmeticFunction ℝ :=
  ⟨fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n.totient : ℝ), by simp⟩

private theorem isMultiplicative_mobTotAF : mobTotAF.IsMultiplicative := by
  refine ⟨by simp [mobTotAF], fun {m n} h => ?_⟩
  simp only [mobTotAF, ArithmeticFunction.coe_mk,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h, Nat.totient_mul h]
  push_cast
  rw [mul_div_mul_comm]

/-- `∑_{e ∣ n} μ(e) e / φ(e) = μ(n) / φ(n)` for squarefree `n` (Maynard, proof of
Lemma 5.3). -/
private theorem sum_divisors_moebius_mul_div_totient {n : ℕ} (hn : Squarefree n) :
    ∑ e ∈ n.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) * e / (e.totient : ℝ) =
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n.totient : ℝ) := by
  have h1 := isMultiplicative_mobIdTotAF.prodPrimeFactors_one_add_of_squarefree hn
  have h2 : mobTotAF n = ∏ p ∈ n.primeFactors, mobTotAF p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
    exact isMultiplicative_mobTotAF.map_prod_of_prime _
      fun p hp => Nat.prime_of_mem_primeFactors hp
  change ∑ e ∈ n.divisors, mobIdTotAF e = mobTotAF n
  rw [← h1, h2]
  refine prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  simp only [mobIdTotAF, mobTotAF, ArithmeticFunction.coe_mk,
    ArithmeticFunction.moebius_apply_prime hp', Nat.totient_prime hp']
  have : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
  rw [Nat.cast_sub hp'.one_le, Nat.cast_one]
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- `μ(n) n / φ(n)` is multiplicative over coprime pairs. -/
private theorem moebius_mul_div_totient_mul {a b : ℕ} (h : Nat.Coprime a b) :
    ((ArithmeticFunction.moebius (a * b) : ℤ) : ℝ) * ((a * b : ℕ) : ℝ) /
        ((a * b).totient : ℝ) =
      (((ArithmeticFunction.moebius a : ℤ) : ℝ) * a / (a.totient : ℝ)) *
        (((ArithmeticFunction.moebius b : ℤ) : ℝ) * b / (b.totient : ℝ)) :=
  isMultiplicative_mobIdTotAF.map_mul_of_coprime h

/-- `∑_{x ≤ M, r ∣ x ∣ a} μ(x) x / φ(x) = [r ∣ a] (μ(r) r / φ(r)) (μ(a/r) / φ(a/r))` for squarefree
`a ∈ [1, M]`. -/
private theorem sum_between_mobIdTot {r a : ℕ} (ha : a ∈ Icc 1 M) (hsq : Squarefree a) :
    ∑ x ∈ (Icc 1 M).filter (fun x => r ∣ x ∧ x ∣ a),
        ((ArithmeticFunction.moebius x : ℤ) : ℝ) * x / (x.totient : ℝ) =
      if r ∣ a then (((ArithmeticFunction.moebius r : ℤ) : ℝ) * r / (r.totient : ℝ)) *
        (((ArithmeticFunction.moebius (a / r) : ℤ) : ℝ) / ((a / r).totient : ℝ)) else 0 := by
  rw [mem_Icc] at ha
  have ha0 : a ≠ 0 := by omega
  have hset : (Icc 1 M).filter (fun x => r ∣ x ∧ x ∣ a) = a.divisors.filter (r ∣ ·) := by
    ext x
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨⟨h2, ha0⟩, h1⟩
    · rintro ⟨⟨h2, -⟩, h1⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h2 (by omega), (Nat.le_of_dvd (by omega) h2).trans ha.2⟩,
        h1, h2⟩
  rw [hset]
  by_cases hra : r ∣ a
  · rw [ite_eq_left hra, sum_divisors_filter_dvd hra ha0]
    have hcop : Nat.Coprime r (a / r) := by
      apply Nat.coprime_of_squarefree_mul
      rwa [Nat.mul_div_cancel' hra]
    have hb : Squarefree (a / r) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hra)
    rw [sum_congr rfl fun e he => moebius_mul_div_totient_mul
      (Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors he) hcop), ← mul_sum,
      sum_divisors_moebius_mul_div_totient hb]
  · have hempty : a.divisors.filter (r ∣ ·) = ∅ := by
      ext x
      simp only [mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨hxa, -⟩ hrx
      exact hra (hrx.trans hxa)
    rw [hempty, ite_eq_right hra, sum_empty]

/-- Maynard's `y^{(m)}` in terms of `y` (algebraic part of Lemma 5.3). Let `y` be supported
relative to `M` and `W` (`IsSieveSupported`), let every prime `p ≤ D` divide `W`, and let
`|y_r| ≤ y_max` for all `r`. Then for `r ∈ sieveBox k M` with `∏ rᵢ` squarefree and `r_m = 1`,
`|y_r^{(m)} - c_r ∑_{1 ≤ a ≤ M} y_{r[m ↦ a]} / φ(a)| ≤ k y_max c_r T σ_D σ^k`, where
`y_r^{(m)} = sieveYm M m y r`, `c_r = ∏_{i ≠ m} sieveG(rᵢ) rᵢ / φ(rᵢ)²`,
`T = sumInvTotientCoprime M W`, `σ_D = sumInvTotientSqTail M D` and `σ = sumInvTotientSq M`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), Lemma 5.3 and its proof, (5.28)–(5.32), with `D` in the role of `D₀`; the
explicit error bound is derived here, and the product `c_r` is kept rather than replaced by
`1 + O(D₀⁻¹)`. -/
theorem abs_sieveYm_sub_le (hy : IsSieveSupported M W y) {D : ℕ}
    (hD : ∀ p, p.Prime → p ≤ D → p ∣ W) {ymax : ℝ} (hymax : ∀ r, |y r| ≤ ymax) {m : Fin k}
    {r : Fin k → ℕ} (hr : r ∈ sieveBox k M) (hrsq : Squarefree (∏ i, r i)) (hrm : r m = 1) :
    |sieveYm M m y r -
        (∏ i ∈ univ.erase m, sieveG (r i) * r i / ((r i).totient : ℝ) ^ 2) *
          ∑ a ∈ Icc 1 M, y (Function.update r m a) / (a.totient : ℝ)| ≤
      (k : ℝ) * ymax * (∏ i ∈ univ.erase m, sieveG (r i) * r i / ((r i).totient : ℝ) ^ 2) *
        sumInvTotientCoprime M W * sumInvTotientSqTail M D * sumInvTotientSq M ^ k := by
  set c := ∏ i ∈ univ.erase m, sieveG (r i) * r i / ((r i).totient : ℝ) ^ 2 with hc
  set T : (Fin k → ℕ) → ℝ := fun a => y a / ((a m).totient : ℝ) * c *
    ∏ i ∈ univ.erase m, (if r i ∣ a i then
      ((ArithmeticFunction.moebius (a i / r i) : ℤ) : ℝ) / ((a i / r i).totient : ℝ) ^ 2
      else 0) with hT
  have hr' := mem_sieveBox.1 hr
  have hr0 : ∀ i, r i ≠ 0 := fun i => by have := (hr' i).1; omega
  have hM : 1 ≤ M := (hr' m).1.trans (hr' m).2
  have hymax0 : 0 ≤ ymax := (abs_nonneg _).trans (hymax 0)
  have hc0 : 0 ≤ c := prod_nonneg fun i _ =>
    div_nonneg (mul_nonneg (sieveG_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)
  have hrsqi : ∀ i, Squarefree (r i) := squarefree_of_squarefree_prod hrsq
  -- the exact formula
  have hYm : sieveYm M m y r = ∑ a ∈ sieveBox k M, T a := by
    set F : (Fin k → ℕ) → ℝ := fun a => y a / ∏ i, ((a i).totient : ℝ) with hF
    set Ψ : ℕ → ℝ := fun x => ((ArithmeticFunction.moebius x : ℤ) : ℝ) * x / (x.totient : ℝ)
      with hΨ
    have e1 : ∀ d ∈ sieveBox k M, sieveLambda M y d / ∏ i, ((d i).totient : ℝ) =
        ∑ a ∈ sieveBox k M, if ∀ i, d i ∣ a i then (∏ i, Ψ (d i)) * F a else 0 := by
      intro d _
      unfold sieveLambda
      rw [mul_div_right_comm, ← prod_div_distrib, mul_sum, sum_filter]
    unfold sieveYm
    set P := ∏ i, ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) * sieveG (r i) with hP
    have e2 : ∑ d ∈ sieveBox k M with (∀ i, r i ∣ d i) ∧ d m = 1,
          sieveLambda M y d / ∏ i, ((d i).totient : ℝ) =
        ∑ a ∈ sieveBox k M, F a * ∏ i, ∑ x ∈ (Icc 1 M).filter
          (fun x => r i ∣ x ∧ x ∣ a i ∧ (i = m → x = 1)), Ψ x := by
      rw [sum_filter, sum_congr rfl fun d hd => by rw [e1 d hd]]
      simp_rw [ite_sum_zero]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_filter_sieveBox_prod (fun i x => r i ∣ x ∧ x ∣ a i ∧ (i = m → x = 1)) (fun _ => Ψ),
        mul_sum, sum_filter]
      refine sum_congr rfl fun d _ => ?_
      by_cases h1 : (∀ i, r i ∣ d i) ∧ d m = 1
      · by_cases h2 : ∀ i, d i ∣ a i
        · rw [ite_eq_left h1, ite_eq_left h2,
            ite_eq_left fun i => ⟨h1.1 i, h2 i, fun him => him ▸ h1.2⟩]
          ring
        · rw [ite_eq_left h1, ite_eq_right h2,
            ite_eq_right fun h => h2 fun i => (h i).2.1]
      · rw [ite_eq_right h1, ite_eq_right fun h => h1 ⟨fun i => (h i).1, (h m).2.2 rfl⟩]
    rw [e2, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    by_cases hya : y a = 0
    · simp [hF, hT, hya]
    obtain ⟨-, hasq, hacop, -⟩ := hy a hya
    have ha' := mem_sieveBox.1 ha
    have hasqi : ∀ i, Squarefree (a i) := squarefree_of_squarefree_prod hasq
    have hai : ∀ i, a i ∈ Icc 1 M := fun i => mem_Icc.2 (ha' i)
    have hCm : ∑ x ∈ (Icc 1 M).filter (fun x => r m ∣ x ∧ x ∣ a m ∧ (m = m → x = 1)), Ψ x
        = 1 := by
      have : (Icc 1 M).filter (fun x => r m ∣ x ∧ x ∣ a m ∧ (m = m → x = 1)) = {1} := by
        ext x
        simp only [mem_filter, mem_Icc, mem_singleton, hrm, one_dvd, true_and, true_implies]
        constructor
        · rintro ⟨-, -, hx⟩; exact hx
        · rintro rfl; exact ⟨⟨le_rfl, hM⟩, one_dvd _, rfl⟩
      rw [this, sum_singleton]
      simp [hΨ]
    have hCi : ∀ i ∈ univ.erase m,
        ∑ x ∈ (Icc 1 M).filter (fun x => r i ∣ x ∧ x ∣ a i ∧ (i = m → x = 1)), Ψ x =
          if r i ∣ a i then Ψ (r i) *
            (((ArithmeticFunction.moebius (a i / r i) : ℤ) : ℝ) / ((a i / r i).totient : ℝ))
          else 0 := by
      intro i hi
      have him : i ≠ m := ne_of_mem_erase hi
      rw [← sum_between_mobIdTot (hai i) (hasqi i)]
      refine sum_congr (filter_congr fun x _ => ?_) fun _ _ => rfl
      simp [him]
    rw [← mul_prod_erase _ _ (mem_univ m), hCm, one_mul]
    rw [hP, ← mul_prod_erase _ _ (mem_univ m), hrm]
    simp only [hF, hT]
    rw [← mul_prod_erase univ (fun i => ((a i).totient : ℝ)) (mem_univ m)]
    rw [prod_congr rfl hCi]
    simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, sieveG_one, one_mul]
    have key : ∀ i ∈ univ.erase m,
        ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) * sieveG (r i) *
            (if r i ∣ a i then Ψ (r i) *
              (((ArithmeticFunction.moebius (a i / r i) : ℤ) : ℝ) / ((a i / r i).totient : ℝ))
            else 0) / ((a i).totient : ℝ) =
          sieveG (r i) * r i / ((r i).totient : ℝ) ^ 2 *
            (if r i ∣ a i then
              ((ArithmeticFunction.moebius (a i / r i) : ℤ) : ℝ) / ((a i / r i).totient : ℝ) ^ 2
            else 0) := by
      intro i _
      by_cases hra : r i ∣ a i
      · rw [ite_eq_left hra, ite_eq_left hra]
        have hcop : Nat.Coprime (r i) (a i / r i) := by
          apply Nat.coprime_of_squarefree_mul
          rw [Nat.mul_div_cancel' hra]; exact hasqi i
        have hai' : a i = r i * (a i / r i) := (Nat.mul_div_cancel' hra).symm
        have hb0 : a i / r i ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hai'; have := (ha' i).1; omega
        have hφa : ((a i).totient : ℝ) = (r i).totient * (a i / r i).totient := by
          conv_lhs => rw [hai']
          rw [Nat.totient_mul hcop, Nat.cast_mul]
        have h1 : ((r i).totient : ℝ) ≠ 0 :=
          (Nat.cast_pos.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero (hr0 i)))).ne'
        have h2 : ((a i / r i).totient : ℝ) ≠ 0 :=
          (Nat.cast_pos.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero hb0))).ne'
        have hmu := congrArg (Int.cast : ℤ → ℝ)
          (ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hrsqi i))
        push_cast at hmu
        rw [hφa, hΨ]
        field_simp
        linear_combination (sieveG (r i) * r i *
          ((ArithmeticFunction.moebius (a i / r i) : ℤ) : ℝ)) * hmu
      · rw [ite_eq_right hra, ite_eq_right hra]; simp
    have hφm : ((a m).totient : ℝ) ≠ 0 :=
      (Nat.cast_pos.2 (Nat.totient_pos.2 (by have := (ha' m).1; omega))).ne'
    have hprod : ∏ i ∈ univ.erase m,
        ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) * sieveG (r i) *
            (if r i ∣ a i then Ψ (r i) *
              (((ArithmeticFunction.moebius (a i / r i) : ℤ) : ℝ) / ((a i / r i).totient : ℝ))
            else 0) / ((a i).totient : ℝ) =
        c * ∏ i ∈ univ.erase m, (if r i ∣ a i then
              ((ArithmeticFunction.moebius (a i / r i) : ℤ) : ℝ) / ((a i / r i).totient : ℝ) ^ 2
            else 0) := by
      rw [prod_congr rfl key, prod_mul_distrib]
    conv_rhs => rw [mul_assoc, ← hprod, prod_div_distrib, prod_mul_distrib]
    field_simp
  -- the main term
  have hmain : ∑ a ∈ sieveBox k M with (∀ i ∈ univ.erase m, a i = r i), T a =
      c * ∑ x ∈ Icc 1 M, y (Function.update r m x) / (x.totient : ℝ) := by
    rw [mul_sum]
    symm
    refine sum_nbij' (fun x => Function.update r m x) (fun a => a m) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_filter]
      refine ⟨mem_sieveBox.2 fun i => ?_, fun i hi => ?_⟩
      · by_cases him : i = m
        · subst him; rw [Function.update_self]; exact mem_Icc.1 hx
        · rw [Function.update_of_ne him]; exact hr' i
      · rw [Function.update_of_ne (ne_of_mem_erase hi)]
    · intro a ha
      rw [mem_filter] at ha
      exact mem_Icc.2 (mem_sieveBox.1 ha.1 m)
    · intro x _
      simp
    · intro a ha
      rw [mem_filter] at ha
      funext i
      by_cases him : i = m
      · subst him; simp
      · rw [Function.update_of_ne him, ha.2 i (mem_erase.2 ⟨him, mem_univ i⟩)]
    · intro x _
      simp only [hT, Function.update_self]
      rw [prod_eq_one fun i hi => ?_]
      · ring
      rw [Function.update_of_ne (ne_of_mem_erase hi), ite_eq_left dvd_rfl,
        Nat.div_self (Nat.pos_of_ne_zero (hr0 i))]
      simp
  -- the error terms
  set f : Fin k → Fin k → ℕ → ℝ := fun j i x =>
    if i = m then (if Nat.Coprime x W then
      ((ArithmeticFunction.moebius x : ℤ) : ℝ) ^ 2 / (x.totient : ℝ) else 0)
    else if i = j then (if 2 ≤ x ∧ ∀ q ∈ x.primeFactors, D < q then
      ((ArithmeticFunction.moebius x : ℤ) : ℝ) ^ 2 / (x.totient : ℝ) ^ 2 else 0)
    else ((ArithmeticFunction.moebius x : ℤ) : ℝ) ^ 2 / (x.totient : ℝ) ^ 2 with hf
  have hf0 : ∀ j i x, 0 ≤ f j i x := fun j i x => by
    simp only [hf]; split_ifs <;> positivity
  set ψ : (Fin k → ℕ) → Fin k → ℕ := fun a i => if i = m then a i else a i / r i with hψ
  set G : (Fin k → ℕ) → ℝ := fun a => ∑ j ∈ univ.erase m, ymax * c * ∏ i, f j i (ψ a i)
    with hG
  have hG0 : ∀ a, 0 ≤ G a := fun a => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg hymax0 hc0) (prod_nonneg fun i _ => hf0 j i _)
  have hpt : ∀ a ∈ sieveBox k M, ¬ (∀ i ∈ univ.erase m, a i = r i) →
      |T a| ≤ if ∀ i ∈ univ.erase m, r i ∣ a i then G a else 0 := by
    intro a ha hn
    have ha' := mem_sieveBox.1 ha
    by_cases hdiv : ∀ i ∈ univ.erase m, r i ∣ a i
    · rw [ite_eq_left hdiv]
      push Not at hn
      obtain ⟨j, hj, hajr⟩ := hn
      have hjm : j ≠ m := ne_of_mem_erase hj
      refine le_trans ?_ (single_le_sum (f := fun j => ymax * c * ∏ i, f j i (ψ a i))
        (fun j _ => mul_nonneg (mul_nonneg hymax0 hc0) (prod_nonneg fun i _ => hf0 j i _)) hj)
      by_cases hya : y a = 0
      · simp only [hT, hya, zero_div, zero_mul, abs_zero]
        exact mul_nonneg (mul_nonneg hymax0 hc0) (prod_nonneg fun i _ => hf0 j i _)
      obtain ⟨-, hasq, hacop, -⟩ := hy a hya
      have hφm : (0 : ℝ) < ((a m).totient : ℝ) :=
        (Nat.cast_pos.2 (Nat.totient_pos.2 (by have := (ha' m).1; omega)))
      have hfm : f j m (ψ a m) = ((a m).totient : ℝ)⁻¹ := by
        have hμ := congrArg (Int.cast : ℤ → ℝ) (ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (squarefree_of_squarefree_prod hasq m))
        push_cast at hμ
        simp only [hf, hψ, ↓reduceIte, hμ, one_div]
        rw [ite_eq_left (Nat.coprime_fintype_prod_left_iff.mp hacop m)]
      have hfi : ∀ i ∈ univ.erase m, |if r i ∣ a i then
            ((ArithmeticFunction.moebius (a i / r i) : ℤ) : ℝ) / ((a i / r i).totient : ℝ) ^ 2
            else 0| ≤ f j i (ψ a i) := by
        intro i hi
        have him : i ≠ m := ne_of_mem_erase hi
        have hdi := hdiv i hi
        rw [ite_eq_left hdi, abs_div, abs_of_nonneg (sq_nonneg ((a i / r i).totient : ℝ)),
          ← Int.cast_abs, ArithmeticFunction.abs_moebius, ← ArithmeticFunction.moebius_sq,
          Int.cast_pow]
        simp only [hf, hψ, him, ↓reduceIte]
        by_cases hij : i = j
        · subst hij
          have hb1 : 1 ≤ a i / r i :=
            Nat.div_pos (Nat.le_of_dvd (ha' i).1 hdi) (Nat.pos_of_ne_zero (hr0 i))
          have hbne : a i / r i ≠ 1 := fun h1 => hajr (by
            have := Nat.mul_div_cancel' hdi
            rw [h1, mul_one] at this
            exact this.symm)
          have hprimes : ∀ q ∈ (a i / r i).primeFactors, D < q := fun q hq => by
            by_contra hle
            have hqW := hD q (Nat.prime_of_mem_primeFactors hq) (by omega)
            exact (Nat.prime_of_mem_primeFactors hq).one_lt.ne'
              (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left
                ((Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hdi))
                (Nat.coprime_fintype_prod_left_iff.mp hacop i)) hqW)
          rw [ite_eq_left (And.intro (by omega) hprimes)]
          simp
        · simp only [hij, ↓reduceIte, le_refl]
      calc |T a| = |y a| / ((a m).totient : ℝ) * c * ∏ i ∈ univ.erase m, |if r i ∣ a i then
            ((ArithmeticFunction.moebius (a i / r i) : ℤ) : ℝ) / ((a i / r i).totient : ℝ) ^ 2
            else 0| := by
            simp only [hT]
            rw [abs_mul, abs_mul, abs_div, abs_of_pos hφm, abs_of_nonneg hc0, abs_prod]
        _ ≤ ymax / ((a m).totient : ℝ) * c * ∏ i ∈ univ.erase m, f j i (ψ a i) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (hymax a) hφm.le) hc0)
              (prod_le_prod₀ (fun i _ => abs_nonneg _) hfi)
              (prod_nonneg fun i _ => abs_nonneg _) (mul_nonneg (div_nonneg hymax0 hφm.le) hc0)
        _ = ymax * c * ∏ i, f j i (ψ a i) := by
            rw [← mul_prod_erase univ (fun i => f j i (ψ a i)) (mem_univ m), hfm]
            ring
    · rw [ite_eq_right hdiv]
      push Not at hdiv
      obtain ⟨i, hi, hni⟩ := hdiv
      have : T a = 0 := by
        simp only [hT]
        rw [prod_eq_zero hi (ite_eq_right hni), mul_zero]
      rw [this, abs_zero]
  have hσ1 : 1 ≤ sumInvTotientSq M := by
    unfold sumInvTotientSq
    have := single_le_sum (f := fun s => ((ArithmeticFunction.moebius s : ℤ) : ℝ) ^ 2 /
      (s.totient : ℝ) ^ 2) (fun s _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
      (mem_Icc.2 ⟨le_rfl, hM⟩ : 1 ∈ Icc 1 M)
    simpa using this
  set Tφ := sumInvTotientCoprime M W
  set σD := sumInvTotientSqTail M D
  set σ := sumInvTotientSq M
  have hTφ0 : 0 ≤ Tφ := sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hσD0 : 0 ≤ σD := sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcount : ∀ j ∈ univ.erase m, ∏ i, ∑ x ∈ Icc 1 M, f j i x ≤ Tφ * σD * σ ^ k := by
    intro j hj
    have hjm : j ≠ m := ne_of_mem_erase hj
    have hsm : ∑ x ∈ Icc 1 M, f j m x = Tφ := by
      simp only [hf, ↓reduceIte]
      rw [← sum_filter]
      rfl
    have hsj : ∑ x ∈ Icc 1 M, f j j x = σD := by
      simp only [hf, hjm, ↓reduceIte]
      rw [← sum_filter]
      congr 1
      ext s
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨-, h2⟩, h3, h4⟩; exact ⟨⟨h3, h2⟩, h4⟩
      · rintro ⟨⟨h3, h2⟩, h4⟩; exact ⟨⟨by omega, h2⟩, h3, h4⟩
    have hsi : ∀ i ∈ (univ.erase m).erase j, ∑ x ∈ Icc 1 M, f j i x = σ := by
      intro i hi
      have hij : i ≠ j := ne_of_mem_erase hi
      have him : i ≠ m := ne_of_mem_erase (mem_of_mem_erase hi)
      simp only [hf, him, hij, ↓reduceIte]
      rfl
    rw [← mul_prod_erase _ _ (mem_univ m), ← mul_prod_erase _ _ hj, hsm, hsj,
      prod_congr rfl hsi, prod_const, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hσ1 ?_) (mul_nonneg hTφ0 hσD0)
    calc ((univ.erase m).erase j).card ≤ (univ : Finset (Fin k)).card :=
          card_le_card ((erase_subset _ _).trans (erase_subset _ _))
      _ = k := by rw [card_univ, Fintype.card_fin]
  have hinj : Set.InjOn ψ ((sieveBox k M).filter fun a => ∀ i ∈ univ.erase m, r i ∣ a i) := by
    intro a ha b hb hab
    rw [coe_filter] at ha hb
    funext i
    have := congrFun hab i
    by_cases him : i = m
    · simpa [hψ, him] using this
    · simp only [hψ, him, ↓reduceIte] at this
      exact (Nat.div_left_inj (ha.2 i (mem_erase.2 ⟨him, mem_univ i⟩))
        (hb.2 i (mem_erase.2 ⟨him, mem_univ i⟩))).1 this
  have himg : ((sieveBox k M).filter fun a => ∀ i ∈ univ.erase m, r i ∣ a i).image ψ ⊆
      sieveBox k M := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
    rw [mem_filter] at ha
    have ha' := mem_sieveBox.1 ha.1
    refine mem_sieveBox.2 fun i => ?_
    by_cases him : i = m
    · simp only [hψ, him, ↓reduceIte]; exact ha' m
    · simp only [hψ, him, ↓reduceIte]
      have hdi := ha.2 i (mem_erase.2 ⟨him, mem_univ i⟩)
      exact ⟨Nat.div_pos (Nat.le_of_dvd (ha' i).1 hdi) (Nat.pos_of_ne_zero (hr0 i)),
        (Nat.div_le_self _ _).trans (ha' i).2⟩
  have herr : ∑ a ∈ sieveBox k M with ¬ (∀ i ∈ univ.erase m, a i = r i), |T a| ≤
      (k : ℝ) * ymax * c * Tφ * σD * σ ^ k := by
    calc ∑ a ∈ sieveBox k M with ¬ (∀ i ∈ univ.erase m, a i = r i), |T a|
        ≤ ∑ a ∈ sieveBox k M with ¬ (∀ i ∈ univ.erase m, a i = r i),
            (if ∀ i ∈ univ.erase m, r i ∣ a i then G a else 0) :=
          sum_le_sum fun a ha => hpt a (mem_filter.1 ha).1 (mem_filter.1 ha).2
      _ ≤ ∑ a ∈ sieveBox k M, (if ∀ i ∈ univ.erase m, r i ∣ a i then G a else 0) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => by
            split_ifs
            · exact hG0 a
            · exact le_rfl
      _ = ∑ a ∈ (sieveBox k M).filter (fun a => ∀ i ∈ univ.erase m, r i ∣ a i), G a :=
          (sum_filter _ _).symm
      _ = ∑ j ∈ univ.erase m, ymax * c * ∑ a ∈ (sieveBox k M).filter
            (fun a => ∀ i ∈ univ.erase m, r i ∣ a i), ∏ i, f j i (ψ a i) := by
          simp only [hG]
          rw [sum_comm]
          simp_rw [mul_sum]
      _ ≤ ∑ j ∈ univ.erase m, ymax * c * ∏ i, ∑ x ∈ Icc 1 M, f j i x := by
          refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg hymax0 hc0)
          rw [← sum_image (f := fun b => ∏ i, f j i (b i)) hinj]
          refine (sum_le_sum_of_subset_of_nonneg himg
            fun b _ _ => prod_nonneg fun i _ => hf0 j i _).trans (le_of_eq ?_)
          rw [sieveBox, ← prod_univ_sum]
      _ ≤ ∑ j ∈ univ.erase m, ymax * c * (Tφ * σD * σ ^ k) :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hcount j hj) (mul_nonneg hymax0 hc0)
      _ = ((univ.erase m).card : ℝ) * (ymax * c * (Tφ * σD * σ ^ k)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (ymax * c * (Tφ * σD * σ ^ k)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (univ.erase m).card ≤ k := by
            rw [card_erase_of_mem (mem_univ m), card_univ, Fintype.card_fin]; omega
          exact_mod_cast this
      _ = (k : ℝ) * ymax * c * Tφ * σD * σ ^ k := by ring
  rw [hYm, ← sum_filter_add_sum_filter_not (sieveBox k M)
    (fun a => ∀ i ∈ univ.erase m, a i = r i), hmain, add_sub_cancel_left]
  exact (abs_sum_le_sum_abs _ _).trans herr

end MathlibExt.NumberTheory.MaynardSieve
