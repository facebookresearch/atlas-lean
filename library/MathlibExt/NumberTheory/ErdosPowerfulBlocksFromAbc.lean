/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The abc hypothesis, full-part definition, factorial-width definitions and problem
statements are adapted from Formal Conjectures (Wikipedia/ABC.lean and
ErdosProblems/367.lean, 935.lean and 393.lean), copyright 2025–2026
The Formal Conjectures Authors, licensed under the Apache License, Version 2.0.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.NumberTheory.Primorial
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Powerful parts of consecutive integers and factorial widths from the abc conjecture

Assuming the abc conjecture of Masser and Oesterlé, we bound the full parts of products
of consecutive integers and products of their full parts (Erdős #367 and #935).
A Pell equation construction establishes the corresponding unconditional lower bounds.
We also prove that the minimum width of a representation of a factorial as a product
of distinct positive integers tends to infinity (Erdős #393).

## References

* T. F. Bloom, Erdős Problems, Problem #367, https://www.erdosproblems.com/367.
* T. F. Bloom, Erdős Problems, Problem #935, https://www.erdosproblems.com/935.
* T. F. Bloom, Erdős Problems, Problem #393, https://www.erdosproblems.com/393.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosPowerfulBlocksFromAbc

open Filter Asymptotics UniqueFactorizationMonoid Finset
open scoped Nat

/-- The abc conjecture in its finite-exception form for positive triples. -/
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε) < c}.Finite

private lemma pairwise {a b : ℕ} (h : a.Coprime b) :
    ({a, b, a + b} : Set ℕ).Pairwise Nat.Coprime := by
  have hac := Nat.coprime_self_add_right.mpr h
  have hbc := Nat.coprime_add_self_right.mpr h.symm
  intro x hx y hy hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first
    | exact (hne rfl).elim
    | assumption
    | exact h.symm
    | exact hac.symm
    | exact hbc.symm

/-- The abc conjecture bounds `c = a + b` by the radical of `a * c`, the difference `b`,
and an arbitrarily small positive power of `c`. -/
theorem abc_gap_bound (habc : AbcConjecture) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c →
      (c : ℝ) ≤ K * (radical (a * c) : ℕ) * b * (c : ℝ) ^ δ := by
  obtain ⟨M, hM⟩ := (habc (δ / 3) (by positivity)).bddAbove
  let K := (M.2.2 : ℝ) + 1
  have hK : 1 ≤ K := by unfold K; simp
  have pk : 0 < K := by linarith
  refine ⟨K, hK, ?_⟩
  rintro a b _ ha hb rfl
  obtain ⟨x, y, hxy, hx, hy⟩ := Nat.exists_coprime a b
  let g := a.gcd b
  change a = x * g at hx
  change b = y * g at hy
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have px : 0 < x := Nat.pos_of_mul_pos_right (hx ▸ ha : 0 < x * g)
  have py : 0 < y := Nat.pos_of_mul_pos_right (hy ▸ hb : 0 < y * g)
  have hz : a + b = (x + y) * g := by rw [add_mul, ← hx, ← hy]
  have le : x + y ≤ a + b := hz.symm ▸ Nat.le_mul_of_pos_right _ hg
  let R := radical (x * y * (x + y))
  have pR : (1 : ℝ) ≤ R := by exact_mod_cast Nat.radical_pos _
  have pc : (1 : ℝ) ≤ (↑(a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a + b)
  have main : (↑(x + y : ℕ) : ℝ) ≤ K * R * (↑(a + b : ℕ) : ℝ) ^ δ := by
    by_cases h : (R : ℝ) ^ (1 + δ / 3) < ↑(x + y : ℕ)
    · have mem : (x, y, x + y) ∈ {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
          ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c ∧
          (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + δ / 3) < c} :=
        ⟨px, py, by omega, pairwise hxy, rfl,
          by simpa [R, Nat.radical_eq_prod_primeFactors] using h⟩
      have sm : x + y ≤ M.2.2 := (hM mem).2.2
      calc
        _ ≤ (M.2.2 : ℝ) := by exact_mod_cast sm
        _ ≤ K := by unfold K; linarith
        _ ≤ K * R := le_mul_of_one_le_right (by linarith) pR
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow pc hδ.le)
    · have rle : (R : ℝ) ≤ (↑(a + b : ℕ) : ℝ) ^ 3 := by
        suffices R ≤ (a + b) ^ 3 by exact_mod_cast this
        refine (Nat.radical_le_self_iff.mpr (by positivity : x * y * (x + y) ≠ 0)).trans ?_
        rw [show (a + b) ^ 3 = (a + b) * (a + b) * (a + b) by ring]
        gcongr <;> omega
      apply (le_of_not_gt h).trans
      rw [Real.rpow_add (by linarith : (0 : ℝ) < R), Real.rpow_one]
      have e : ((↑(a + b : ℕ) : ℝ) ^ 3) ^ (δ / 3) = (↑(a + b : ℕ) : ℝ) ^ δ := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        norm_num; ring_nf
      exact mul_le_mul (le_mul_of_one_le_left (by positivity) hK)
        ((Real.rpow_le_rpow (by positivity) rle (by positivity)).trans_eq e)
        (by positivity) (by positivity)
  have rd : R ≤ radical (a * (a + b)) * y := by
    apply Nat.le_of_dvd (mul_pos (Nat.radical_pos _) py)
    unfold R
    rw [mul_right_comm]
    have dv : x * (x + y) ∣ a * (a + b) := mul_dvd_mul (dvd_of_mul_right_eq g hx.symm)
      (dvd_of_mul_right_eq g hz.symm)
    exact radical_mul_dvd.trans
      (mul_dvd_mul (radical_dvd_radical dv (by positivity)) radical_dvd_self)
  calc
    _ = (↑(x + y : ℕ) : ℝ) * g := by exact_mod_cast hz
    _ ≤ K * R * (↑(a + b : ℕ) : ℝ) ^ δ * g := by gcongr
    _ ≤ K * (↑(radical (a * (a + b)) * y : ℕ) : ℝ) * (↑(a + b : ℕ) : ℝ) ^ δ * g := by gcongr
    _ = _ := by rw [Nat.cast_mul, show (b : ℝ) = y * (g : ℝ) by exact_mod_cast hy]; ring

noncomputable section

private def logDifference : ℕ → ℝ → ℝ
  | 0, x => - Real.log x
  | k + 1, x => logDifference k x - logDifference k (x + 1)

private def risingProduct (k : ℕ) (x : ℝ) := ∏ i ∈ range k, (x + i)

private lemma risingProduct_pos (k : ℕ) {x : ℝ} (h : 0 < x) : 0 < risingProduct k x :=
  prod_pos fun _ _ => by positivity

private lemma hasDerivAt_logDifference (k : ℕ) {x : ℝ} (h : 0 < x) :
    HasDerivAt (logDifference k) (-(k.factorial : ℝ) / risingProduct (k + 1) x) x := by
  induction k generalizing x with
  | zero =>
    simpa [logDifference, risingProduct, one_div, neg_div, Pi.neg_def] using
      (Real.hasDerivAt_log h.ne').neg
  | succ k ih =>
    have h1 := ih h
    have h2 := (ih (show 0 < x + 1 by positivity)).comp x ((hasDerivAt_id' x).add_const 1)
    rw [mul_one] at h2
    refine (h1.sub h2).congr_deriv ?_
    have eq : risingProduct (k + 1) x = risingProduct k (x + 1) * x := by
      unfold risingProduct
      rw [prod_range_succ']
      simp [add_comm, add_left_comm]
    have eq' : risingProduct (k + 1) (x + 1) = risingProduct k (x + 1) * (x + 1 + k) := by
      unfold risingProduct; rw [prod_range_succ]
    have eq'' : risingProduct (k + 1 + 1) x = risingProduct (k + 1) x * (x + 1 + k) := by
      unfold risingProduct; rw [prod_range_succ]; push_cast; ring
    rw [eq'', eq', eq, Nat.factorial_succ]
    push_cast
    have := risingProduct_pos k (show 0 < x + 1 by positivity)
    field_simp
    ring

private lemma logDifference_bound (k : ℕ) {x : ℝ} (h : 0 < x) :
    0 < logDifference (k + 1) x ∧ logDifference (k + 1) x * x ^ (k + 1) ≤ k.factorial := by
  obtain ⟨y, hy, e⟩ := exists_hasDerivAt_eq_slope (logDifference k)
    (fun y => -(k.factorial : ℝ) / risingProduct (k + 1) y) (show x < x + 1 by linarith)
    (fun z hz => (hasDerivAt_logDifference k (h.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hasDerivAt_logDifference k (h.trans hz.1))
  have p := risingProduct_pos (k + 1) (h.trans hy.1)
  have s : logDifference (k + 1) x = (k.factorial : ℝ) / risingProduct (k + 1) y := by
    simp only [add_sub_cancel_left, div_one, neg_div] at e
    rw [logDifference]; linarith
  rw [s]
  refine ⟨by positivity, ?_⟩
  have l : x ^ (k + 1) ≤ risingProduct (k + 1) y := by
    unfold risingProduct
    rw [← card_range (k + 1), ← prod_const]
    simp only [card_range]
    exact Finset.prod_le_prod₀ (fun _ _ => h.le) fun i _ => hy.1.le.trans (by simp)
  exact (mul_le_mul_of_nonneg_left l
    (by positivity : 0 ≤ (k.factorial : ℝ) / risingProduct (k + 1) y)).trans_eq
    (div_mul_cancel₀ _ p.ne')

end

/-- The product of the integers from `n` through `n + k`, inclusive. -/
def blockProduct (n k : ℕ) := ∏ i ∈ Icc n (n + k), i

lemma blockProduct_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < blockProduct n k :=
  prod_pos fun _i hi => hn.trans_le (mem_Icc.mp hi).1

private lemma logDifference_witness (k n : ℕ) (hn : 0 < n) :
    ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ a * c ∣ blockProduct n k ^ (2 ^ k) ∧
      Real.log c - Real.log a = logDifference k n := by
  induction k generalizing n with
  | zero => exact ⟨n, 1, hn, one_pos, by simp [blockProduct], by simp [logDifference]⟩
  | succ k ih =>
    obtain ⟨a, c, pa, pc, dv, e⟩ := ih n hn
    obtain ⟨b, f, pb, pf, dw, g⟩ := ih (n + 1) (by omega)
    refine ⟨a * f, c * b, by positivity, by positivity, ?_, ?_⟩
    · have u : blockProduct n k ∣ blockProduct n (k + 1) :=
        prod_dvd_prod_of_subset _ _ _ (Icc_subset_Icc le_rfl (by omega))
      have v : blockProduct (n + 1) k ∣ blockProduct n (k + 1) :=
        prod_dvd_prod_of_subset _ _ _ (Icc_subset_Icc (by omega) (by omega))
      rw [show a * f * (c * b) = (a * c) * (b * f) by ring, pow_succ, pow_mul, sq]
      exact mul_dvd_mul (dv.trans (pow_dvd_pow_of_dvd u _)) (dw.trans (pow_dvd_pow_of_dvd v _))
    · push_cast at g ⊢
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), logDifference]
      linarith

lemma blockProduct_le {n k : ℕ} (hn : k ≤ n) : blockProduct n k ≤ (2 * n) ^ (k + 1) := by
  calc
    _ ≤ ∏ _i ∈ Icc n (n + k), 2 * n := Finset.prod_le_prod fun i hi => by
      have := (mem_Icc.mp hi).2
      omega
    _ = _ := by rw [prod_const, Nat.card_Icc]; congr 1; omega

/-- For fixed `k ≥ 1`, the ratio of a consecutive product to its radical is eventually
less than `n ^ (1 + ε)` for every positive `ε`, assuming the abc conjecture. -/
theorem blockProduct_radical_bound (habc : AbcConjecture) {k : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (blockProduct n k : ℝ) < (radical (blockProduct n k) : ℕ) * (n : ℝ) ^ (1 + ε) := by
  let D : ℕ := 2 * (k + 1) * 2 ^ k
  let δ := (ε / 2) / D
  have hD : (0 : ℝ) < D := by unfold D; positivity
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K, hK, h⟩ := abc_gap_bound habc hd
  have pk : 0 < K := by linarith
  have L := (tendsto_rpow_atTop (half_pos he)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [L.eventually (eventually_gt_atTop ((2 : ℝ) ^ (k + 1) * K * k.factorial)),
    eventually_ge_atTop k, eventually_ge_atTop 2] with n large hn n2
  change (2 : ℝ) ^ (k + 1) * K * k.factorial < (n : ℝ) ^ (ε / 2) at large
  have pn : 0 < n := by omega
  have pn' : (0 : ℝ) < n := by positivity
  obtain ⟨a, c, pa, pc, dv, e⟩ := logDifference_witness k n pn
  have s : 0 < logDifference k n ∧ logDifference k n * (n : ℝ) ^ k ≤ k.factorial := by
    cases k with
    | zero => omega
    | succ j =>
      exact ⟨(logDifference_bound j pn').1, (logDifference_bound j pn').2.trans
        (by exact_mod_cast Nat.factorial_le (Nat.le_succ j))⟩
  have ac : a < c := by
    by_contra! hc
    have := Real.log_le_log (by positivity : (0 : ℝ) < c) (Nat.cast_le.mpr hc : (c : ℝ) ≤ a)
    linarith [s.1]
  have pr : 0 < radical (blockProduct n k) := Nat.radical_pos _
  have rb : radical (a * c) ≤ radical (blockProduct n k) :=
    Nat.le_of_dvd pr
      ((radical_dvd_radical dv (pow_ne_zero _ (blockProduct_pos pn k).ne')).trans radical_pow_dvd)
  have cb : (c : ℝ) ^ δ ≤ (n : ℝ) ^ (ε / 2) := by
    have u : c ≤ n ^ D := calc
      _ ≤ a * c := Nat.le_mul_of_pos_left _ pa
      _ ≤ blockProduct n k ^ (2 ^ k) := Nat.le_of_dvd (pow_pos (blockProduct_pos pn k) _) dv
      _ ≤ _ := by
        unfold D
        rw [pow_mul, pow_mul, sq]
        gcongr
        exact (blockProduct_le hn).trans (Nat.pow_le_pow_left (by gcongr) _)
    have v := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ c)
      (Nat.cast_le.mpr u : (c : ℝ) ≤ ↑(n ^ D)) hd.le
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul pn'.le, show (D : ℝ) * δ = ε / 2 by
      unfold δ; field_simp] at v
    exact v
  have diffle : (↑(c - a : ℕ) : ℝ) * (n : ℝ) ^ k ≤ (c : ℝ) * k.factorial := by
    have t := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (a : ℝ) / c)
    rw [Real.log_div (by positivity) (by positivity)] at t
    have u : (↑(c - a : ℕ) : ℝ) ≤ c * logDifference k n := by
      rw [Nat.cast_sub ac.le]
      have v := (le_div_iff₀ (by positivity : (0 : ℝ) < c)).mp (show Real.log a - Real.log c + 1 ≤
        (a : ℝ) / c by linarith)
      rw [← e]; nlinarith
    exact (mul_le_mul_of_nonneg_right u (by positivity)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left s.2 (by positivity))
  let R : ℝ := (radical (blockProduct n k) : ℕ)
  have pR : 0 < R := by unfold R; positivity
  have main : (n : ℝ) ^ k ≤ K * R * k.factorial * (n : ℝ) ^ (ε / 2) := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < c by positivity)
    calc
      _ ≤ K * (radical (a * c) : ℕ) * ↑(c - a : ℕ) * (c : ℝ) ^ δ * (n : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (h a (c - a) c pa (by omega) (by omega)) (by positivity)
      _ = K * (radical (a * c) : ℕ) * (↑(c - a : ℕ) * (n : ℝ) ^ k) * (c : ℝ) ^ δ := by ring
      _ ≤ K * R * (c * (k.factorial : ℝ)) * (n : ℝ) ^ (ε / 2) := by unfold R; gcongr
      _ = _ := by ring
  calc
    _ ≤ ((2 : ℝ) * n) ^ (k + 1) := by exact_mod_cast blockProduct_le hn
    _ = (2 : ℝ) ^ (k + 1) * (n : ℝ) ^ k * n := by rw [mul_pow, pow_succ (n : ℝ), mul_assoc]
    _ ≤ (2 : ℝ) ^ (k + 1) * (K * R * k.factorial * (n : ℝ) ^ (ε / 2)) * n := by gcongr
    _ = (2 : ℝ) ^ (k + 1) * K * k.factorial * (R * (n : ℝ) ^ (ε / 2) * n) := by ring
    _ < (n : ℝ) ^ (ε / 2) * (R * (n : ℝ) ^ (ε / 2) * n) := by gcongr
    _ = _ := by
      rw [show 1 + ε = 1 + ε / 2 + ε / 2 by ring,
        Real.rpow_add pn', Real.rpow_add pn', Real.rpow_one]
      unfold R; ring

open Nat in
/-- The radical of a factorial is at most `4 ^ n`. -/
theorem radical_factorial_le (n : ℕ) : radical n.factorial ≤ 4 ^ n := by
  refine le_trans (le_of_eq ?_) (primorial_le_four_pow n)
  rw [Nat.radical_eq_prod_primeFactors, primorial]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  rw [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1, h.1⟩,
    fun h => ⟨h.2, h.2.dvd_factorial.mpr h.1, Nat.factorial_ne_zero _⟩⟩

/-- The abc conjecture bounds close integers whose prime factors are at most `n`. -/
lemma factorial_endpoints_bound (habc : AbcConjecture) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a m n : ℕ, 0 < a → 0 < m → radical a ∣ radical (n !) →
      radical (a + m) ∣ radical (n !) →
      (↑(a + m : ℕ) : ℝ) ≤ (K * 16 ^ n * m) ^ 2 := by
  obtain ⟨K, hK, h⟩ := abc_gap_bound habc (by norm_num : (0 : ℝ) < 1 / 2)
  have pk : 0 < K := by linarith
  refine ⟨K, hK, ?_⟩
  intro a m n ha hm da db
  have r : radical (a * (a + m)) ≤ 16 ^ n := by
    have aux {x : ℕ} (d : radical x ∣ radical (n !)) : radical x ≤ 4 ^ n :=
      (Nat.le_of_dvd (Nat.radical_pos _) d).trans
        (radical_factorial_le _)
    refine (Nat.le_of_dvd (mul_pos (Nat.radical_pos _) (Nat.radical_pos _))
      radical_mul_dvd).trans ?_
    rw [show 16 = 4 * 4 by rfl, mul_pow]
    exact Nat.mul_le_mul (aux da) (aux db)
  have pc : (0 : ℝ) < ↑(a + m : ℕ) := by positivity
  have u : (↑(a + m : ℕ) : ℝ) ≤ K * 16 ^ n * m * (↑(a + m : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    apply (h _ _ _ ha hm rfl).trans
    gcongr; exact_mod_cast r
  apply le_of_mul_le_mul_right _ pc
  calc
    _ = (↑(a + m : ℕ) : ℝ) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ pc.le u 2
    _ = _ := by rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt pc.le]

lemma exp_lt_fact (A B : ℝ) : ∀ᶠ n : ℕ in atTop, A * B ^ n < n ! := by
  have lim := (FloorSemiring.tendsto_pow_div_factorial_atTop B).const_mul A
  filter_upwards [lim.eventually_lt_const (show A * 0 < 1 by simp)] with n h
  rwa [← mul_div_assoc, div_lt_one (by exact_mod_cast Nat.factorial_pos n)] at h

/-- The product of the prime powers in `n` whose exponents are at least `r`. -/
def fullPart (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

lemma fullPart_pos (r n : ℕ) : 0 < fullPart r n := by
  unfold fullPart
  rw [Nat.support_factorization]
  exact prod_pos fun _ h => pow_pos (Nat.pos_of_mem_primeFactors (mem_filter.mp h).1) _

lemma factorization_fullPart (r n p : ℕ) :
    (fullPart r n).factorization p = if r ≤ n.factorization p then n.factorization p else 0 := by
  let f := n.factorization.filter (fun q => r ≤ n.factorization q)
  have le : f ≤ n.factorization := by
    intro i; simp [f, Finsupp.filter_apply]; split <;> omega
  have eq : fullPart r n = f.prod (· ^ ·) := by
    unfold fullPart Finsupp.prod f
    rw [Finsupp.support_filter]
    exact prod_congr rfl fun i hi => by rw [Finsupp.filter_apply, ite_eq_left (mem_filter.mp hi).2]
  rw [eq, Nat.factorization_prod_pow_eq_self_of_le_factorization le]
  exact Finsupp.filter_apply _ _ _

lemma prod_fullPart_dvd (r : ℕ) {s : Finset ℕ} (h : ∀ i ∈ s, 0 < i) :
    (∏ i ∈ s, fullPart r i) ∣ fullPart r (∏ i ∈ s, i) := by
  apply (Nat.factorization_le_iff_dvd (prod_pos (fun i _ => fullPart_pos r i)).ne'
    (fullPart_pos _ _).ne').mp
  intro p
  rw [factorization_fullPart, Nat.factorization_prod_apply (fun i _ => (fullPart_pos r i).ne'),
      Nat.factorization_prod_apply (fun i hi => (h i hi).ne')]
  split
  · exact sum_le_sum fun i _ => by rw [factorization_fullPart]; split <;> omega
  · refine le_of_eq (sum_eq_zero fun i hi => ?_)
    have := single_le_sum (f := fun i : ℕ => i.factorization p) (fun _ _ => Nat.zero_le _) hi
    rw [factorization_fullPart, ite_eq_right (by omega)]

lemma fullPart_radical_bound {r n : ℕ} (hr : 2 ≤ r) (hn : 0 < n) :
    fullPart r n ^ (r - 1) * radical n ^ r ≤ n ^ r := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn.ne']
  rw [fullPart, Nat.support_factorization, Nat.radical_eq_prod_primeFactors, prod_filter,
    ← prod_pow, ← prod_pow, ← prod_pow, ← prod_mul_distrib]
  refine Finset.prod_le_prod fun p hp => ?_
  have pp := Nat.pos_of_mem_primeFactors hp
  have pe := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp)
    hn.ne' (Nat.dvd_of_mem_primeFactors hp)
  split
  · rw [← pow_mul, ← pow_add, ← pow_mul]
    apply Nat.pow_le_pow_right pp
    rw [Nat.mul_sub, mul_one]
    have := Nat.le_mul_of_pos_right (n.factorization p) (show 0 < r by omega)
    omega
  · rw [one_pow, one_mul]
    gcongr; exact Nat.le_self_pow (by omega) _

theorem fullPart_block_bound (habc : AbcConjecture) {k r : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r)
    {t : ℝ} (ht : (r : ℝ) < t * ((r : ℝ) - 1)) :
    ∀ᶠ n : ℕ in atTop, (fullPart r (blockProduct n k) : ℝ) < (n : ℝ) ^ t := by
  have pr : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  let ε := (t * ((r : ℝ) - 1) - r) / r
  have he : 0 < ε := div_pos (sub_pos.mpr ht) pr
  filter_upwards [blockProduct_radical_bound habc hk he, eventually_gt_atTop 0] with n h hn
  have hp := blockProduct_pos hn k
  have rp := Nat.radical_pos (blockProduct n k)
  by_contra! bad
  apply (pow_lt_pow_left₀ h (by positivity) (show r ≠ 0 by omega)).not_ge
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
    show (1 + ε) * (r : ℝ) = t * ↑(r - 1 : ℕ) by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; unfold ε; field_simp; ring,
    Real.rpow_mul_natCast (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) bad _) (by positivity)).trans ?_
  exact_mod_cast fullPart_radical_bound hr hp

lemma tendsto_div_rpow_of_eventually_le {u v : ℝ} (huv : u < v) {f : ℕ → ℕ}
    (h : ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (n : ℝ) ^ u) :
    Tendsto (fun n => (f n : ℝ) / (n : ℝ) ^ v) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_neg_atTop (sub_pos.mpr huv)).comp tendsto_natCast_atTop_atTop)
    (Eventually.of_forall (fun n => by positivity)) ?_
  filter_upwards [h, eventually_gt_atTop 0] with n hn pn
  simp only [Function.comp_apply, neg_sub, Real.rpow_sub (by positivity : (0 : ℝ) < n)]
  gcongr

lemma prod_fullPart_interval_le {n k r : ℕ} (hn : 0 < n) :
    (∏ m ∈ Ico n (n + (k + 1)), fullPart r m) ≤ fullPart r (blockProduct n k) := by
  rw [← Nat.add_assoc, Ico_add_one_right_eq_Icc]
  exact Nat.le_of_dvd (fullPart_pos _ _)
    (prod_fullPart_dvd r fun _ hi => hn.trans_le (mem_Icc.mp hi).1)

/-- Erdős #367. The product of the higher full parts of two consecutive integers
is little-o of `n ^ (1 + ε)` whenever `ε > 1 / (r - 1)`, assuming abc. -/
theorem erdos_367.variants.higher_full_parts_abc_two (habc : AbcConjecture) :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 1 / ((r : ℝ) - 1) < ε →
      Tendsto (fun n ↦ ((∏ m ∈ .Ico n (n + 2), fullPart r m : ℕ) : ℝ) / (n : ℝ) ^ (1 + ε))
        atTop (nhds 0) := by
  intro r hr ε he
  obtain ⟨a, ha, hb⟩ := exists_between he
  have pr : 0 < (r : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < r))
  have ht : (r : ℝ) < (1 + a) * ((r : ℝ) - 1) := by linarith [(div_lt_iff₀ pr).mp ha]
  apply tendsto_div_rpow_of_eventually_le (show 1 + a < 1 + ε by linarith)
  filter_upwards [fullPart_block_bound habc (le_refl 1) hr ht, eventually_gt_atTop 0] with n h hn
  exact (Nat.cast_le.mpr (prod_fullPart_interval_le (k := 1) hn)).trans h.le

lemma squareful_part_block_bound (habc : AbcConjecture) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (fullPart 2 (blockProduct n k) : ℝ) < (n : ℝ) ^ (2 + ε) :=
  fullPart_block_bound habc hk le_rfl (by push_cast; linarith)

/-- Erdős #367, part (i). Assuming abc, the product of the squareful parts of any
fixed number of consecutive integers is eventually at most `n ^ (2 + o(1))`. -/
theorem erdos_367.variants.parts_i_of_abc (habc : AbcConjecture) : ∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), fullPart 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n) := by
  intro k hk
  let f (n : ℕ) := fullPart 2 (blockProduct n k)
  let e (n : ℕ) := max 0 (Real.logb n (f n) - 2)
  have aux (n : ℕ) (hn : 1 < n) : (1 : ℝ) < n := by exact_mod_cast hn
  have pf (n : ℕ) : (0 : ℝ) < f n := by exact_mod_cast fullPart_pos _ _
  refine ⟨e, (isLittleO_one_iff ℝ).mpr ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [squareful_part_block_bound habc hk (half_pos he),
      eventually_gt_atTop 1] with n h hn
    have pn := aux n hn
    have le := Real.logb_le_logb_of_le pn (pf n) h.le
    rw [Real.logb_rpow (by linarith) pn.ne'] at le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ e n from le_max_left _ _)]
    exact max_lt he (by linarith)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have pn := aux n hn
    have sub : Ico n (n + k) ⊆ Ico n (n + (k + 1)) := Ico_subset_Ico le_rfl (by omega)
    calc
      _ ≤ (f n : ℝ) := Nat.cast_le.mpr ((prod_le_prod_of_subset_of_one_le sub
        fun m _ _ => fullPart_pos 2 m).trans (prod_fullPart_interval_le (by omega)))
      _ = (n : ℝ) ^ Real.logb n (f n) := (Real.rpow_logb (by linarith) pn.ne' (pf n)).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le pn.le (by unfold e; grind)

/-- Erdős #935, part (i). Assuming abc, the squareful part of a fixed consecutive
product is eventually less than `n ^ (2 + ε)` for each positive `ε`. -/
theorem erdos_935.variants.parts_i_of_abc (habc : AbcConjecture) :
    ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
      ((fullPart 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε) :=
  fun _ he _ hl => squareful_part_block_bound habc hl he

/-- Erdős #935, part (iii). Assuming abc, the squareful part of a product of at
least three consecutive integers is little-o of `n ^ (ℓ + 1)`. -/
theorem erdos_935.variants.parts_iii_of_abc (habc : AbcConjecture) :
    ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
      (fun n : ℕ ↦ ((fullPart 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
      atTop (nhds 0) := by
  intro ℓ hl
  simp_rw [← Real.rpow_natCast]
  have hℓ : (2 : ℝ) ≤ ℓ := by exact_mod_cast hl
  apply tendsto_div_rpow_of_eventually_le (u := 2 + 1 / 2) (by push_cast; linarith)
  exact (squareful_part_block_bound habc (show 1 ≤ ℓ by omega)
    (by norm_num : (0 : ℝ) < 1 / 2)).mono fun _ h => h.le

/- The Pell unit 19601 + 6930√8 has second coordinate 5 modulo 25.
Taking fifth powers advances the precision one digit at a time. -/
private lemma pell_unit_step (k : ℕ) (hk : 1 ≤ k) :
    ∃ u v : ℕ, u ^ 2 = 8 * v ^ 2 + 1 ∧ u ≡ 1 [MOD 5] ∧ v ≡ 5 ^ k [MOD 5 ^ k * 5] := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨19601, 6930, by norm_num, by decide, by decide⟩
  | succ k hk ih =>
    obtain ⟨u, v, e, hu, hv⟩ := ih
    have q : 5 ^ k ∣ v := (hv.dvd_iff (dvd_mul_right _ _)).mpr dvd_rfl
    have f : 5 ∣ v := (dvd_pow_self 5 (by omega : k ≠ 0)).trans q
    refine ⟨u * (1 + 96 * v ^ 2 + 1024 * v ^ 4), v * (5 + 160 * v ^ 2 + 1024 * v ^ 4), ?_, ?_, ?_⟩
    · rw [mul_pow, e]; ring
    · have zv := Nat.modEq_zero_iff_dvd.mpr f
      simpa using hu.mul (((Nat.ModEq.refl 1).add ((zv.pow 2).mul_left 96)).add
        ((zv.pow 4).mul_left 1024))
    · have dv : 5 ^ (k + 1) * 5 ∣ v ^ 3 := by
        rw [pow_succ, pow_succ, sq]
        exact mul_dvd_mul (mul_dvd_mul q f) f
      rw [show v * (5 + 160 * v ^ 2 + 1024 * v ^ 4) = v * 5 + v ^ 3 * (160 + 1024 * v ^ 2) by ring,
        pow_succ]
      exact ((hv.mul_right' 5).add (Nat.modEq_zero_iff_dvd.mpr (dv.trans (dvd_mul_right _ _))))

private lemma pell_lift (k : ℕ) (hk : 1 ≤ k) :
    ∃ x y : ℕ, x ^ 2 = 8 * y ^ 2 + 1 ∧ x ≡ 3 [MOD 5] ∧ y ≡ 1 [MOD 5] ∧ 5 ^ k ∣ x ^ 2 + 1 := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨3, 1, by norm_num, by decide, by decide, by decide⟩
  | succ k hk ih =>
    obtain ⟨x, y, e, hx, hy, z, hz⟩ := ih
    obtain ⟨u, v, p, hu, hv⟩ := pell_unit_step k hk
    let q := 5 ^ k
    have fq : 5 ∣ q := dvd_pow_self 5 (by omega : k ≠ 0)
    have qv : q ∣ v := (hv.dvd_iff (dvd_mul_right _ _)).mpr dvd_rfl
    have fv := Nat.modEq_zero_iff_dvd.mpr (fq.trans qv)
    have su : u ≡ 1 [MOD q * 5] := by
      have cp : Nat.Coprime 5 (u + 1) := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr
        (fun dv => (by decide : ¬ 5 ∣ 1 + 1) (((hu.add_right 1).dvd_iff dvd_rfl).mp dv))
      have cp' : Nat.Coprime (q * 5) (u + 1) := by
        rw [show q * 5 = 5 ^ (k + 1) by rfl]
        exact cp.pow_left _
      apply Nat.ModEq.cancel_right_of_coprime cp'.gcd_eq_one
      have dv : q * 5 ∣ 8 * v ^ 2 := dvd_mul_of_dvd_right (by
        rw [sq]; exact mul_dvd_mul qv (fq.trans qv)) _
      rw [mul_add, ← sq, p, mul_one, one_mul, add_assoc, add_comm 1 u]
      simpa using (Nat.modEq_zero_iff_dvd.mpr dv).add_right (u + 1)
    have iter (i : ℕ) : ∃ a b : ℕ, a ^ 2 = 8 * b ^ 2 + 1 ∧ a ≡ 3 [MOD 5] ∧ b ≡ 1 [MOD 5] ∧
        a ^ 2 + 1 ≡ x ^ 2 + 1 + q * (48 * i) [MOD q * 5] := by
      induction i with
      | zero => exact ⟨x, y, e, hx, hy, by simp; rfl⟩
      | succ i ih =>
        obtain ⟨a, b, g, ha, hb, c⟩ := ih
        refine ⟨u * a + 8 * v * b, v * a + u * b, ?_, ?_, ?_, ?_⟩
        · calc
            _ = 8 * (v * a + u * b) ^ 2 + (u ^ 2 * a ^ 2 + 64 * v ^ 2 * b ^ 2) -
                  (8 * v ^ 2 * a ^ 2 + 8 * u ^ 2 * b ^ 2) := by
              rw [Nat.sub_eq_of_eq_add' (by ring :
                8 * (v * a + u * b) ^ 2 + (u ^ 2 * a ^ 2 + 64 * v ^ 2 * b ^ 2) =
                (8 * v ^ 2 * a ^ 2 + 8 * u ^ 2 * b ^ 2) + (u * a + 8 * v * b) ^ 2)]
            _ = _ := by rw [p, g]; ring_nf; omega
        · simpa using (hu.mul ha).add ((fv.mul_left 8).mul hb)
        · simpa using (fv.mul ha).add (hu.mul hb)
        · have av : v * b ≡ q [MOD q * 5] := (hv.mul_right b).trans (by simpa using hb.mul_left' q)
          have aa : u * a + 8 * v * b ≡ a + 8 * q [MOD q * 5] := by
            rw [mul_assoc 8]; simpa using (su.mul_right a).add (av.mul_left 8)
          have zz := Nat.modEq_zero_iff_dvd.mpr fq
          have t : 16 * a + 64 * q ≡ 48 [MOD 5] := by
            simpa using (ha.mul_left 16).add (zz.mul_left 64)
          apply ((aa.pow 2).add_right 1).trans
          rw [show (a + 8 * q) ^ 2 + 1 = a ^ 2 + 1 + q * (16 * a + 64 * q) by ring,
              show x ^ 2 + 1 + q * (48 * (i + 1)) = x ^ 2 + 1 + q * (48 * i) + q * 48 by ring]
          exact c.add (t.mul_left' q)
    obtain ⟨a, b, g, ha, hb, c⟩ := iter (3 * z)
    refine ⟨a, b, g, ha, hb, ?_⟩
    rw [pow_succ]
    apply (c.dvd_iff dvd_rfl).mpr
    rw [hz]
    exact ⟨29 * z, by unfold q; ring⟩

private lemma square_le_fullPart {a n : ℕ} (hn : 0 < n) (h : a ^ 2 ∣ n) : a ^ 2 ≤ fullPart 2 n := by
  have ha := Nat.pos_of_dvd_of_pos h hn
  apply Nat.le_of_dvd (fullPart_pos _ _)
  apply (Nat.factorization_le_iff_dvd ha.ne' (fullPart_pos _ _).ne').mp
  intro p
  have l := (Nat.factorization_le_iff_dvd ha.ne' hn.ne').mpr h p
  rw [factorization_fullPart]
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at l ⊢
  split <;> omega

private lemma frequently_large_fullParts (C : ℝ) :
    ∃ᶠ n : ℕ in atTop, C * (n : ℝ) ^ 2 < ((∏ i ∈ Icc n (n + 2), fullPart 2 i : ℕ) : ℝ) := by
  rw [frequently_atTop]
  intro N
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C)
  let j := m + N + 2
  obtain ⟨x, y, e, _, _, hv⟩ := pell_lift (2 * j) (by unfold j; omega)
  let n := 8 * y ^ 2
  have h : (5 ^ j) ^ 2 ∣ n + 2 := by rw [mul_comm, pow_mul, e] at hv; exact hv
  have l : j < (5 ^ j) ^ 2 := (Nat.lt_two_pow_self).trans_le (by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 5) j).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have le := l.trans_le (Nat.le_of_dvd (by omega) h)
  have pn : 0 < n := by unfold j at le; omega
  refine ⟨n, by unfold j at le; omega, ?_⟩
  have left : n ≤ 2 * fullPart 2 n := by
    have b := square_le_fullPart (a := 2 * y) pn (show (2 * y) ^ 2 ∣ n from ⟨2, by unfold n; ring⟩)
    unfold n at *; nlinarith
  have mid : n ≤ fullPart 2 (n + 1) := by
    have h1 : n + 1 = x ^ 2 := e.symm
    exact (Nat.le_succ n).trans (h1.le.trans (square_le_fullPart (by omega) (dvd_of_eq h1.symm)))
  have right : m < fullPart 2 (n + 2) := (show m ≤ j by unfold j; omega).trans_lt
    (l.trans_le (square_le_fullPart (by omega) h))
  have small : 2 * C < fullPart 2 (n + 2) := hm.trans (by exact_mod_cast right)
  rw [show Icc n (n + 2) = {n, n + 1, n + 2} by ext i; simp; omega, prod_insert (by simp),
    prod_pair (by omega)]
  push_cast
  have nl : (n : ℝ) ≤ 2 * (fullPart 2 n : ℝ) := by exact_mod_cast left
  have nm : (n : ℝ) ≤ (fullPart 2 (n + 1) : ℝ) := by exact_mod_cast mid
  calc
    _ < ((fullPart 2 (n + 2) : ℝ) / 2) * n ^ 2 := by gcongr; linarith
    _ = (n : ℝ) / 2 * (n * (fullPart 2 (n + 2) : ℝ)) := by ring
    _ ≤ _ := by gcongr; linarith

/-- Erdős #935, part (ii). For at least three consecutive factors, the squareful
part of their product exceeds every constant multiple of `n ^ 2` infinitely often. -/
theorem erdos_935.parts.ii :
    ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ 2 < ((fullPart 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) := by
  intro ℓ hl C
  apply ((frequently_large_fullParts C).and_eventually (eventually_gt_atTop 0)).mono
  rintro n ⟨h, hn⟩
  apply h.trans_le
  apply Nat.cast_le.mpr
  exact (prod_le_prod_of_subset_of_one_le (Icc_subset_Icc le_rfl (by omega : n + 2 ≤ n + ℓ))
    fun i _ _ => fullPart_pos 2 i).trans (Nat.le_of_dvd (fullPart_pos _ _)
      (prod_fullPart_dvd 2 fun _ hi => hn.trans_le (mem_Icc.mp hi).1))

/-- Erdős #935, the case `ℓ = 2` of the unconditional lower bound. -/
theorem erdos_935.variants.ell_two :
    ∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ 2 < ((fullPart 2 (∏ m ∈ Finset.Icc n (n + 2), m) : ℕ) : ℝ) :=
  erdos_935.parts.ii 2 le_rfl

/-- Erdős #367, part (ii). The product of the squareful parts of consecutive
integers need not be big-O of `n ^ 2`. -/
theorem erdos_367.parts.ii : ¬ ∀ k : ℕ, 1 ≤ k →
    (fun n ↦ ((∏ m ∈ .Ico n (n + k), fullPart 2 m : ℕ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (2 : ℝ) := by
  intro H
  obtain ⟨C, _, hc⟩ := (H 3 (by decide)).exists_pos
  obtain ⟨n, h, le⟩ := ((frequently_large_fullParts C).and_eventually hc.bound).exists
  simp only [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (n : ℝ)),
    Nat.abs_cast, show n + 3 = (n + 2) + 1 by omega, Ico_add_one_right_eq_Icc] at le
  exact h.not_ge le

/-- A factorial admits a product representation of distinct integers with width `m`. -/
def HasWidth (n m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ a : ℕ, ∃ s : Finset ℕ, s ⊆ Finset.Icc a (a + m) ∧
    a ∈ s ∧ a + m ∈ s ∧ s.prod id = n.factorial

/-- The minimum positive width of a product representation of `n!`. -/
noncomputable def factorialWidth (n : ℕ) : ℕ :=
  sInf {m : ℕ | HasWidth n m}

theorem factor_dvd {n : ℕ} {s : Finset ℕ} (hp : s.prod id = n.factorial)
    {x : ℕ} (hx : x ∈ s) : x ∣ n.factorial := by
  rw [← hp]
  exact Finset.dvd_prod_of_mem id hx

theorem factor_pos {n : ℕ} {s : Finset ℕ} (hp : s.prod id = n.factorial)
    {x : ℕ} (hx : x ∈ s) : 0 < x := by
  have hd := factor_dvd hp hx
  have hn := Nat.factorial_ne_zero n
  by_contra h
  have hx0 : x = 0 := by omega
  subst x
  exact hn (by simpa using hd)

theorem hasWidth_exists (n : ℕ) (hn : 2 ≤ n) : ∃ m, HasWidth n m := by
  have hp : (Finset.Ico 1 (n + 1)).prod id = n.factorial :=
    Finset.prod_Ico_id_eq_factorial n
  refine ⟨n - 1, by omega, 1, Finset.Ico 1 (n + 1), ?_, ?_, ?_, hp⟩
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
  · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
  · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩

theorem factorialWidth_hasWidth (n : ℕ) (hn : 2 ≤ n) : HasWidth n (factorialWidth n) := by
  exact Nat.sInf_mem (s := {m | HasWidth n m}) (hasWidth_exists n hn)

/-- Erdős #393 (Luca’s variant). Assuming the abc conjecture, the minimum factorial
width tends to infinity. -/
theorem erdos_393.variants.luca (habc : AbcConjecture) : Tendsto factorialWidth atTop atTop := by
  obtain ⟨K, hK, h⟩ := factorial_endpoints_bound habc
  have pk : 0 < K := by linarith
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [eventually_ge_atTop 2,
    exp_lt_fact ((K * M) ^ (2 * (M + 1))) (16 ^ (2 * (M + 1)))] with n hn large
  by_contra! bad
  obtain ⟨hm, a, s, sub, ha, hb, hs⟩ := factorialWidth_hasWidth n hn
  have le := h a (factorialWidth n) n (factor_pos hs ha) hm
    (radical_dvd_radical (factor_dvd hs ha) (Nat.factorial_ne_zero n))
    (radical_dvd_radical (factor_dvd hs hb) (Nat.factorial_ne_zero n))
  have card : s.card ≤ M + 1 := by
    have u := Finset.card_le_card sub
    rw [Nat.card_Icc] at u; omega
  have bound : n ! ≤ (a + factorialWidth n) ^ (M + 1) := by
    rw [← hs]
    exact (Finset.prod_le_pow_card s id (a + factorialWidth n)
      fun _ hi => (Finset.mem_Icc.mp (sub hi)).2).trans
      (Nat.pow_le_pow_right (by omega) card)
  apply large.not_ge
  calc
    _ ≤ (↑(a + factorialWidth n : ℕ) : ℝ) ^ (M + 1) := by exact_mod_cast bound
    _ ≤ ((K * 16 ^ n * M) ^ 2) ^ (M + 1) := by
      apply pow_le_pow_left₀ (by positivity) (le.trans _) _
      gcongr
    _ = _ := by rw [← pow_mul, mul_right_comm, mul_pow, ← pow_mul, mul_comm n, pow_mul _ _ n]

/-- Assuming abc, only finitely many factorials have any given minimum width. -/
theorem finite_width_of_abc (habc : AbcConjecture) (m : ℕ) :
    {n : ℕ | factorialWidth n = m}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((erdos_393.variants.luca habc).eventually (eventually_gt_atTop m))
  exact (Set.finite_Iio N).subset fun n hn => lt_of_not_ge fun le => (hN n le).ne' hn

end MathlibExt.NumberTheory.ErdosPowerfulBlocksFromAbc
