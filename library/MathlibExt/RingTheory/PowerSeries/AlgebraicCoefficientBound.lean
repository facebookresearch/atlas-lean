/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_PowerSeries_exists_norm_coeff_le_mul_pow_of_isAlgebraic_complex.lean`
and
`P2M/Sol/S_PowerSeries_exists_norm_coeff_le_mul_pow_of_isAlgebraic_complex.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

@[expose] public section

open Polynomial PowerSeries Finset

namespace EisensteinAlgSeries

private noncomputable def pn (N : ℕ) (x : ℝ) (f : ℂ⟦X⟧) : ℝ :=
  ∑ k ∈ range N, ‖PowerSeries.coeff k f‖ * x ^ k

private theorem pn_nonneg {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (f : ℂ⟦X⟧) : 0 ≤ pn N x f := by
  unfold pn
  exact sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg hx k)

@[scoped simp] private theorem pn_zero (x : ℝ) (f : ℂ⟦X⟧) : pn 0 x f = 0 := by simp [pn]

private theorem pn_add_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (f g : ℂ⟦X⟧) :
    pn N x (f + g) ≤ pn N x f + pn N x g := by
  unfold pn
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← add_mul, map_add]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hx k)

private theorem pn_sum_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℂ⟦X⟧) :
    pn N x (∑ i ∈ s, f i) ≤ ∑ i ∈ s, pn N x (f i) :=
  le_sum_of_subadditive (pn N x) (by simp [pn]) (pn_add_le hx N) s f

private theorem pn_mono {x : ℝ} (hx : 0 ≤ x) {N M : ℕ} (h : N ≤ M) (f : ℂ⟦X⟧) :
    pn N x f ≤ pn M x f := by
  unfold pn
  exact sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun k _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hx k))

private theorem norm_coeff_mul_pow_le_pn {x : ℝ} (hx : 0 ≤ x) {n N : ℕ} (h : n < N) (f : ℂ⟦X⟧) :
    ‖PowerSeries.coeff n f‖ * x ^ n ≤ pn N x f := by
  unfold pn
  exact single_le_sum (f := fun k => ‖PowerSeries.coeff k f‖ * x ^ k)
    (fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg hx k)) (mem_range.2 h)

private theorem pn_mul_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (f g : ℂ⟦X⟧) :
    pn N x (f * g) ≤ pn N x f * pn N x g := by
  unfold pn
  have hd : (↑(range N) : Set ℕ).PairwiseDisjoint antidiagonal := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij ((mem_antidiagonal.mp hi).symm.trans (mem_antidiagonal.mp hj))
  have hsub : (range N).biUnion antidiagonal ⊆ range N ×ˢ range N := by
    intro p hp
    obtain ⟨k, hk, hpk⟩ := mem_biUnion.mp hp
    rw [mem_antidiagonal] at hpk
    simp only [mem_product, mem_range] at hk ⊢
    omega
  rw [sum_mul_sum, ← sum_product']
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  rw [sum_biUnion hd]
  refine sum_le_sum fun k _ => ?_
  rw [PowerSeries.coeff_mul]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hx k)).trans_eq ?_
  rw [sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [norm_mul, ← mem_antidiagonal.mp hp, pow_add, mul_mul_mul_comm]

private theorem pn_one_le (x : ℝ) (N : ℕ) : pn N x (1 : ℂ⟦X⟧) ≤ 1 := by
  cases N with
  | zero => simp
  | succ N =>
    unfold pn
    rw [sum_range_succ']
    simp [PowerSeries.coeff_one]

private theorem pn_pow_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (f : ℂ⟦X⟧) (j : ℕ) :
    pn N x (f ^ j) ≤ pn N x f ^ j := by
  simpa using le_prod_of_submultiplicative_of_nonneg (pn N x) (pn_nonneg hx N)
    (pn_one_le x N) (pn_mul_le hx N) (range j) (fun _ => f)

private theorem pn_succ_X_mul (N : ℕ) (x : ℝ) (f : ℂ⟦X⟧) :
    pn (N + 1) x (PowerSeries.X * f) = x * pn N x f := by
  unfold pn
  rw [sum_range_succ', mul_sum]
  simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, norm_zero, zero_mul,
    add_zero]
  refine sum_congr rfl fun k _ => ?_
  ring

private theorem pn_succ_C (N : ℕ) {x : ℝ} (a : ℂ) :
    pn (N + 1) x (PowerSeries.C a) = ‖a‖ := by
  unfold pn
  rw [sum_range_succ']
  simp [PowerSeries.coeff_C]

private noncomputable def pabs (c : ℂ[X]) (x : ℝ) : ℝ := pn (c.natDegree + 1) x (c : ℂ⟦X⟧)

private theorem pabs_nonneg {x : ℝ} (hx : 0 ≤ x) (c : ℂ[X]) : 0 ≤ pabs c x := pn_nonneg hx _ _

private theorem pn_coe_le_pabs {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (c : ℂ[X]) :
    pn N x (c : ℂ⟦X⟧) ≤ pabs c x := by
  unfold pabs
  rcases le_or_gt N (c.natDegree + 1) with h | h
  · exact pn_mono hx h _
  · unfold pn
    refine (sum_subset (range_mono h.le) ?_).ge
    intro i _ hi
    have hdeg : c.natDegree < i := not_lt.mp (mt mem_range.mpr hi)
    simp [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]

private theorem pabs_le_pabs_one {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (c : ℂ[X]) :
    pabs c x ≤ pabs c 1 := by
  unfold pabs pn
  refine sum_le_sum fun k _ => ?_
  rw [one_pow, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hx hx1)

/-- As a power series, every complex polynomial is $X$ times its quotient by $X$ plus
its constant term. -/
private theorem coe_eq_X_mul_divX_add (p : ℂ[X]) :
    (p : ℂ⟦X⟧) = PowerSeries.X * (p.divX : ℂ⟦X⟧) + PowerSeries.C (p.coeff 0) := by
  conv_lhs => rw [← X_mul_divX_add p]
  rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_C]

private theorem majorant {ψ : ℂ⟦X⟧} {c₀ : ℂ[X]} {d : ℕ} {e : ℕ → ℂ[X]}
    (hψ : ψ = (c₀ : ℂ⟦X⟧) + PowerSeries.X * ∑ j ∈ range d, (e j : ℂ⟦X⟧) * ψ ^ j) :
    ∃ C R : ℝ, ∀ n : ℕ, ‖PowerSeries.coeff n ψ‖ ≤ C * R ^ n := by
  set a : ℂ := c₀.coeff 0 with ha
  set c₀' : ℂ[X] := divX c₀ with hc₀'
  set G : ℂ⟦X⟧ := (c₀' : ℂ⟦X⟧) + ∑ j ∈ range d, (e j : ℂ⟦X⟧) * ψ ^ j with hG
  have hψ' : ψ = PowerSeries.C a + PowerSeries.X * G := by
    rw [hψ, coe_eq_X_mul_divX_add c₀, hG, ha, hc₀']
    ring
  -- Reserve one unit above the constant term and choose x so that x * K ≤ 1.
  set ρ : ℝ := ‖a‖ + 1 with hρ
  let K := pabs c₀' 1 + ∑ j ∈ range d, pabs (e j) 1 * ρ ^ j
  have hρ0 : 0 ≤ ρ := by positivity
  have hK0 : 0 ≤ K :=
    add_nonneg (pabs_nonneg zero_le_one _)
      (sum_nonneg fun j _ => mul_nonneg (pabs_nonneg zero_le_one _) (pow_nonneg hρ0 j))
  set x : ℝ := 1 / (K + 1) with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one (by positivity)]
    linarith
  -- Bound each polynomial factor at radius one, independently of the cutoff.
  have hpoly (N : ℕ) (c : ℂ[X]) : pn N x (c : ℂ⟦X⟧) ≤ pabs c 1 :=
    (pn_coe_le_pabs hx0.le N c).trans (pabs_le_pabs_one hx0.le hx1 c)
  have key : ∀ N, pn N x ψ ≤ ρ := by
    intro N
    induction N with
    | zero => simp [hρ0]
    | succ N ih =>
      have hGN : pn N x G ≤ K := by
        refine (pn_add_le hx0.le N _ _).trans (add_le_add (hpoly N c₀') ?_)
        refine (pn_sum_le hx0.le N _ _).trans (sum_le_sum fun j _ => ?_)
        have hpow := (pn_pow_le hx0.le N ψ j).trans (pow_le_pow_left₀ (pn_nonneg hx0.le N ψ) ih j)
        exact (pn_mul_le hx0.le N _ _).trans (mul_le_mul (hpoly N (e j)) hpow
          (pn_nonneg hx0.le _ _) (pabs_nonneg zero_le_one _))
      calc pn (N + 1) x ψ = pn (N + 1) x (PowerSeries.C a + PowerSeries.X * G) := by rw [← hψ']
        _ ≤ pn (N + 1) x (PowerSeries.C a) + pn (N + 1) x (PowerSeries.X * G) :=
            pn_add_le hx0.le _ _ _
        _ = ‖a‖ + x * pn N x G := by rw [pn_succ_C, pn_succ_X_mul]
        _ ≤ ‖a‖ + x * K := by gcongr
        _ ≤ ‖a‖ + 1 := by
            gcongr
            rw [hx, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
            linarith
  refine ⟨ρ, K + 1, fun n => ?_⟩
  have h1 : ‖PowerSeries.coeff n ψ‖ * x ^ n ≤ ρ :=
    (norm_coeff_mul_pow_le_pn hx0.le (Nat.lt_succ_self n) ψ).trans (key (n + 1))
  have hxn : 0 < x ^ n := pow_pos hx0 n
  have h2 : x ^ n * (K + 1) ^ n = 1 := by
    rw [← mul_pow, hx, one_div, inv_mul_cancel₀ (by positivity), one_pow]
  calc ‖PowerSeries.coeff n ψ‖ = ‖PowerSeries.coeff n ψ‖ * x ^ n * (K + 1) ^ n := by
        rw [mul_assoc, h2, mul_one]
    _ ≤ ρ * (K + 1) ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)

private theorem exists_annihilator_derivative_ne_zero {φ : ℂ⟦X⟧} (hφ : IsAlgebraic ℂ[X] φ) :
    ∃ P : ℂ[X][X], aeval φ P = 0 ∧ aeval φ (derivative P) ≠ 0 := by
  classical
  have hex : ∃ n, ∃ P : ℂ[X][X], P ≠ 0 ∧ aeval φ P = 0 ∧ P.natDegree = n := by
    obtain ⟨P, hP0, hP⟩ := hφ
    exact ⟨_, P, hP0, hP, rfl⟩
  obtain ⟨P, hP0, hP, hdeg⟩ := Nat.find_spec hex
  have hmin : ∀ Q : ℂ[X][X], Q ≠ 0 → aeval φ Q = 0 → P.natDegree ≤ Q.natDegree := by
    intro Q hQ0 hQ
    rw [hdeg]
    exact Nat.find_min' hex ⟨Q, hQ0, hQ, rfl⟩
  refine ⟨P, hP, fun hD => ?_⟩
  have hPdeg : P.natDegree ≠ 0 := by
    intro h0
    have hC := eq_C_of_natDegree_eq_zero h0
    rw [hC, aeval_C] at hP
    have h1 : ((P.coeff 0 : ℂ[X]) : ℂ⟦X⟧) = 0 := hP
    rw [Polynomial.coe_eq_zero_iff] at h1
    exact hP0 (by rw [hC, h1, map_zero])
  have hD0 : derivative P ≠ 0 := fun h => hPdeg (natDegree_eq_zero_of_derivative_eq_zero h)
  exact absurd (hmin _ hD0 hD) (not_le.mpr (natDegree_derivative_lt hPdeg))

private theorem aeval_taylor_powerSeries (P : ℂ[X][X]) (p : ℂ[X]) (z : ℂ⟦X⟧) :
    aeval z (taylor p P) = aeval (z + (p : ℂ⟦X⟧)) P := by
  rw [taylor_apply, aeval_comp]
  congr 1
  simp only [map_add, aeval_X, aeval_C]
  rfl

private theorem coe_aeval_eq (D : ℂ[X][X]) (p : ℂ[X]) :
    ((eval p D : ℂ[X]) : ℂ⟦X⟧) = aeval (p : ℂ⟦X⟧) D := by
  have h1 : (p : ℂ⟦X⟧) = algebraMap ℂ[X] ℂ⟦X⟧ p := rfl
  rw [h1, aeval_algebraMap_apply, coe_aeval_eq_eval]
  rfl

private theorem X_pow_dvd_aeval_sub {u v : ℂ⟦X⟧} {s : ℕ}
    (h : PowerSeries.X ^ s ∣ u - v) (D : ℂ[X][X]) :
    PowerSeries.X ^ s ∣ aeval u D - aeval v D := by
  rw [aeval_def, aeval_def, ← eval_map, ← eval_map]
  exact h.trans (sub_dvd_eval_sub u v _)

private theorem exists_prepared_tail {φ : ℂ⟦X⟧} {P : ℂ[X][X]} (hP : aeval φ P = 0)
    (hD : aeval φ (derivative P) ≠ 0) :
    ∃ (s : ℕ) (c₀ : ℂ[X]) (d : ℕ) (e : ℕ → ℂ[X]),
      (PowerSeries.mk fun n => PowerSeries.coeff (n + s) φ) =
        (c₀ : ℂ⟦X⟧) + PowerSeries.X * ∑ j ∈ range d,
          (e j : ℂ⟦X⟧) * (PowerSeries.mk fun n => PowerSeries.coeff (n + s) φ) ^ j := by
  classical
  set g : ℂ⟦X⟧ := aeval φ (derivative P) with hg

  let a := g.order.toNat
  let p := trunc (a + 1) φ
  let ψ := PowerSeries.mk fun n => PowerSeries.coeff (n + (a + 1)) φ
  have hsplit : φ = PowerSeries.X ^ (a + 1) * ψ + (p : ℂ⟦X⟧) :=
    φ.eq_X_pow_mul_shift_add_trunc (a + 1)

  set T : ℂ[X][X] := taylor p P with hT
  set n : ℕ := P.natDegree + 1 with hn
  have hTdeg : T.natDegree < n + 2 := by
    rw [hT, natDegree_taylor]; omega
  set Y : ℂ⟦X⟧ := PowerSeries.X ^ (a + 1) * ψ with hY
  have hexp : (0 : ℂ⟦X⟧) = ((eval p P : ℂ[X]) : ℂ⟦X⟧) +
      ((eval p (derivative P) : ℂ[X]) : ℂ⟦X⟧) * Y +
      ∑ j ∈ range n, ((T.coeff (j + 2) : ℂ[X]) : ℂ⟦X⟧) * Y ^ (j + 2) := by
    have h1 : aeval Y T = 0 := by rw [aeval_taylor_powerSeries, ← hsplit, hP]
    rw [aeval_eq_sum_range' hTdeg, sum_range_succ', sum_range_succ'] at h1
    simp only [Algebra.smul_def, pow_zero, mul_one, zero_add, pow_one] at h1
    rw [← h1, hT, taylor_coeff_zero, taylor_coeff_one]
    show _ = _ + _ + ∑ j ∈ range n,
      algebraMap ℂ[X] ℂ⟦X⟧ ((taylor p P).coeff (j + 1 + 1)) * Y ^ (j + 1 + 1)
    have e1 : ∀ q : ℂ[X], (q : ℂ⟦X⟧) = algebraMap ℂ[X] ℂ⟦X⟧ q := fun q => rfl
    rw [e1, e1]
    ring

  set q1 : ℂ[X] := eval p (derivative P) with hq1
  have hq1g : PowerSeries.X ^ (a + 1) ∣ g - (q1 : ℂ⟦X⟧) := by
    rw [hg, hq1, coe_aeval_eq]
    refine X_pow_dvd_aeval_sub ?_ _
    exact ⟨ψ, by rw [hsplit]; ring⟩
  have hq1coeff : ∀ i < a + 1, q1.coeff i = PowerSeries.coeff i g := by
    intro i hi
    have := (PowerSeries.X_pow_dvd_iff.mp hq1g) i hi
    rw [map_sub, Polynomial.coeff_coe, sub_eq_zero] at this
    exact this.symm
  obtain ⟨u, hu⟩ : Polynomial.X ^ a ∣ q1 := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    rw [hq1coeff i (Nat.lt_succ_of_lt hi)]
    exact PowerSeries.coeff_of_lt_order_toNat i hi
  have hu0 : u.coeff 0 ≠ 0 := by
    have h1 : q1.coeff a = u.coeff 0 := by
      rw [hu, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
    rw [← h1, hq1coeff a (Nat.lt_succ_self a)]
    exact PowerSeries.coeff_order hD

  set q0 : ℂ[X] := eval p P with hq0
  set S2 : ℂ⟦X⟧ := ∑ j ∈ range n,
    ((T.coeff (j + 2) : ℂ[X]) : ℂ⟦X⟧) * PowerSeries.X ^ ((a + 1) * j) * ψ ^ (j + 2) with hS2
  set W : ℂ⟦X⟧ := (u : ℂ⟦X⟧) * ψ + PowerSeries.X * S2 with hW
  have hA : (q1 : ℂ⟦X⟧) * Y = PowerSeries.X ^ (a + 1 + a) * ((u : ℂ⟦X⟧) * ψ) := by
    rw [hu, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, hY]
    ring
  have hB : ∑ j ∈ range n, ((T.coeff (j + 2) : ℂ[X]) : ℂ⟦X⟧) * Y ^ (j + 2) =
      PowerSeries.X ^ (a + 1 + a) * (PowerSeries.X * S2) := by
    rw [hS2, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hY]
    ring
  have hexp2 : (0 : ℂ⟦X⟧) = (q0 : ℂ⟦X⟧) + PowerSeries.X ^ (a + 1 + a) * W := by
    rw [hexp, add_assoc, hA, hB, hW]
    ring
  obtain ⟨r, hr⟩ : Polynomial.X ^ (a + 1 + a) ∣ q0 := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    have hdvd : PowerSeries.X ^ (a + 1 + a) ∣ (q0 : ℂ⟦X⟧) :=
      ⟨-W, by linear_combination -hexp2⟩
    have := (PowerSeries.X_pow_dvd_iff.mp hdvd) i hi
    rwa [Polynomial.coeff_coe] at this
  have hexp3 : (r : ℂ⟦X⟧) + W = 0 := by
    have h1 : PowerSeries.X ^ (a + 1 + a) * ((r : ℂ⟦X⟧) + W) = 0 := by
      rw [hr, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] at hexp2
      linear_combination -hexp2
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (pow_ne_zero _ PowerSeries.X_ne_zero)
    · exact h

  set V : ℂ⟦X⟧ := ((divX u : ℂ[X]) : ℂ⟦X⟧) * ψ + S2 with hV
  have hexp4 : (r : ℂ⟦X⟧) + PowerSeries.C (u.coeff 0) * ψ + PowerSeries.X * V = 0 := by
    rw [← hexp3, hW, hV, coe_eq_X_mul_divX_add u]
    ring

  have hkC : PowerSeries.C (u.coeff 0)⁻¹ * PowerSeries.C (u.coeff 0) = (1 : ℂ⟦X⟧) := by
    rw [← map_mul, inv_mul_cancel₀ hu0, map_one]
  let e : ℕ → ℂ[X] := fun j =>
    if j = 0 then 0 else if j = 1 then -(Polynomial.C (u.coeff 0)⁻¹ * divX u)
      else -(Polynomial.C (u.coeff 0)⁻¹ * T.coeff j * Polynomial.X ^ ((a + 1) * (j - 2)))
  have he0 : e 0 = 0 := by simp [e]
  have he1 : e 1 = -(Polynomial.C (u.coeff 0)⁻¹ * divX u) := by simp [e]
  have he2 (j : ℕ) : e (j + 2) =
      -(Polynomial.C (u.coeff 0)⁻¹ * T.coeff (j + 2) * Polynomial.X ^ ((a + 1) * j)) := by
    simp [e]
  have hsum : ∑ j ∈ range (n + 2), (e j : ℂ⟦X⟧) * ψ ^ j =
      -(PowerSeries.C (u.coeff 0)⁻¹ * V) := by
    rw [sum_range_succ', sum_range_succ', he0, Polynomial.coe_zero, zero_mul, add_zero,
      zero_add, he1, pow_one, hV, mul_add, neg_add]
    conv_lhs => rw [add_comm]
    congr 1
    · rw [Polynomial.coe_neg, Polynomial.coe_mul, Polynomial.coe_C]
      ring
    · rw [hS2, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [he2 j, Polynomial.coe_neg, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X]
      ring
  refine ⟨a + 1, -(Polynomial.C (u.coeff 0)⁻¹ * r), n + 2, e, ?_⟩
  show ψ = ((-(Polynomial.C (u.coeff 0)⁻¹ * r) : ℂ[X]) : ℂ⟦X⟧) +
    PowerSeries.X * ∑ j ∈ range (n + 2), (e j : ℂ⟦X⟧) * ψ ^ j
  rw [hsum, Polynomial.coe_neg, Polynomial.coe_mul, Polynomial.coe_C]
  linear_combination (PowerSeries.C (u.coeff 0)⁻¹) * hexp4 - ψ * hkC

end EisensteinAlgSeries

/-- A complex formal power series that is algebraic over `ℂ[X]` has
coefficients growing at most exponentially: there are real `C` and `R`
with `‖coeff n φ‖ ≤ C * R ^ n` for every `n`.

No positivity condition on `C` or `R` is asserted. -/
public theorem PowerSeries.exists_norm_coeff_le_mul_pow_of_isAlgebraic_complex
    (φ : PowerSeries ℂ) (hφ : IsAlgebraic (Polynomial ℂ) φ) :
    ∃ C R : ℝ, ∀ n : ℕ, ‖PowerSeries.coeff n φ‖ ≤ C * R ^ n := by
  obtain ⟨P, hP, hD⟩ := EisensteinAlgSeries.exists_annihilator_derivative_ne_zero hφ
  obtain ⟨s, c₀, d, e, hψ⟩ := EisensteinAlgSeries.exists_prepared_tail hP hD
  obtain ⟨C, R, hCR⟩ := EisensteinAlgSeries.majorant hψ
  have hB0 : 0 ≤ ∑ i ∈ range s, ‖PowerSeries.coeff i φ‖ := sum_nonneg fun i _ => norm_nonneg _
  have hR1 : 1 ≤ max |R| 1 := le_max_right _ _
  refine ⟨(∑ i ∈ range s, ‖PowerSeries.coeff i φ‖) + |C|, max |R| 1, fun n => ?_⟩
  have h2 : ∑ i ∈ range s, ‖PowerSeries.coeff i φ‖ ≤
      (∑ i ∈ range s, ‖PowerSeries.coeff i φ‖) + |C| := le_add_of_nonneg_right (abs_nonneg C)
  by_cases hn : n < s
  · have h1 : ‖PowerSeries.coeff n φ‖ ≤ ∑ i ∈ range s, ‖PowerSeries.coeff i φ‖ :=
      single_le_sum (f := fun i => ‖PowerSeries.coeff i φ‖) (fun i _ => norm_nonneg _)
        (mem_range.mpr hn)
    exact h1.trans (h2.trans (le_mul_of_one_le_right (hB0.trans h2) (one_le_pow₀ hR1)))
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + s := ⟨n - s, by omega⟩
    have h1 : ‖PowerSeries.coeff (m + s) φ‖ ≤ C * R ^ m := by
      simpa only [PowerSeries.coeff_mk] using hCR m
    have h3 : C * R ^ m ≤ |C| * (max |R| 1) ^ (m + s) :=
      calc C * R ^ m ≤ |C * R ^ m| := le_abs_self _
        _ = |C| * |R| ^ m := by rw [abs_mul, abs_pow]
        _ ≤ |C| * (max |R| 1) ^ m := by
          gcongr
          exact le_max_left _ _
        _ ≤ |C| * (max |R| 1) ^ (m + s) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (Nat.le_add_right m s))
            (abs_nonneg C)
    have h4 : |C| * (max |R| 1) ^ (m + s) ≤
        ((∑ i ∈ range s, ‖PowerSeries.coeff i φ‖) + |C|) * (max |R| 1) ^ (m + s) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB0) (by positivity)
    exact h1.trans (h3.trans h4)
