/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/822.lean` (google-deepmind/formal-conjectures, commit
62f56e8e4dab933a720f649721875c478b0ecf1c): the statement of `erdos_822`, as the definition of
`conjecture`.
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Data.Nat.Totient
public import MathlibExt.Data.Set.Density
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import MathlibExt.NumberTheory.PrimeCounting.ChebyshevThetaLowerBound
import MathlibExt.NumberTheory.PrimeCounting.CalzadoShiftedPrimes
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import MathlibExt.NumberTheory.SelbergLambdaSquaredBound
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic
import Mathlib.Analysis.PSeries
import MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarsh

/-!
# Lower density of the values of n + φ(n)

Ported from FormalConjectures `ErdosProblems/822.lean` (see the adapted-portions header) and
checked against erdosproblems.com/822. `Set.partialDensity` and `Set.lowerDensity` are reused
from `MathlibExt.Data.Set.Density`. The upstream `answer(True)` is dropped.
-/

@[expose] public section

open Filter
open scoped Topology

namespace MathlibExt.NumberTheory.ErdosProblem822Wanted

/-- Positive lower density from an eventual lower bound on partial densities. -/
private theorem lowerDensity_pos_of_eventually_le {S : Set ℕ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ b : ℕ in atTop, c ≤ S.partialDensity Set.univ b) : 0 < S.lowerDensity := by
  have hb : IsBoundedUnder (· ≤ ·) atTop fun b : ℕ => S.partialDensity Set.univ b :=
    isBoundedUnder_of ⟨1, fun b => Set.partialDensity_le_one _ _ b⟩
  exact lt_of_lt_of_le hc (le_liminf_of_le hb.isCoboundedUnder_flip h)

/-- Cauchy–Schwarz on fibres: `|s|² ≤ |g(s)| · #{(x, y) ∈ s² : g x = g y}`. -/
private theorem card_sq_le_card_image_mul_collisions {α β : Type*}
    [DecidableEq β] (s : Finset α) (g : α → β) :
    s.card ^ 2 ≤ (s.image g).card * ((s ×ˢ s).filter fun x => g x.1 = g x.2).card := by
  classical
  have hs : s.card = ∑ y ∈ s.image g, (s.filter fun x => g x = y).card :=
    Finset.card_eq_sum_card_image g s
  have hc : ((s ×ˢ s).filter fun x => g x.1 = g x.2).card =
      ∑ y ∈ s.image g, (s.filter fun x => g x = y).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : α × α => g x.1) (t := s.image g)]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [sq, ← Finset.card_product]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
      · rintro ⟨⟨h1, h4⟩, h2, h5⟩
        exact ⟨⟨⟨h1, h2⟩, h4.trans h5.symm⟩, h4⟩
    · intro x hx
      have hx' := Finset.mem_coe.1 hx
      rw [Finset.mem_filter, Finset.mem_product] at hx'
      exact Finset.mem_image_of_mem g hx'.1.1
  rw [hs, hc]
  exact sq_sum_le_card_mul_sum_sq

/-! ## Prime–cofactor pairs and collisions -/

/-- The pairs `(k, p)` with `1 ≤ k ≤ K`, `p` prime, `K < p` and `k p ≤ N`. -/
private def kpPairs (N K : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 K ×ˢ Finset.range (N + 1)).filter fun x =>
    x.2.Prime ∧ K < x.2 ∧ x.1 * x.2 ≤ N

/-- The value `k p + φ(k p)` attached to a pair. -/
private def kpValue (x : ℕ × ℕ) : ℕ := x.1 * x.2 + Nat.totient (x.1 * x.2)

/-- The cut-off `K = ⌊N^{1/8}⌋` used for the cofactors. -/
private noncomputable def cutoff (N : ℕ) : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / 8)⌋₊

/-- `m / 3 ≤ π(m) log m` for `m ≥ 3`. -/
private theorem div_three_le_primeCounting_mul_log (m : ℕ) (hm : 3 ≤ m) :
    (m : ℝ) / 3 ≤ (Nat.primeCounting m : ℝ) * Real.log m := by
  have h1 := MetaMathlibExt.chebyshev_theta_gt_one_third (m : ℝ) (by exact_mod_cast hm)
  have h2 := Chebyshev.theta_le_psi (m : ℝ)
  have h3 := Chebyshev.psi_le_primeCounting_mul_log m
  linarith

/-- The primes up to `N / k`, apart from at most `K + 1` of them, give pairs with cofactor `k`. -/
private theorem primeCounting_div_le (N K k : ℕ) (hk : 1 ≤ k) :
    Nat.primeCounting (N / k) ≤
      ((Finset.range (N + 1)).filter fun p => p.Prime ∧ K < p ∧ k * p ≤ N).card + (K + 1) := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc (Nat.primesLE (N / k)).card
      ≤ (((Finset.range (N + 1)).filter fun p => p.Prime ∧ K < p ∧ k * p ≤ N) ∪
          Finset.range (K + 1)).card := by
        apply Finset.card_le_card
        intro p hp
        rw [Nat.mem_primesLE] at hp
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
        by_cases hpK : p ≤ K
        · right
          omega
        · left
          have h1 : p * k ≤ N := (Nat.le_div_iff_mul_le hk).1 hp.1
          have h2 : p ≤ N := le_trans (Nat.le_mul_of_pos_right p hk) h1
          refine ⟨by omega, hp.2, by omega, by rw [mul_comm]; exact h1⟩
    _ ≤ _ := by
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_range]

private def selectedPairs (N K : ℕ) (L : Finset ℕ) :=
  (kpPairs N K).filter fun x => x.1 ∈ L

private theorem card_selectedPairs_eq_sum (N K : ℕ) {L : Finset ℕ} (hL : L ⊆ Finset.Icc 1 K) :
    (selectedPairs N K L).card = ∑ k ∈ L,
      ((Finset.range (N + 1)).filter fun p => p.Prime ∧ K < p ∧ k * p ≤ N).card := by
  have he : selectedPairs N K L =
      (L ×ˢ Finset.range (N + 1)).filter fun x => x.2.Prime ∧ K < x.2 ∧ x.1 * x.2 ≤ N := by
    ext x
    simp only [selectedPairs, kpPairs, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩, fun h => ⟨⟨⟨hL h.1.1, h.1.2⟩, h.2⟩, h.1.1⟩⟩
  simp only [he, Finset.card_filter, Finset.sum_product]

private theorem cutoff_pow_le (N : ℕ) : cutoff N ^ 8 ≤ N := by
  have h0 : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by positivity
  have h1 : (cutoff N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := Nat.floor_le h0
  have h2 : (cutoff N : ℝ) ^ 8 ≤ ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h1 8
  have h3 : ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  exact_mod_cast h2.trans h3.le

private theorem card_selectedPairs_ge (L : ℕ → Finset ℕ) {c : ℝ} (hc : 0 < c)
    (hL : ∀ᶠ N : ℕ in atTop, L N ⊆ Finset.Icc 1 (cutoff N) ∧
      c * Real.log N ≤ ∑ k ∈ L N, (k : ℝ)⁻¹) :
    ∀ᶠ N : ℕ in atTop, c / 6 * N ≤ (selectedPairs N (cutoff N) (L N)).card := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 8)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 20736, hL, ht.eventually (eventually_ge_atTop (14 / c + 1))]
    with N hN hL hlarge
  set K := cutoff N with hKdef
  have hKc : 14 ≤ c * (K : ℝ) := by
    have hh : (N : ℝ) ^ ((1 : ℝ) / 8) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [mul_comm, ← div_le_iff₀ hc]
    linarith
  have hK8 : K ^ 8 ≤ N := cutoff_pow_le N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN : 1 ≤ Real.log N := by
    have : Real.exp 1 ≤ N := by
      have := Real.exp_one_lt_d9
      have h' : (2.7182818286 : ℝ) ≤ N := by
        have : (20736 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) this
  have hK1 : 1 ≤ K := Nat.le_floor (by
    norm_num
    exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num))
  have h3K : 3 * K ≤ N := by
    by_cases h : K ≤ 3
    · omega
    have h2 : K ^ 2 ≤ N := (Nat.pow_le_pow_right hK1 (by decide : 2 ≤ 8)).trans hK8
    nlinarith
  -- Per-cofactor lower bound, multiplied by `3 log N`.
  have hterm : ∀ k ∈ L N,
      (N : ℝ) / k - 1 - 3 * Real.log N * (K + 1) ≤ 3 * Real.log N *
        (((Finset.range (N + 1)).filter fun p => p.Prime ∧ K < p ∧ k * p ≤ N).card : ℝ) := by
    intro k hk
    have hk := Finset.mem_Icc.mp (hL.1 hk)
    have hkpos : 0 < k := by omega
    have hk3 : 3 ≤ N / k := by
      rw [Nat.le_div_iff_mul_le hkpos]
      nlinarith
    have hpc := div_three_le_primeCounting_mul_log (N / k) hk3
    have hcnt : (Nat.primeCounting (N / k) : ℝ) ≤
        (((Finset.range (N + 1)).filter fun p => p.Prime ∧ K < p ∧ k * p ≤ N).card : ℝ) +
          (K + 1) := by exact_mod_cast primeCounting_div_le N K k hk.1
    have hdivpos : (0 : ℝ) < ((N / k : ℕ) : ℝ) := by exact_mod_cast (show 0 < N / k by omega)
    have hlogle : Real.log ((N / k : ℕ) : ℝ) ≤ Real.log N :=
      Real.log_le_log hdivpos (by exact_mod_cast Nat.div_le_self N k)
    have hfloor : (N : ℝ) / k - 1 ≤ ((N / k : ℕ) : ℝ) := by
      have h1 : N < N / k * k + k := Nat.lt_div_mul_add hkpos
      have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
      rw [div_sub_one hkR.ne', div_le_iff₀ hkR]
      have : (N : ℝ) < ((N / k : ℕ) : ℝ) * k + k := by exact_mod_cast h1
      linarith
    have hpc0 : (0 : ℝ) ≤ Nat.primeCounting (N / k) := Nat.cast_nonneg _
    have hlog0 : 0 ≤ Real.log ((N / k : ℕ) : ℝ) := Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ N / k by omega))
    have h4 : ((N / k : ℕ) : ℝ) ≤ 3 * (Nat.primeCounting (N / k) : ℝ) * Real.log N := by
      have := mul_le_mul_of_nonneg_left hlogle hpc0
      nlinarith
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  rw [card_selectedPairs_eq_sum N K hL.1]
  push_cast
  let S := ∑ k ∈ L N,
    (((Finset.range (N + 1)).filter fun p => p.Prime ∧ K < p ∧ k * p ≤ N).card : ℝ)
  have hs : ∑ k ∈ L N, (N : ℝ) / k = N * ∑ k ∈ L N, (k : ℝ)⁻¹ := by
    rw [Finset.mul_sum]; rfl
  rw [hs, ← Finset.mul_sum] at hsum
  have hcard : ((L N).card : ℝ) ≤ K := Nat.cast_le.mpr ((Finset.card_le_card hL.1).trans (by simp))
  have hK3 : (K : ℝ) ^ 3 ≤ N := by
    exact_mod_cast (Nat.pow_le_pow_right hK1 (by decide : 3 ≤ 8)).trans hK8
  have hK2 : 14 * (K : ℝ) ^ 2 ≤ c * N := by
    refine (mul_le_mul_of_nonneg_right hKc (sq_nonneg _)).trans ?_
    rw [mul_assoc, ← pow_succ']
    exact mul_le_mul_of_nonneg_left hK3 hc.le
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hl : 0 < Real.log N := by linarith
  have herr : ((L N).card : ℝ) + (L N).card * (3 * Real.log N * (K + 1)) ≤
      Real.log N * (c * N / 2) := by
    have h1 : ((L N).card : ℝ) ≤ Real.log N * K := hcard.trans (by nlinarith)
    have h2 := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 3 * Real.log N * (K + 1) by positivity)
    have h3 : (K : ℝ) + 3 * K * (K + 1) ≤ c * N / 2 := by nlinarith
    linarith only [h1, h2, mul_le_mul_of_nonneg_left h3 hl.le]
  change c / 6 * N ≤ S
  apply le_of_mul_le_mul_left _ (show 0 < 3 * Real.log N by positivity)
  linarith only [hsum, herr, mul_le_mul_of_nonneg_left hL.2 hNpos.le]

private theorem mem_kpPairs {N K : ℕ} {x : ℕ × ℕ} :
    x ∈ kpPairs N K ↔ (1 ≤ x.1 ∧ x.1 ≤ K) ∧ x.2.Prime ∧ K < x.2 ∧ x.1 * x.2 ≤ N := by
  simp only [kpPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, ?_⟩, h2, h3, h4⟩
    have := Nat.le_mul_of_pos_left x.2 (show 0 < x.1 by omega)
    omega

/-- On a pair, `φ(k p) = φ(k) (p - 1)`. -/
private theorem kpValue_eq {N K : ℕ} {x : ℕ × ℕ} (hx : x ∈ kpPairs N K) :
    kpValue x = x.1 * x.2 + Nat.totient x.1 * (x.2 - 1) := by
  rw [mem_kpPairs] at hx
  obtain ⟨⟨hk1, hkK⟩, hp, hKp, -⟩ := hx
  have hcop : Nat.Coprime x.1 x.2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  rw [kpValue, Nat.totient_mul hcop, Nat.totient_prime hp]

/-- The pair is determined by `k p`. -/
private theorem kpPairs_mul_injOn (N K : ℕ) :
    Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (kpPairs N K : Set (ℕ × ℕ)) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, mem_kpPairs] at hx hy
  obtain ⟨⟨hk1, hkK⟩, hp, hKp, -⟩ := hx
  obtain ⟨⟨hl1, hlK⟩, hq, hKq, -⟩ := hy
  simp only at hxy
  have hpq : x.2 = y.2 := by
    have hdvd : x.2 ∣ y.1 * y.2 := ⟨x.1, by rw [← hxy]; ring⟩
    rcases (Nat.Prime.dvd_mul hp).1 hdvd with h | h
    · have := Nat.le_of_dvd (by omega) h
      omega
    · exact (Nat.prime_dvd_prime_iff_eq hp hq).1 h
  have hk : x.1 = y.1 := by
    rw [hpq] at hxy
    exact Nat.eq_of_mul_eq_mul_right (by have := hq.two_le; omega) hxy
  exact Prod.ext hk hpq

/-- There are at most `N` pairs. -/
private theorem card_kpPairs_le (N K : ℕ) : (kpPairs N K).card ≤ N := by
  have h := Finset.card_le_card_of_injOn (fun x : ℕ × ℕ => x.1 * x.2)
    (t := Finset.Icc 1 N) ?_ (kpPairs_mul_injOn N K)
  · simpa using h
  · intro x hx
    rw [Finset.mem_coe, mem_kpPairs] at hx
    obtain ⟨⟨hk1, -⟩, hp, -, hN⟩ := hx
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) hp.ne_zero), hN⟩

/-- For a fixed cofactor the value determines the prime. -/
private theorem eq_of_fst_eq_of_kpValue_eq {N K : ℕ} {x y : ℕ × ℕ} (hx : x ∈ kpPairs N K)
    (hy : y ∈ kpPairs N K) (h1 : x.1 = y.1) (hv : kpValue x = kpValue y) : x = y := by
  rw [kpValue_eq hx, kpValue_eq hy, h1] at hv
  have hp := ((mem_kpPairs.1 hx).2.1).two_le
  have hq := ((mem_kpPairs.1 hy).2.1).two_le
  have hk := (mem_kpPairs.1 hy).1.1
  refine Prod.ext h1 ?_
  rcases lt_trichotomy x.2 y.2 with h | h | h
  · have a1 : y.1 * x.2 < y.1 * y.2 := Nat.mul_lt_mul_of_pos_left h (by omega)
    have a2 : Nat.totient y.1 * (x.2 - 1) ≤ Nat.totient y.1 * (y.2 - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · exact h
  · have a1 : y.1 * y.2 < y.1 * x.2 := Nat.mul_lt_mul_of_pos_left h (by omega)
    have a2 : Nat.totient y.1 * (y.2 - 1) ≤ Nat.totient y.1 * (x.2 - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- The colliding pairs of pairs with different cofactors. -/
private def offDiagonal (N K : ℕ) (L : Finset ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((selectedPairs N K L) ×ˢ (selectedPairs N K L)).filter fun x =>
    x.1.1 ≠ x.2.1 ∧ kpValue x.1 = kpValue x.2

/-- Collisions are the diagonal plus the off-diagonal collisions. -/
private theorem collisions_le_add (N K : ℕ) (L : Finset ℕ) :
    (((selectedPairs N K L) ×ˢ (selectedPairs N K L)).filter fun x =>
      kpValue x.1 = kpValue x.2).card ≤
      N + (offDiagonal N K L).card := by
  have hsub : (((selectedPairs N K L) ×ˢ (selectedPairs N K L)).filter fun x =>
      kpValue x.1 = kpValue x.2) ⊆
      ((selectedPairs N K L).image fun x => (x, x)) ∪ offDiagonal N K L := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_product] at hx
    obtain ⟨⟨h1, h2⟩, hv⟩ := hx
    rw [Finset.mem_union]
    by_cases hfst : x.1.1 = x.2.1
    · left
      have := eq_of_fst_eq_of_kpValue_eq (Finset.mem_filter.mp h1).1
        (Finset.mem_filter.mp h2).1 hfst hv
      rw [Finset.mem_image]
      exact ⟨x.1, h1, Prod.ext rfl this⟩
    · right
      rw [offDiagonal, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨h1, h2⟩, hfst, hv⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have := Finset.card_image_le (s := selectedPairs N K L) (f := fun x => (x, x))
  have := (Finset.card_le_card (show selectedPairs N K L ⊆ kpPairs N K from
    Finset.filter_subset _ _)).trans (card_kpPairs_le N K)
  omega

open Classical in
/-- For cofactors `k ≠ l`, the primes `p` of a pair `(k, p)` whose value is also the value of a pair
`(l, q)`: then `(k + φ(k)) p + φ(l) = (l + φ(l)) q + φ(k)`. -/
private noncomputable def lineCount (N K k l : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter fun p : ℕ => p.Prime ∧ K < p ∧ k * p ≤ N ∧
    ∃ q ∈ Finset.range (N + 1), Nat.Prime q ∧ K < q ∧ l * q ≤ N ∧
      (k + Nat.totient k) * p + Nat.totient l = (l + Nat.totient l) * q + Nat.totient k).card

private theorem line_of_value {k p l q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : k * p + Nat.totient k * (p - 1) = l * q + Nat.totient l * (q - 1)) :
    (k + Nat.totient k) * p + Nat.totient l = (l + Nat.totient l) * q + Nat.totient k := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  ring_nf
  ring_nf at h
  linarith

open Classical in
/-- Off-diagonal collisions are counted by the line counts of the cofactor pairs `k ≠ l`. -/
private theorem card_offDiagonal_le_sum (N K : ℕ) (L : Finset ℕ) :
    (offDiagonal N K L).card ≤ ∑ kl ∈ (L ×ˢ L).filter (fun kl =>
      kl.1 ≠ kl.2), lineCount N K kl.1 kl.2 := by
  set W := (((L ×ˢ L).filter fun kl => kl.1 ≠ kl.2) ×ˢ
    Finset.range (N + 1)).filter fun y => y.2.Prime ∧ K < y.2 ∧ y.1.1 * y.2 ≤ N ∧
      ∃ q ∈ Finset.range (N + 1), Nat.Prime q ∧ K < q ∧ y.1.2 * q ≤ N ∧
        (y.1.1 + Nat.totient y.1.1) * y.2 + Nat.totient y.1.2 =
          (y.1.2 + Nat.totient y.1.2) * q + Nat.totient y.1.1 with hW
  have hWcard : W.card = ∑ kl ∈ (L ×ˢ L).filter (fun kl =>
      kl.1 ≠ kl.2), lineCount N K kl.1 kl.2 := by
    rw [hW, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun kl _ => ?_
    rw [lineCount, Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only
    congr 1
  rw [← hWcard]
  refine Finset.card_le_card_of_injOn (fun x => ((x.1.1, x.2.1), x.1.2)) ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, offDiagonal, Finset.mem_filter, Finset.mem_product] at hx
    obtain ⟨⟨hx1, hx2⟩, hne, hv⟩ := hx
    obtain ⟨hx1, hL1⟩ := Finset.mem_filter.mp hx1
    obtain ⟨hx2, hL2⟩ := Finset.mem_filter.mp hx2
    have e1 := kpValue_eq hx1
    have e2 := kpValue_eq hx2
    have m1 := mem_kpPairs.1 hx1
    have m2 := mem_kpPairs.1 hx2
    dsimp only
    rw [Finset.mem_coe, hW, Finset.mem_filter, Finset.mem_product, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range]
    obtain ⟨⟨m1a, m1b⟩, m1p, m1K, m1N⟩ := m1
    obtain ⟨⟨m2a, m2b⟩, m2p, m2K, m2N⟩ := m2
    have hp1 := Nat.le_mul_of_pos_left x.1.2 (show 0 < x.1.1 by omega)
    have hq1 := Nat.le_mul_of_pos_left x.2.2 (show 0 < x.2.1 by omega)
    refine ⟨⟨⟨⟨hL1, hL2⟩, hne⟩, by omega⟩, m1p, m1K, m1N, x.2.2,
      Finset.mem_range.2 (by omega), m2p, m2K, m2N, ?_⟩
    rw [e1, e2] at hv
    exact line_of_value m1p.one_lt.le m2p.one_lt.le hv
  · intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨⟨hk, hl⟩, hp⟩ := hxy
    rw [Finset.mem_coe, offDiagonal, Finset.mem_filter, Finset.mem_product] at hx hy
    have h1 : x.1 = y.1 := Prod.ext hk hp
    have h2 : x.2 = y.2 := by
      refine eq_of_fst_eq_of_kpValue_eq (Finset.mem_filter.mp hx.1.2).1
        (Finset.mem_filter.mp hy.1.2).1 hl ?_
      rw [← hx.2.2, ← hy.2.2, h1]
    exact Prod.ext h1 h2

/-! ## A sieve for two linear forms -/

open Finset Real MathlibExt.SelbergSieve
open MetaMathlibExt.calzado_shifted_primes_sifted_multiple_le

noncomputable section

/-- The exceptional primes restore one of the two ordinary Euler factors. -/
private def correction (Y D : ℕ) : ℝ :=
  ∏ r ∈ Y.primesLE, if r ∣ D then (1 - (r : ℝ)⁻¹)⁻¹ else 1

private theorem correction_pos (Y D : ℕ) : 0 < correction Y D := by
  apply prod_pos
  intro p hp
  have h : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
  split_ifs
  · exact inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ h))
  · exact zero_lt_one

private theorem product_moment (w f : ℕ → ℝ) (s : Finset ℕ)
    (hw : ∀ p ∈ s, 0 ≤ w p) :
    ∑ t ∈ s.powerset, (∏ p ∈ t, w p) * (∑ p ∈ t, f p) =
      (∏ p ∈ s, (1 + w p)) * ∑ p ∈ s, w p / (1 + w p) * f p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha' : 0 < 1 + w a := by linarith [hw a (mem_insert_self _ _)]
    rw [sum_powerset_insert ha, prod_insert ha, sum_insert ha]
    have he (t : Finset ℕ) (ht : t ∈ s.powerset) :
        (∏ p ∈ insert a t, w p) * (∑ p ∈ insert a t, f p) =
          w a * f a * (∏ p ∈ t, w p) + w a * ((∏ p ∈ t, w p) * ∑ p ∈ t, f p) := by
      have h : a ∉ t := fun h => ha (mem_powerset.mp ht h)
      rw [prod_insert h, sum_insert h]
      ring
    rw [sum_congr rfl he, sum_add_distrib, ← mul_sum, ← mul_sum, ← prod_one_add,
      ih (fun p hp => hw p (mem_insert_of_mem hp))]
    field_simp
    ring

private theorem levelSum_bound (s : BoundingSieve) {Y : ℕ} (hY : 1 < Y)
    (hP : s.prodPrimes = ∏ p ∈ Y.primesLE, p)
    (hν : ∀ p ∈ Y.primesLE, s.nu p ≤ 2 / p) :
    (∏ p ∈ Y.primesLE, (1 - s.nu p)⁻¹) ≤ 2 * levelSum s (Y ^ 32) := by
  let w (p : ℕ) := s.nu p * (1 - s.nu p)⁻¹
  have hprime (p) (hp : p ∈ Y.primesLE) : 0 < s.nu p ∧ s.nu p < 1 := by
    have hd : p ∣ s.prodPrimes := hP.symm ▸ dvd_prod_of_mem (fun n => n) hp
    exact ⟨s.nu_pos_of_prime _ (Nat.prime_of_mem_primesLE hp) hd,
      s.nu_lt_one_of_prime _ (Nat.prime_of_mem_primesLE hp) hd⟩
  have hw (p) (hp : p ∈ Y.primesLE) : 0 ≤ w p :=
    mul_nonneg (hprime p hp).1.le (inv_nonneg.mpr (sub_nonneg.mpr (hprime p hp).2.le))
  have he (p) (hp : p ∈ Y.primesLE) : 1 + w p = (1 - s.nu p)⁻¹ := by
    have := sub_pos.mpr (hprime p hp).2
    unfold w
    field_simp
    ring
  let W := ∏ p ∈ Y.primesLE, (1 + w p)
  have hW : 0 ≤ W := prod_nonneg fun p hp => add_nonneg zero_le_one (hw p hp)
  have hm : (∑ p ∈ Y.primesLE, w p / (1 + w p) * log p) ≤ 16 * log Y := by
    refine le_trans (b := 2 * ∑ p ∈ Y.primesLE, log p / p) ?_ (by
      linarith [Nat.sum_primesLE_log_div_le Y])
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have h : w p / (1 + w p) = s.nu p := by
      rw [he p hp]
      exact mul_div_cancel_right₀ _ (inv_ne_zero (sub_pos.mpr (hprime p hp).2).ne')
    rw [h, ← mul_div_assoc, mul_comm 2, mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_left (hν p hp) (log_natCast_nonneg _)
  let T := Y.primesLE.powerset.filter fun t => (∏ p ∈ t, p) ≤ Y ^ 32
  have hlog : 0 < log Y := log_pos (by exact_mod_cast hY)
  have hkeep : W ≤ 2 * ∑ t ∈ T, ∏ p ∈ t, w p := by
    apply le_of_mul_le_mul_left _ (show 0 < 16 * log Y by positivity)
    calc
      _ ≤ 32 * log Y * W - W * ∑ p ∈ Y.primesLE, w p / (1 + w p) * log p := by
        linarith [mul_le_mul_of_nonneg_left hm hW]
      _ ≤ _ := by
        dsimp only [W, T]
        rw [← product_moment w (fun p => log p) _ hw, prod_one_add, mul_sum,
          ← sum_sub_distrib, sum_filter, ← mul_assoc, mul_sum]
        refine sum_le_sum fun t ht => ?_
        have wt := prod_nonneg (s := t) fun p hp => hw p (mem_powerset.mp ht hp)
        split_ifs with h
        · linarith [mul_nonneg wt (sum_nonneg (s := t) fun p _ => log_natCast_nonneg p)]
        · have hl := log_le_log (by positivity : 0 < ((Y ^ 32 : ℕ) : ℝ))
            (Nat.cast_le.mpr (le_of_not_ge h))
          rw [Nat.cast_pow, log_pow, Nat.cast_prod, log_prod (fun p hp =>
            Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE (mem_powerset.mp ht hp)).ne_zero)] at hl
          norm_num at hl
          linarith [mul_le_mul_of_nonneg_left hl wt]
  rw [← prod_congr rfl he]
  refine hkeep.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  let d (t : Finset ℕ) := ∏ p ∈ t, p
  have hsub (t) (ht : t ∈ T) := mem_powerset.mp (mem_filter.mp ht).1
  have hd (t) (ht : t ∈ T) : d t ∣ s.prodPrimes := by
    rw [hP]; exact prod_dvd_prod_of_subset _ _ (fun p => p) (hsub t ht)
  have hf (t) (ht : t ∈ T) : (d t).primeFactors = t :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primesLE (hsub t ht hp)
  unfold levelSum
  apply sum_le_sum_of_injOn d
  · intro t ht u hu heq
    exact (hf t ht).symm.trans ((congrArg Nat.primeFactors heq).trans (hf u hu))
  · intro n hn
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hn
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd t ht, s.prodPrimes_ne_zero⟩,
      (mem_filter.mp ht).2⟩
  · intro t ht
    rw [BoundingSieve.selbergTerms_apply, ← BoundingSieve.prod_primeFactors_nu (hd t ht),
      hf t ht, ← prod_mul_distrib]
  · intro n hn _
    exact (s.selbergTerms_pos (Nat.mem_divisors.mp (mem_filter.mp hn).1).1).le

private theorem levelSum_corrected (s : BoundingSieve) {Y D : ℕ} (hY : 1 < Y)
    (hP : s.prodPrimes = ∏ p ∈ Y.primesLE, p)
    (hν : ∀ p ∈ Y.primesLE, s.nu p ≤ 2 / p)
    (hl : ∀ p ∈ Y.primesLE, (if p ∣ D then 1 else 2) / (p : ℝ) ≤ s.nu p) :
    log (Y + 1 : ℝ) ^ 2 ≤ correction Y D * (2 * levelSum s (Y ^ 32)) := by
  refine (pow_le_pow_left₀ (log_nonneg (by simp)) (harmonic_le_product Y) 2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (levelSum_bound s hY hP hν)
    (correction_pos Y D).le)
  rw [correction, ← prod_pow, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun p hp => ?_
  have hpr := Nat.prime_of_mem_primesLE hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  have hi := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
  have hd : p ∣ s.prodPrimes := by rw [hP]; exact dvd_prod_of_mem (fun n => n) hp
  have hn := sub_pos.mpr (s.nu_lt_one_of_prime p hpr hd)
  specialize hl p hp
  split_ifs at hl ⊢
  · rw [sq]
    rw [one_div] at hl
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hn (sub_le_sub_left hl 1)) (inv_nonneg.mpr hi.le)
  · rw [one_mul, inv_pow]
    apply inv_anti₀ hn
    rw [div_eq_mul_inv] at hl
    nlinarith [sq_nonneg (p : ℝ)⁻¹]

private def lineRoots (a b u v d : ℕ) [NeZero d] : Finset (ZMod d) :=
  univ.filter fun t => (a * t + u) * (b * t + v) = 0

private def lineDensity (a b u v : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if h : d = 0 then 0 else
    letI : NeZero d := ⟨h⟩
    ((lineRoots a b u v d).card : ℝ) / d, by simp⟩

private theorem lineDensity_apply (a b u v d : ℕ) [NeZero d] :
    lineDensity a b u v d = ((lineRoots a b u v d).card : ℝ) / d := by
  simp [lineDensity, NeZero.ne d]

private theorem lineDensity_mult (a b u v : ℕ) : (lineDensity a b u v).IsMultiplicative := by
  constructor
  · rw [lineDensity_apply]
    have h : lineRoots a b u v 1 = univ := by
      ext; simp [lineRoots, Subsingleton.elim (_ : ZMod 1) 0]
    simp [h]
  intro m n h
  obtain rfl | hm := eq_or_ne m 0
  · simp
  obtain rfl | hn := eq_or_ne n 0
  · simp
  let : NeZero m := ⟨hm⟩
  let : NeZero n := ⟨hn⟩
  have hcard : (lineRoots a b u v (m * n)).card =
      (lineRoots a b u v m).card * (lineRoots a b u v n).card := by
    rw [← card_product]
    apply card_equiv (ZMod.chineseRemainder h).toEquiv
    intro r
    simp only [lineRoots, mem_product, mem_filter, mem_univ, true_and, RingEquiv.toEquiv_eq_coe,
      RingEquiv.coe_toEquiv]
    rw [← (ZMod.chineseRemainder h).map_eq_zero_iff, map_mul, map_add, map_add, map_mul,
      map_mul, map_natCast, map_natCast, map_natCast, map_natCast]
    simp [Prod.ext_iff]
  rw [lineDensity_apply, lineDensity_apply, lineDensity_apply, hcard, Nat.cast_mul,
    Nat.cast_mul, div_mul_div_comm]

private theorem lineRoots_bounds {p a b u v : ℕ} (hp : p.Prime) (hab : a.Coprime b)
    (hu : u.Prime) (hv : v.Prime) (hpu : p < u) (hpv : p < v) :
    0 < lineDensity a b u v p ∧ lineDensity a b u v p < 1 ∧
      lineDensity a b u v p ≤ 2 / p ∧ 1 / (p : ℝ) ≤ lineDensity a b u v p ∧
      (¬ p ∣ a → ¬ p ∣ b → (a : ZMod p) * v ≠ (b : ZMod p) * u →
        2 / (p : ℝ) ≤ lineDensity a b u v p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hu' : (u : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp hu]; exact hpu.ne
  have hv' : (v : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp hv]; exact hpv.ne
  have ha : (a : ZMod p) ≠ 0 ∨ (b : ZMod p) ≠ 0 := by
    by_contra! h
    rw [ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff] at h
    exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd h.1 h.2)
  let S := lineRoots a b u v p
  let x := -(u : ZMod p) / a
  let y := -(v : ZMod p) / b
  have hx (h : (a : ZMod p) ≠ 0) : x ∈ S := by
    have he : (a : ZMod p) * x = -u := mul_div_cancel₀ _ h
    simp [S, lineRoots, he]
  have hy (h : (b : ZMod p) ≠ 0) : y ∈ S := by
    have he : (b : ZMod p) * y = -v := mul_div_cancel₀ _ h
    simp [S, lineRoots, he]
  have h0 : 1 ≤ S.card := card_pos.mpr (ha.elim (fun h => ⟨x, hx h⟩) (fun h => ⟨y, hy h⟩))
  have h1 : S.card < p := by
    refine lt_of_lt_of_eq ?_ (ZMod.card p)
    exact card_lt_univ_of_notMem (x := (0 : ZMod p)) (by simp [S, lineRoots, hu', hv'])
  have h2 : S.card ≤ 2 := by
    have hsub : S ⊆ {x, y} := by
      intro t ht
      rw [mem_insert, mem_singleton]
      rcases mul_eq_zero.mp (mem_filter.mp ht).2 with h | h
      · left
        have hna : (a : ZMod p) ≠ 0 := by intro hna; simp [hna, hu'] at h
        unfold x
        rw [eq_div_iff hna, mul_comm]
        exact eq_neg_of_add_eq_zero_left h
      · right
        have hnb : (b : ZMod p) ≠ 0 := by intro hnb; simp [hnb, hv'] at h
        unfold y
        rw [eq_div_iff hnb, mul_comm]
        exact eq_neg_of_add_eq_zero_left h
    exact (card_le_card hsub).trans (card_le_two)
  rw [lineDensity_apply]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine ⟨div_pos (by exact_mod_cast h0) hp0, (div_lt_one hp0).mpr (by exact_mod_cast h1),
    div_le_div_of_nonneg_right (by exact_mod_cast h2) hp0.le,
    div_le_div_of_nonneg_right (by exact_mod_cast h0) hp0.le, ?_⟩
  intro ha hb hd
  have ha' : (a : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp ha
  have hb' : (b : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hb
  have hxy : x ≠ y := by
    intro hxy
    rw [show x = -(u : ZMod p) / a from rfl, show y = -(v : ZMod p) / b from rfl,
      div_eq_div_iff ha' hb'] at hxy
    apply hd
    linear_combination hxy
  apply div_le_div_of_nonneg_right _ hp0.le
  have hh : 1 < S.card := one_lt_card.mpr ⟨x, hx ha', y, hy hb', hxy⟩
  exact_mod_cast (show 2 ≤ S.card from hh)

private def slope (k : ℕ) : ℕ := k + k.totient

private def discriminant (k l : ℕ) : ℕ :=
  slope k * slope l * ((k.totient : ℤ) - l.totient).natAbs

private def compatible (K k l : ℕ) : Prop :=
  k.totient ≠ l.totient ∧ Nat.gcd (slope k) (slope l) ∣ ((k : ℤ) - l).natAbs ∧
    ∀ r ∈ K.primesLE, r ∣ k.totient → r ∣ l.totient → (r ∣ k ↔ r ∣ l)

open Classical in
private def weight (K Y k l : ℕ) : ℝ :=
  if compatible K k l then
    (Nat.gcd (slope k) (slope l) : ℝ) / (k * (l : ℝ)) * correction Y (discriminant k l)
  else 0

private def boundLevel (N : ℕ) : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / 3072)⌋₊

/-- The simultaneous prime count of two coprime-slope progressions. -/
private theorem linear_sieve {Y X a b u v D : ℕ} (hY : 1 < Y) (hab : a.Coprime b)
    (hu : u.Prime) (hv : v.Prime) (huY : Y < u) (hvY : Y < v)
    (hD : ∀ r ∈ Y.primesLE, ¬r ∣ D → ¬r ∣ a ∧ ¬r ∣ b ∧
      (a : ZMod r) * v ≠ (b : ZMod r) * u) :
    (((range X).filter fun t => (a * t + u).Prime ∧ (b * t + v).Prime).card : ℝ) ≤
      2 * X * correction Y D / log (Y + 1 : ℝ) ^ 2 + (Y : ℝ) ^ 384 := by
  let f (t : ℕ) := (a * t + u) * (b * t + v)
  have hr (p) (hp : p ∈ Y.primesLE) := lineRoots_bounds (Nat.prime_of_mem_primesLE hp) hab hu hv
    ((Nat.mem_primesLE.mp hp).1.trans_lt huY) ((Nat.mem_primesLE.mp hp).1.trans_lt hvY)
  have hprime (p : ℕ) (hp : p.Prime) (hd : p ∣ ∏ q ∈ Y.primesLE, q) : p ∈ Y.primesLE := by
    have he : (∏ q ∈ Y.primesLE, q).primeFactors = Y.primesLE :=
      Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primesLE h
    exact he ▸ Nat.mem_primeFactors.mpr ⟨hp, hd, (squarefree_primorial Y).ne_zero⟩
  let s : BoundingSieve := {
    support := (range X).image f
    prodPrimes := ∏ p ∈ Y.primesLE, p
    prodPrimes_squarefree := squarefree_primorial Y
    weights := fun n => ((range X).filter fun t => f t = n).card
    weights_nonneg := fun _ => Nat.cast_nonneg _
    totalMass := X
    nu := lineDensity a b u v
    nu_mult := lineDensity_mult a b u v
    nu_pos_of_prime := fun p hp hd => (hr p (hprime p hp hd)).1
    nu_lt_one_of_prime := fun p hp hd => (hr p (hprime p hp hd)).2.1 }
  have hcount (P : ℕ → Prop) [DecidablePred P] :
      (∑ n ∈ s.support, if P n then s.weights n else 0) =
        (((range X).filter fun t => P (f t)).card : ℝ) := by
    have hm : ∀ t ∈ range X, f t ∈ s.support := fun _ ht => mem_image_of_mem _ ht
    rw [← sum_boole, ← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun n _ => ?_
    trans ∑ _t ∈ (range X).filter (fun t => f t = n), if P n then (1 : ℝ) else 0
    · simp [sum_ite_irrel, s]
    · exact sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
  have hrem (d) (hd : d ∣ s.prodPrimes) : |s.rem d| ≤ (d : ℝ) := by
    let : NeZero d := ⟨ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd⟩
    have he : ((range X).filter fun t : ℕ => (t : ZMod d) ∈ lineRoots a b u v d) =
        ((range X).filter fun t => d ∣ f t) := by
      ext t
      simp [lineRoots, f, ← ZMod.natCast_eq_zero_iff]
    have hh := class_error X (lineRoots a b u v d)
    rw [he] at hh
    rw [BoundingSieve.rem, BoundingSieve.multSum, hcount]
    change |(_ : ℝ) - lineDensity a b u v d * X| ≤ _
    rw [lineDensity_apply, div_mul_eq_mul_div, mul_div_assoc]
    exact hh.trans (Nat.cast_le.mpr ((card_le_univ _).trans_eq (ZMod.card d)))
  have hν (d) (hd : d ∣ s.prodPrimes) : 1 ≤ (d : ℝ) * s.nu d := by
    let : NeZero d := ⟨ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd⟩
    have hpos : 0 < lineDensity a b u v d := BoundingSieve.nu_pos_of_dvd_prodPrimes hd
    change 1 ≤ (d : ℝ) * lineDensity a b u v d
    rw [lineDensity_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d))]
    rw [lineDensity_apply, div_pos_iff_of_pos_right (Nat.cast_pos.mpr (NeZero.pos d))] at hpos
    exact_mod_cast (show 1 ≤ (lineRoots a b u v d).card from Nat.cast_pos.mp hpos)
  have hR : 1 ≤ Y ^ 32 := Nat.one_le_pow _ _ hY.le
  have herr := levelWeights_errSum_le s _ hR hν hrem
  rw [Nat.cast_pow, ← pow_mul] at herr
  have hlevel : log (Y + 1 : ℝ) ^ 2 ≤ correction Y D * (2 * levelSum s (Y ^ 32)) := by
    apply levelSum_corrected s hY rfl (fun p hp => (hr p hp).2.2.1)
    intro p hp
    split_ifs with hd
    · exact (hr p hp).2.2.2.1
    obtain ⟨ha, hb, hne⟩ := hD p hp hd
    exact (hr p hp).2.2.2.2 ha hb hne
  have hlog : 0 < log (Y + 1 : ℝ) := log_pos (by exact_mod_cast (show 1 < Y + 1 by omega))
  have hg : 0 < levelSum s (Y ^ 32) := zero_lt_one.trans_le (levelSum_ge_one _ _ hR)
  refine le_trans (b := s.siftedSum) ?_ ((siftedSum_le_totalMass_div_levelSum_add_errSum
    s _ hR).trans (add_le_add ?_ herr))
  · rw [BoundingSieve.siftedSum, hcount]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro t ht
    obtain ⟨ht, hp, hq⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨ht, ?_⟩
    change (∏ p ∈ Y.primesLE, p).Coprime (f t)
    refine Nat.coprime_prod_left_iff.mpr fun r hr' => ?_
    obtain ⟨hrY, hpr⟩ := Nat.mem_primesLE.mp hr'
    exact ((Nat.coprime_primes hpr hp).mpr (by omega)).mul_right
      ((Nat.coprime_primes hpr hq).mpr (by omega))
  · change (X : ℝ) / levelSum s (Y ^ 32) ≤ _
    rw [div_le_div_iff₀ hg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hlevel (Nat.cast_nonneg X)]

private theorem weight_nonneg (K Y k l : ℕ) : 0 ≤ weight K Y k l := by
  unfold weight
  split_ifs
  · exact mul_nonneg (by positivity) (correction_pos _ _).le
  · exact le_rfl

private theorem line_compatible {k l K u v : ℕ}
    (hu : u.Prime) (hv : v.Prime) (hKu : K < u) (hKv : K < v)
    (h : slope k * u + l.totient = slope l * v + k.totient)
    (hne : k.totient ≠ l.totient) : compatible K k l := by
  refine ⟨hne, ?_, ?_⟩
  · let g := Nat.gcd (slope k) (slope l)
    have ha : (slope k : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_left _ _)
    have hb : (slope l : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_right _ _)
    have he := congrArg (Nat.cast : ℕ → ZMod g) h
    simp only [Nat.cast_add, Nat.cast_mul, ha, hb, zero_mul, zero_add] at he
    simp only [slope, Nat.cast_add] at ha hb
    rw [← Int.natCast_dvd, ← Nat.modEq_iff_dvd, ← ZMod.natCast_eq_natCast_iff]
    change (l : ZMod g) = (k : ZMod g)
    linear_combination hb - ha - he
  · intro r hr hrk hrl
    obtain ⟨hrK, hrp⟩ := Nat.mem_primesLE.mp hr
    have hru : ¬r ∣ u := mt (Nat.prime_dvd_prime_iff_eq hrp hu).mp (hrK.trans_lt hKu).ne
    have hrv : ¬r ∣ v := mt (Nat.prime_dvd_prime_iff_eq hrp hv).mp (hrK.trans_lt hKv).ne
    have hh : r ∣ slope k * u ↔ r ∣ slope l * v := by
      rw [Nat.dvd_add_iff_left hrl, h, ← Nat.dvd_add_iff_left hrk]
    rw [hrp.dvd_mul, hrp.dvd_mul, or_iff_left hru, or_iff_left hrv, slope, slope,
      ← Nat.dvd_add_iff_left hrk, ← Nat.dvd_add_iff_left hrl] at hh
    exact hh

private theorem prime_line_param {a b g u v p q : ℕ} (ha : 0 < a) (hg : 0 < g)
    (hc : a.Coprime b) (hu : u ≤ p)
    (he : g * b * p + g * a * v = g * b * u + g * a * q) :
    ∃ t : ℕ, a * t + u = p ∧ b * t + v = q := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hu
  have h1 : g * (b * r + a * v) = g * (a * q) := by
    linarith only [he]
  have h2 := Nat.eq_of_mul_eq_mul_left hg h1
  have hd : a ∣ b * r := (Nat.dvd_add_iff_left (dvd_mul_right a v)).mpr (h2 ▸ dvd_mul_right a q)
  obtain ⟨t, rfl⟩ := hc.dvd_of_dvd_mul_left hd
  refine ⟨t, add_comm _ _, Nat.eq_of_mul_eq_mul_left ha ?_⟩
  rw [← h2]
  ring

private theorem line_discriminant {a b g k l u v r : ℕ}
    (ha : g * a = slope l) (hb : g * b = slope k)
    (h : slope k * u + l.totient = slope l * v + k.totient)
    (hr : ¬r ∣ discriminant k l) :
    ¬r ∣ a ∧ ¬r ∣ b ∧ (a : ZMod r) * v ≠ (b : ZMod r) * u := by
  unfold discriminant at hr
  refine ⟨fun hd => hr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (ha ▸ dvd_mul_of_dvd_right hd g) _) _), fun hd => hr (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (hb ▸ dvd_mul_of_dvd_right hd g) _) _), ?_⟩
  intro he
  apply hr
  apply dvd_mul_of_dvd_right
  rw [← Int.natCast_dvd, ← Nat.modEq_iff_dvd, ← ZMod.natCast_eq_natCast_iff]
  rw [← hb, ← ha, mul_assoc, mul_assoc] at h
  have hh := congrArg (Nat.cast : ℕ → ZMod r) h
  simp only [Nat.cast_add, Nat.cast_mul, he] at hh
  exact add_left_cancel hh

private theorem lineLength_le {k l g a N : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hg : 0 < g) (he : l ≤ g * a) (hkl : k * l ≤ N) :
    (((N / (k * a) + 1 : ℕ) : ℝ)) ≤ 2 * N * ((g : ℝ) / (k * (l : ℝ))) := by
  have h1 : N / (k * a) * (k * l) ≤ N * g := by
    calc
      _ ≤ N / (k * a) * (k * (g * a)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)
      _ = N / (k * a) * (k * a) * g := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have h2 := hkl.trans (Nat.le_mul_of_pos_right N hg)
  exact_mod_cast (show (N / (k * a) + 1) * (k * l) ≤ 2 * N * g by
    rw [add_mul, one_mul, mul_assoc]; omega)

/-! ## The contribution of one cofactor pair -/

open Classical in
private theorem lineCount_estimate {K Y N k l : ℕ} (hk : k ∈ Icc 1 K) (hl : l ∈ Icc 1 K)
    (hkl : k ≠ l) (hKY : Y ^ 384 ≤ K) (hY : 1 < Y) (hKN : K ^ 2 ≤ N) :
    (lineCount N K k l : ℝ) ≤
      4 * N * weight K Y k l / log (Y + 1 : ℝ) ^ 2 + 2 * K := by
  obtain ⟨hk, hkK⟩ := mem_Icc.mp hk
  obtain ⟨hl, hlK⟩ := mem_Icc.mp hl
  let S := (range (N + 1)).filter fun p : ℕ => p.Prime ∧ K < p ∧ k * p ≤ N ∧
    ∃ q ∈ range (N + 1), Nat.Prime q ∧ K < q ∧ l * q ≤ N ∧
      slope k * p + l.totient = slope l * q + k.totient
  change (S.card : ℝ) ≤ _
  have memS {p : ℕ} (hp : p ∈ S) : p.Prime ∧ K < p ∧ k * p ≤ N ∧
      ∃ q ∈ range (N + 1), Nat.Prime q ∧ K < q ∧ l * q ≤ N ∧
        slope k * p + l.totient = slope l * q + k.totient := by
    simp only [S, mem_filter] at hp
    exact hp.2
  have hw := weight_nonneg K Y k l
  by_cases heq : k.totient = l.totient
  · have hs : S ⊆ Icc 1 (2 * K) := by
      intro p hp
      obtain ⟨hpr, _, _, q, _, hq, _, _, hh⟩ := memS hp
      rw [heq] at hh
      have hmul := Nat.add_right_cancel hh
      have hd : p ∣ slope l * q := hmul ▸ dvd_mul_left p (slope k)
      rcases hpr.dvd_mul.mp hd with h | h
      · have hle := Nat.le_of_dvd (by unfold slope; omega : 0 < slope l) h
        exact mem_Icc.mpr ⟨hpr.pos, by unfold slope at hle; have := Nat.totient_le l; omega⟩
      · have hpq := (Nat.prime_dvd_prime_iff_eq hpr hq).mp h
        rw [hpq] at hmul
        have hsl := Nat.eq_of_mul_eq_mul_right hq.pos hmul
        unfold slope at hsl
        omega
    have hcard : S.card ≤ 2 * K := (card_le_card hs).trans (by simp)
    exact (show (S.card : ℝ) ≤ 2 * K by exact_mod_cast hcard).trans
      (le_add_of_nonneg_left (by positivity))
  by_cases hs : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero]
    positivity
  let u := S.min' hs
  obtain ⟨hu, hKu, _, v, _, hv, hKv, _, he⟩ := memS (S.min'_mem hs)
  have he' : slope k * u + l.totient = slope l * v + k.totient := he
  have hc := line_compatible hu hv hKu hKv he' heq
  let g := Nat.gcd (slope k) (slope l)
  let a := slope l / g
  let b := slope k / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by unfold slope; omega)
  have ha : g * a = slope l := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hb : g * b = slope k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hal : l ≤ g * a := ha.symm ▸ Nat.le_add_right l l.totient
  have ha0 : 0 < a := Nat.pos_of_mul_pos_left (hl.trans hal)
  have hab : a.Coprime b := (Nat.coprime_div_gcd_div_gcd hg).symm
  let X := N / (k * a) + 1
  have hY' : Y ≤ K := by
    have h (n : ℕ) (hn : n ≠ 0) (h : Y ^ n ≤ K) := (Nat.le_self_pow hn Y).trans h
    exact h 384 (by decide) hKY
  have hsieve := linear_sieve (X := X) (D := discriminant k l) hY hab hu hv
    (hY'.trans_lt hKu) (hY'.trans_lt hKv) (fun _ _ => line_discriminant ha hb he')
  have hcard : S.card ≤ ((range X).filter fun t => (a * t + u).Prime ∧ (b * t + v).Prime).card := by
    apply card_le_card_of_surjOn (fun t => a * t + u)
    intro p hp
    have hup : u ≤ p := min'_le S _ hp
    obtain ⟨hpr, _, hkp, q, _, hq, _, _, hline⟩ := memS hp
    have heq' : g * b * p + g * a * v = g * b * u + g * a * q := by
      rw [ha, hb]; omega
    obtain ⟨t, ht, ht'⟩ := prime_line_param ha0 hg hab hup heq'
    refine ⟨t, mem_filter.mpr ⟨mem_range.mpr ?_, by rw [ht, ht']; exact ⟨hpr, hq⟩⟩, ht⟩
    apply Nat.lt_succ_of_le
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < k * a)]
    calc t * (k * a) = k * (a * t) := by ring
         _ ≤ k * p := Nat.mul_le_mul_left _ (by omega)
         _ ≤ N := hkp
  refine (Nat.cast_le.mpr hcard).trans (hsieve.trans (add_le_add ?_ ?_))
  · have hklN : k * l ≤ N := (Nat.mul_le_mul hkK hlK).trans (by simpa [sq] using hKN)
    have hlen := lineLength_le hk hl hg hal hklN
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [weight, ite_eq_left hc]
    change 2 * (X : ℝ) * correction Y (discriminant k l) ≤
      4 * N * ((g : ℝ) / (k * (l : ℝ)) * correction Y (discriminant k l))
    linarith only [mul_le_mul_of_nonneg_right hlen (correction_pos Y (discriminant k l)).le]
  · exact_mod_cast (show Y ^ 384 ≤ 2 * K by omega)

/-! ## Products over common prime divisors of the totients -/

private def seed (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

private def seedMass (B : Finset ℕ) : ℝ := ∏ p ∈ B, (1 + (p : ℝ)⁻¹)

private def commonCost (p : ℕ) (s t : Finset ℕ) : ℝ :=
  if p ∣ (seed s).totient ∧ p ∣ (seed t).totient then
    if p ∈ s then (if p ∈ t then (p : ℝ) ^ 2 / (p - 1 : ℝ) else 0)
    else (if p ∈ t then 0 else p / (p - 1 : ℝ))
  else 1

private def seedPair (B s t : Finset ℕ) : ℝ :=
  (∏ p ∈ B, commonCost p s t) / ((seed s : ℝ) * seed t)

private theorem seedPair_nonneg (B s t : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    0 ≤ seedPair B s t := by
  refine div_nonneg (prod_nonneg ?_) (by positivity)
  intro p hp
  have h : (1 : ℝ) < p := by exact_mod_cast (hB p hp).one_lt
  have h' := sub_pos.mpr h
  unfold commonCost
  split_ifs <;> positivity

private theorem prime_not_dvd_seed {p : ℕ} {s : Finset ℕ} (hp : p.Prime)
    (hs : ∀ q ∈ s, q.Prime) (h : p ∉ s) : ¬p ∣ seed s := by
  have hs0 : seed s ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (hs q hq).ne_zero
  have hid : (seed s).primeFactors = s := Nat.primeFactors_prod hs
  exact fun hd => h (hid ▸ Nat.mem_primeFactors.mpr ⟨hp, hd, hs0⟩)

private theorem prime_dvd_seed_insert {p q : ℕ} {s : Finset ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≤ q) (hs : ∀ r ∈ s, r.Prime) (h : p ∉ s) :
    q ∣ (seed (insert p s)).totient ↔ q ∣ (seed s).totient := by
  have hc := hp.coprime_iff_not_dvd.mpr (prime_not_dvd_seed hp hs h)
  have hn : ¬q ∣ p - 1 := fun hd => by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
    have := hp.one_lt
    omega
  have he : seed (insert p s) = p * seed s := prod_insert h
  rw [he, Nat.totient_mul hc, Nat.totient_prime hp, hq.dvd_mul, or_iff_right hn]

private theorem seedPair_step {p : ℕ} {B s t : Finset ℕ} (hp : p.Prime)
    (hB : ∀ q ∈ B, q.Prime) (hlt : ∀ q ∈ B, p < q) (hs : s ⊆ B) (ht : t ⊆ B) :
    seedPair (insert p B) s t + seedPair (insert p B) s (insert p t) +
        (seedPair (insert p B) (insert p s) t + seedPair (insert p B) (insert p s) (insert p t)) ≤
      ((p + 1 : ℝ) / (p - 1 : ℝ)) * seedPair B s t := by
  have hpB : p ∉ B := fun h => (hlt _ h).false
  have hps : p ∉ s := fun h => hpB (hs h)
  have hpt : p ∉ t := fun h => hpB (ht h)
  have hds := fun q (hq : q.Prime) (hle : p ≤ q) =>
    prime_dvd_seed_insert hp hq hle (fun r hr => hB r (hs hr)) hps
  have hdt := fun q (hq : q.Prime) (hle : p ≤ q) =>
    prime_dvd_seed_insert hp hq hle (fun r hr => hB r (ht hr)) hpt
  have cc (q) (hq : q ∈ B) : commonCost q s (insert p t) = commonCost q s t ∧
      commonCost q (insert p s) t = commonCost q s t ∧
      commonCost q (insert p s) (insert p t) = commonCost q s t := by
    have h := hlt q hq
    simp only [commonCost, hds q (hB q hq) h.le, hdt q (hB q hq) h.le, mem_insert,
      h.ne', false_or, and_self]
  have h0 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpos : (0 : ℝ) < p := by linarith
  have hd := sub_pos.mpr h0
  have his : seed (insert p s) = p * seed s := prod_insert hps
  have hit : seed (insert p t) = p * seed t := prod_insert hpt
  have he : seedPair (insert p B) s t + seedPair (insert p B) s (insert p t) +
        (seedPair (insert p B) (insert p s) t + seedPair (insert p B) (insert p s) (insert p t)) =
      (if p ∣ (seed s).totient ∧ p ∣ (seed t).totient then (p + 1 : ℝ) / (p - 1 : ℝ)
        else (1 + (p : ℝ)⁻¹) ^ 2) * seedPair B s t := by
    simp only [seedPair, prod_insert hpB, prod_congr (s₁ := B) rfl (fun q hq => (cc q hq).1),
      prod_congr (s₁ := B) rfl (fun q hq => (cc q hq).2.1),
      prod_congr (s₁ := B) rfl (fun q hq => (cc q hq).2.2)]
    simp only [commonCost, hds p hp le_rfl, hdt p hp le_rfl, mem_insert, hps, hpt,
      true_or, ite_true, ite_false]
    by_cases hh : p ∣ (seed s).totient ∧ p ∣ (seed t).totient
    · simp only [ite_eq_left hh, his, hit, Nat.cast_mul, zero_mul, zero_div, add_zero, zero_add]
      simp only [div_eq_mul_inv, mul_inv]
      field_simp
    · simp only [ite_eq_right hh, his, hit, Nat.cast_mul, one_mul, div_eq_mul_inv, mul_inv]
      ring
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (seedPair_nonneg B s t hB)
  split_ifs
  · exact le_rfl
  · field_simp
    linarith

private theorem seedPair_sum_le_prod {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) :
    (∑ s ∈ B.powerset, ∑ t ∈ B.powerset, seedPair B s t) ≤
      ∏ p ∈ B, ((p + 1 : ℝ) / (p - 1 : ℝ)) := by
  induction B using Finset.induction_on_min with
  | empty => simp [seedPair, seed]
  | @insert p B hlt ih =>
    have h := hB p (mem_insert_self _ _)
    have hp : p ∉ B := fun hp => (hlt _ hp).false
    have hb (q) (hq : q ∈ B) := hB q (mem_insert_of_mem hq)
    have hd : (1 : ℝ) < p := by exact_mod_cast h.one_lt
    rw [prod_insert hp, sum_powerset_insert hp, ← sum_add_distrib]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hb)
      (div_nonneg (by positivity) (sub_nonneg.mpr hd.le)))
    rw [mul_sum]
    refine sum_le_sum fun s hs => ?_
    rw [sum_powerset_insert hp, sum_powerset_insert hp, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, mul_sum]
    exact sum_le_sum fun t ht => seedPair_step h hb hlt (mem_powerset.mp hs) (mem_powerset.mp ht)

private theorem correction_prod_le {B : Finset ℕ} {J : ℕ} (hB : B ⊆ J.primesLE) :
    (∏ p ∈ B, ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1))) ≤ 2 := by
  let f (m : ℕ) := (m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1)
  have he (j : ℕ) (hj : 1 ≤ j) : (∏ p ∈ Icc 2 j, f p) = 2 * j / (j + 1 : ℝ) := by
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      rw [prod_Icc_succ_top (by omega), ih]
      unfold f
      push_cast
      have h : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have : 0 < (j + 1 : ℝ) ^ 2 - 1 := by nlinarith
      field_simp
      ring
  have hs : B ⊆ Icc 2 (J + 1) := by
    intro p hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp (hB hp)
    exact mem_Icc.mpr ⟨hpr.two_le, by omega⟩
  change (∏ p ∈ B, f p) ≤ 2
  have hf (p) (hp : p ∈ Icc 2 (J + 1)) : 1 ≤ f p := by
    have h : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    unfold f
    rw [le_div_iff₀ (by nlinarith)]
    linarith
  refine (prod_le_prod_of_subset_of_one_le₀ hs (fun p hp => zero_le_one.trans (hf p (hs hp)))
    (fun p hp _ => hf p hp)).trans ?_
  rw [he (J + 1) (by omega), div_le_iff₀ (by positivity)]
  linarith

private theorem seedPair_sum_le {B : Finset ℕ} {J : ℕ} (hB : B ⊆ J.primesLE) :
    (∑ s ∈ B.powerset, ∑ t ∈ B.powerset, seedPair B s t) ≤ 2 * seedMass B ^ 2 := by
  have h (p) (hp : p ∈ B) := Nat.prime_of_mem_primesLE (hB hp)
  refine (seedPair_sum_le_prod h).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (correction_prod_le hB) (sq_nonneg _))
  rw [seedMass, ← prod_pow, ← prod_mul_distrib]
  apply le_of_eq
  refine prod_congr rfl fun p hp => ?_
  have h1 : (1 : ℝ) < p := by exact_mod_cast (h p hp).one_lt
  have h2 : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  have h3 : 0 < (p : ℝ) := by linarith
  have h4 := sub_pos.mpr h1
  field_simp
  ring

private theorem truncated_seedMass {B : Finset ℕ} {J : ℕ} (hB : B ⊆ J.primesLE) (hJ : 1 < J) :
    seedMass B ≤ 2 * ∑ s ∈ B.powerset with seed s ≤ J ^ 16, (seed s : ℝ)⁻¹ := by
  have hpos := log_pos (by exact_mod_cast hJ : (1 : ℝ) < J)
  have hW : 0 ≤ seedMass B := prod_nonneg fun _ _ => by positivity
  have hsum : (∑ p ∈ B, (p : ℝ)⁻¹ / (1 + (p : ℝ)⁻¹) * log p) ≤ 8 * log J := by
    refine le_trans ?_ (Nat.sum_primesLE_log_div_le J)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hB fun p _ _ =>
      div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p))
    refine sum_le_sum fun p _ => ?_
    rw [div_eq_mul_inv (log p), mul_comm (log p)]
    exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by simp)) (log_natCast_nonneg p)
  apply le_of_mul_le_mul_left _ (show 0 < 8 * log J by positivity)
  calc
    _ ≤ 16 * log J * seedMass B - seedMass B *
        ∑ p ∈ B, (p : ℝ)⁻¹ / (1 + (p : ℝ)⁻¹) * log p := by
      linarith [mul_le_mul_of_nonneg_left hsum hW]
    _ ≤ _ := by
      unfold seedMass
      rw [← product_moment (fun p => (p : ℝ)⁻¹) (fun p => log p) B (fun _ _ => by positivity),
        prod_one_add, mul_sum, ← sum_sub_distrib, sum_filter, ← mul_assoc, mul_sum]
      refine sum_le_sum fun t ht => ?_
      have he : (∏ p ∈ t, (p : ℝ)⁻¹) = (seed t : ℝ)⁻¹ := by
        rw [prod_inv_distrib, seed, Nat.cast_prod]
      rw [he]
      have ht0 : 0 ≤ (seed t : ℝ)⁻¹ := by positivity
      split_ifs with h
      · linarith [mul_nonneg ht0 (sum_nonneg (s := t) fun p _ => log_natCast_nonneg p)]
      · have hl := log_le_log (by positivity : 0 < ((J ^ 16 : ℕ) : ℝ)) (Nat.cast_le.mpr
          (le_of_not_ge h))
        rw [Nat.cast_pow, log_pow, seed, Nat.cast_prod, log_prod (fun p hp =>
          Nat.cast_ne_zero.mpr
            (Nat.prime_of_mem_primesLE (hB (mem_powerset.mp ht hp))).ne_zero)] at hl
        norm_num at hl
        linarith [mul_le_mul_of_nonneg_left hl ht0]

private theorem seedMass_le {B : Finset ℕ} {J : ℕ} (hB : B ⊆ J.primesLE) (hJ : 1 < J)
    (hlog : 1 ≤ log (J + 1 : ℝ)) : seedMass B ≤ 34 * log (J + 1 : ℝ) := by
  have hs : (∑ s ∈ B.powerset with seed s ≤ J ^ 16, (seed s : ℝ)⁻¹) ≤
      ∑ n ∈ Icc 1 (J ^ 16), (n : ℝ)⁻¹ := by
    have hpr (s) (hs : s ∈ B.powerset.filter fun t => seed t ≤ J ^ 16) (p) (hp : p ∈ s) :=
      Nat.prime_of_mem_primesLE (hB (mem_powerset.mp (mem_filter.mp hs).1 hp))
    apply sum_le_sum_of_injOn seed
    · intro s hs t ht he
      exact (Nat.primeFactors_prod (hpr s hs)).symm.trans
        ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hpr t ht)))
    · intro n hn
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hn
      exact mem_Icc.mpr ⟨prod_pos fun p hp => (hpr s hs p hp).pos, (mem_filter.mp hs).2⟩
    · exact fun _ _ => le_rfl
    · exact fun _ _ _ => by positivity
  have hh := harmonic_le_one_add_log (J ^ 16)
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  rw [log_pow] at hh
  norm_num at hh
  have hl : log J ≤ log (J + 1 : ℝ) := log_le_log (by positivity) (by linarith)
  linarith [truncated_seedMass hB hJ]

private def family (B : Finset ℕ) (F : Finset ℕ → Finset ℕ) := B.powerset.biUnion F

private theorem sum_family_le {B : Finset ℕ} {F : Finset ℕ → Finset ℕ} {K Y : ℕ} {C : ℝ}
    (hC : 0 < C) (hB : B ⊆ Y.primesLE) (hY : 1 < Y) (hlog : 1 ≤ log (Y + 1 : ℝ))
    (hd : (B.powerset : Set (Finset ℕ)).PairwiseDisjoint F)
    (hpair : ∀ s ∈ B.powerset, ∀ t ∈ B.powerset,
      (∑ k ∈ F s, ∑ l ∈ F t, weight K Y k l) ≤ C * seedPair B s t) :
    (∑ kl ∈ (family B F ×ˢ family B F).filter (fun kl => kl.1 ≠ kl.2),
      weight K Y kl.1 kl.2) ≤ (2 * 34 ^ 2 * C) * log (Y + 1 : ℝ) ^ 2 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => weight_nonneg _ _ _ _)) ?_
  rw [sum_product, family, sum_biUnion hd]
  calc
    _ ≤ C * ∑ s ∈ B.powerset, ∑ t ∈ B.powerset, seedPair B s t := by
      rw [mul_sum]
      refine sum_le_sum fun s hs => ?_
      simp_rw [sum_biUnion hd]
      rw [sum_comm, mul_sum]
      exact sum_le_sum fun t ht => hpair s hs t ht
    _ ≤ C * (2 * (34 * log (Y + 1 : ℝ)) ^ 2) := by
      have hm : 0 ≤ seedMass B := prod_nonneg fun _ _ => by positivity
      exact mul_le_mul_of_nonneg_left ((seedPair_sum_le hB).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm (seedMass_le hB hY hlog) 2)
          (by norm_num))) hC.le
    _ = _ := by ring

/-! ## Seeds of bounded size and reciprocal mass -/

private def seedPrimes (A J : ℕ) := J.primesLE \ A.primesLE

private def goodSeeds (A J : ℕ) := ((seedPrimes A J).powerset).filter fun s =>
  seed s ≤ J ^ 16 ∧ (∑ p ∈ s, (p : ℝ)⁻¹) ≤ 4 / (A + 1 : ℝ)

private theorem log_le_seedMass (J : ℕ) : log (J + 1 : ℝ) ≤ 2 * seedMass J.primesLE := by
  have h0 : 0 ≤ seedMass J.primesLE := prod_nonneg fun _ _ => by positivity
  refine (harmonic_le_product J).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (correction_prod_le (J := J) (B := J.primesLE) Subset.rfl) h0))
  rw [seedMass, ← prod_mul_distrib]
  apply le_of_eq
  refine prod_congr rfl fun p hp => ?_
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
  have h2 : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  have h3 : 0 < (p : ℝ) := by linarith
  have h4 := sub_pos.mpr (inv_lt_one_of_one_lt₀ h1)
  field_simp
  ring

private theorem seedMass_sdiff {A J : ℕ} (hAJ : A ≤ J) :
    seedMass (seedPrimes A J) * seedMass A.primesLE = seedMass J.primesLE :=
  prod_sdiff (Nat.primesLE_mono hAJ)

private theorem seed_moment {A J : ℕ} (hAJ : A ≤ J) :
    (∑ s ∈ (seedPrimes A J).powerset, (seed s : ℝ)⁻¹ * ∑ p ∈ s, (p : ℝ)⁻¹) ≤
      seedMass (seedPrimes A J) * (A + 1 : ℝ)⁻¹ := by
  have he (p : ℕ) (hp : 0 < p) :
      (p : ℝ)⁻¹ / (1 + (p : ℝ)⁻¹) * (p : ℝ)⁻¹ = (p : ℝ)⁻¹ - (p + 1 : ℝ)⁻¹ := by
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hh : 0 < 1 + (p : ℝ)⁻¹ := by positivity
    field_simp
    ring
  have ht (j : ℕ) (hj : A ≤ j) :
      (∑ p ∈ Icc (A + 1) j, ((p : ℝ)⁻¹ - (p + 1 : ℝ)⁻¹)) =
        (A + 1 : ℝ)⁻¹ - (j + 1 : ℝ)⁻¹ := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [sum_Icc_succ_top (by omega), ih, Nat.cast_succ]
      ring
  have hB : seedPrimes A J ⊆ Icc (A + 1) J := by
    intro p hp
    obtain ⟨hp, hpa⟩ := mem_sdiff.mp hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨lt_of_not_ge (fun h => hpa (Nat.mem_primesLE.mpr ⟨h, hpr⟩)), hle⟩
  have hw : 0 ≤ seedMass (seedPrimes A J) := prod_nonneg fun _ _ => by positivity
  have hid (s : Finset ℕ) : (seed s : ℝ)⁻¹ = ∏ p ∈ s, (p : ℝ)⁻¹ := by
    rw [seed, Nat.cast_prod, prod_inv_distrib]
  simp_rw [hid]
  rw [product_moment _ _ _ (fun _ _ => by positivity)]
  apply mul_le_mul_of_nonneg_left _ hw
  rw [sum_congr (s₁ := seedPrimes A J) rfl (fun p hp => he p (by
    have := (mem_Icc.mp (hB hp)).1; omega))]
  refine (sum_le_sum_of_subset_of_nonneg hB ?_).trans ?_
  · intro p hp _
    have hpos : 0 < p := by have := (mem_Icc.mp hp).1; omega
    rw [← he p hpos]; positivity
  · rw [ht J hAJ]
    exact sub_le_self _ (by positivity)

private theorem goodSeeds_mass {A J : ℕ} (hAJ : A ≤ J) (hJ : 1 < J) :
    log (J + 1 : ℝ) ≤ 8 * seedMass A.primesLE * ∑ s ∈ goodSeeds A J, (seed s : ℝ)⁻¹ := by
  let B := seedPrimes A J
  have hb : B ⊆ J.primesLE := sdiff_subset
  have h1 := truncated_seedMass hb hJ
  have h2 := seed_moment hAJ
  let T := B.powerset.filter fun s => seed s ≤ J ^ 16
  have h3 : (∑ s ∈ T, (seed s : ℝ)⁻¹) ≤ (∑ s ∈ goodSeeds A J, (seed s : ℝ)⁻¹) +
      (A + 1 : ℝ) / 4 * ∑ s ∈ B.powerset, (seed s : ℝ)⁻¹ * ∑ p ∈ s, (p : ℝ)⁻¹ := by
    unfold T goodSeeds
    rw [sum_filter, sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    have hp : 0 ≤ ∑ p ∈ s, (p : ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
    have hs0 : 0 ≤ (seed s : ℝ)⁻¹ := by positivity
    split_ifs with h hg
    · exact le_add_of_nonneg_right (by positivity)
    · have hh := (div_lt_iff₀ (by positivity : (0 : ℝ) < A + 1)).mp
        (lt_of_not_ge (fun hle => hg ⟨h, hle⟩))
      linarith only [mul_le_mul_of_nonneg_left hh.le hs0]
    all_goals positivity
  have h4 : (A + 1 : ℝ) / 4 * ∑ s ∈ B.powerset, (seed s : ℝ)⁻¹ * ∑ p ∈ s, (p : ℝ)⁻¹ ≤
      seedMass B / 4 := by
    refine (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (A + 1 : ℝ) / 4)).trans ?_
    unfold B
    field_simp
    exact le_rfl
  have h5 : seedMass B ≤ 4 * ∑ s ∈ goodSeeds A J, (seed s : ℝ)⁻¹ := by linarith only [h1, h3, h4]
  have hh := log_le_seedMass J
  rw [← seedMass_sdiff hAJ] at hh
  have ha : 0 ≤ seedMass A.primesLE := prod_nonneg fun _ _ => by positivity
  linarith only [hh, mul_le_mul_of_nonneg_right h5 ha]

/-! ## Harmonic sums over bands of primes -/

open MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarshWanted
private def primeBand (X : ℕ) : Finset ℕ := (X ^ 256).primesLE \ X.primesLE

private theorem mem_primeBand {p X : ℕ} :
    p ∈ primeBand X ↔ p.Prime ∧ X < p ∧ p ≤ X ^ 256 := by
  rw [primeBand, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  grind

private theorem band_dyadic {X d i : ℕ} (hd : 0 < d) (hdX : d ^ 2 ≤ X) (hX : 1 < X)
    {S : Finset ℕ} (hs : S ⊆ primeBand X)
    (hr : ∀ p ∈ S, ∀ q ∈ S, p ≡ q [MOD d]) :
    (∑ p ∈ S with Nat.log 2 p = i, (p : ℝ)⁻¹) ≤ 8 / (d.totient * log X) := by
  have hl := log_pos (by exact_mod_cast hX : (1 : ℝ) < X)
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  let T := S.filter fun p => Nat.log 2 p = i
  change (∑ p ∈ T, (p : ℝ)⁻¹) ≤ _
  by_cases ht : T.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ht, sum_empty]; positivity
  let M := 2 ^ (i + 1)
  have hpM (p) (hp : p ∈ T) : p < M := by
    have he := (mem_filter.mp hp).2
    unfold M
    rw [← he]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  obtain ⟨a, ha⟩ := ht
  obtain ⟨hap, hXa, _⟩ := mem_primeBand.mp (hs (mem_filter.mp ha).1)
  have hXM := hXa.trans (hpM a ha)
  have hda : d < a := (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans_lt (hdX.trans_lt hXa)
  have hcop := hap.coprime_iff_not_dvd.mpr (fun h => hda.not_ge (Nat.le_of_dvd hd h))
  have hcard : T.card ≤ Nat.primeCountingMod M d a := by
    refine card_le_card ?_
    intro p hp
    have hh := (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(hpM p hp).le, (mem_primeBand.mp (hs hh)).1⟩,
      hr p hh a (mem_filter.mp ha).1⟩
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hX' : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hle : log X / 2 ≤ log ((M : ℝ) / d) := by
    rw [log_div hm.ne' hd'.ne']
    have hx := log_le_log (by positivity : 0 < (d : ℝ) ^ 2)
      (by exact_mod_cast hdX : (d : ℝ) ^ 2 ≤ X)
    rw [log_pow] at hx
    norm_num at hx
    linarith [log_le_log hX' (Nat.cast_le.mpr hXM.le)]
  have hbt := brun_titchmarsh M d a hcop hd (hda.trans (hpM a ha))
  calc
    _ ≤ ∑ _p ∈ T, 2 / (M : ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have he := (mem_filter.mp hp).2
      have hp0 := (mem_primeBand.mp (hs (mem_filter.mp hp).1)).1.pos
      have hpm : M ≤ 2 * p := by
        unfold M
        rw [pow_succ', ← he]
        exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hp0.ne')
      rw [← one_div, div_le_div_iff₀ (by positivity) hm, one_mul]
      exact_mod_cast hpm
    _ ≤ (2 * M / (d.totient * (log X / 2))) * (2 / (M : ℝ)) := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Nat.cast_le.mpr hcard).trans (hbt.trans (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (mul_le_mul_of_nonneg_left hle hφ.le)))
    _ = _ := by field_simp; ring

private theorem band_mod_bound {X d : ℕ} (hd : 0 < d) (hdX : d ^ 2 ≤ X) (hX : 1 < X)
    {S : Finset ℕ} (hs : S ⊆ primeBand X)
    (hr : ∀ p ∈ S, ∀ q ∈ S, p ≡ q [MOD d]) :
    (∑ p ∈ S, (p : ℝ)⁻¹) ≤ (2056 / log 2) / d.totient := by
  let n := Nat.log 2 (X ^ 256)
  have hX0 : 0 < X := by omega
  have ht : ∀ p ∈ S, Nat.log 2 p ∈ range (n + 1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_primeBand.mp (hs hp)).2.2))
  have hl := log_pos (by exact_mod_cast hX : (1 : ℝ) < X)
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hlog := log_le_log (by positivity : (0 : ℝ) < 2 ^ n)
    (show (2 : ℝ) ^ n ≤ (X : ℝ) ^ 256 by
      exact_mod_cast Nat.pow_log_le_self 2 (by positivity : X ^ 256 ≠ 0))
  rw [log_pow, log_pow] at hlog
  norm_num at hlog
  have hn : (n + 1 : ℝ) * log 2 ≤ 257 * log X := by
    linarith [log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hX : (2 : ℝ) ≤ X)]
  rw [← sum_fiberwise_of_maps_to ht]
  refine le_trans (sum_le_sum (fun i _ => band_dyadic (i := i) hd hdX hX hs hr)) ?_
  rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_succ]
  field_simp
  linarith

private theorem band_mass_lower {X : ℕ} (hX : 3 ≤ X) :
    log 2 ≤ ∑ p ∈ primeBand X, (p : ℝ)⁻¹ := by
  have hX' : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hx1 : 1 < X := by omega
  have h0 : (0 : ℝ) < X := by linarith
  have hl : 1 ≤ log (X + 1 : ℝ) := by
    conv_lhs => rw [← log_exp 1]
    exact log_le_log (exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hhi : log (X + 1 : ℝ) ≤ log X * (3 / 2) := by
    have hpoly : (X + 1 : ℝ) ^ 2 ≤ (X : ℝ) ^ 3 := by
      have hh := mul_nonneg (sub_nonneg.mpr hX') (sq_nonneg (X : ℝ))
      nlinarith
    have hh := log_le_log (by positivity : 0 < (X + 1 : ℝ) ^ 2) hpoly
    rw [log_pow, log_pow] at hh
    norm_num at hh
    linarith
  have hle := seedMass_le (B := X.primesLE) Subset.rfl hx1 hl
  have hprod : seedMass (primeBand X) * seedMass X.primesLE = seedMass (X ^ 256).primesLE :=
    seedMass_sdiff (Nat.le_self_pow (by decide : 256 ≠ 0) X)
  have hbig := log_le_seedMass (X ^ 256)
  rw [Nat.cast_pow, ← hprod] at hbig
  have hl' : 256 * log X ≤ log ((X : ℝ) ^ 256 + 1) := by
    have hh := log_le_log (by positivity : 0 < (X : ℝ) ^ 256)
      (show (X : ℝ) ^ 256 ≤ (X : ℝ) ^ 256 + 1 by linarith)
    rw [log_pow] at hh
    norm_num at hh
    exact hh
  have hi : 2 ≤ seedMass (primeBand X) := by
    have hpos : 0 < seedMass X.primesLE := prod_pos fun _ _ => by positivity
    apply le_of_mul_le_mul_right _ hpos
    linarith
  refine (log_le_log (by norm_num) hi).trans ?_
  rw [seedMass, log_prod (fun _ _ => by positivity)]
  refine sum_le_sum fun p _ => ?_
  linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + (p : ℝ)⁻¹)]

private theorem band_mass_upper {X : ℕ} (hX : 1 < X) :
    (∑ p ∈ primeBand X, (p : ℝ)⁻¹) ≤ 2056 / log 2 := by
  simpa using band_mod_bound (d := 1) (by decide) (by simpa using hX.le) hX
    (S := primeBand X) Subset.rfl (by simp [Nat.ModEq, Nat.mod_one])

private def eligible (s : Finset ℕ) (X : ℕ) : Finset ℕ :=
  (primeBand X).filter fun u => ∀ r ∈ s, ¬ r ∣ u - 1

private def btConst : ℝ := 2056 / log 2

private theorem btConst_pos : 0 < btConst := div_pos (by norm_num) (log_pos (by norm_num))

private theorem eligible_mass {A J X : ℕ} {s : Finset ℕ} (hs : s ∈ goodSeeds A J)
    (hX : 3 ≤ X) (hJX : J ^ 2 ≤ X) (hA : 8 * btConst / (A + 1 : ℝ) ≤ log 2 / 2) :
    log 2 / 2 ≤ ∑ u ∈ eligible s X, (u : ℝ)⁻¹ := by
  let bad (r : ℕ) := (primeBand X).filter fun p => r ∣ p - 1
  have h1 (r) (hr : r ∈ s) : (∑ u ∈ bad r, (u : ℝ)⁻¹) ≤ 2 * btConst * (r : ℝ)⁻¹ := by
    obtain ⟨hrJ, hpr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp
      (mem_powerset.mp (mem_filter.mp hs).1 hr)).1
    have hmod (u) (hu : u ∈ bad r) : 1 ≡ u [MOD r] := by
      obtain ⟨hb, hd⟩ := mem_filter.mp hu
      exact (Nat.modEq_iff_dvd' (mem_primeBand.mp hb).1.pos).mpr hd
    have hh := band_mod_bound hpr.pos ((Nat.pow_le_pow_left hrJ 2).trans hJX)
      (show 1 < X by omega) (S := bad r) (filter_subset _ _)
      (fun p hp q hq => (hmod p hp).symm.trans (hmod q hq))
    refine hh.trans ?_
    change btConst / (r.totient : ℝ) ≤ _
    rw [Nat.totient_prime hpr, Nat.cast_sub hpr.one_lt.le, Nat.cast_one, ← div_eq_mul_inv]
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hpr.two_le
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [btConst_pos]
  have h2 : (∑ u ∈ primeBand X, (u : ℝ)⁻¹) ≤ (∑ u ∈ eligible s X, (u : ℝ)⁻¹) +
      ∑ r ∈ s, ∑ u ∈ bad r, (u : ℝ)⁻¹ := by
    unfold eligible bad
    simp_rw [sum_filter]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun u hu => ?_
    by_cases h : ∀ r ∈ s, ¬r ∣ u - 1
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by split_ifs <;> positivity)
    · rw [ite_eq_right h, zero_add]
      push Not at h
      obtain ⟨r, hr, hrd⟩ := h
      refine le_trans ?_ (single_le_sum (f := fun r => if r ∣ u - 1 then (u : ℝ)⁻¹ else 0)
        (fun _ _ => by split_ifs <;> positivity) hr)
      rw [ite_eq_left hrd]
  have h3 := sum_le_sum h1
  rw [← mul_sum] at h3
  have h4 := mul_le_mul_of_nonneg_left (mem_filter.mp hs).2.2
    (show 0 ≤ 2 * btConst by have := btConst_pos; positivity)
  rw [← mul_div_assoc, show 2 * btConst * 4 = 8 * btConst by ring] at h4
  linarith only [h2, h3, h4, hA, band_mass_lower hX]

/-! ## Two prime extensions of a seed -/

private def firstScale (J : ℕ) : ℕ := J ^ 128
private def secondScale (J : ℕ) : ℕ := (firstScale J ^ 256) ^ 64

private def choices (J : ℕ) (s : Finset ℕ) :=
  (eligible s (firstScale J)) ×ˢ (eligible s (secondScale J))

private def cofactor (s : Finset ℕ) (a : ℕ × ℕ) : ℕ := seed s * a.1 * a.2

private def extensions (A J : ℕ) (s : Finset ℕ) : Finset ℕ :=
  if s ∈ goodSeeds A J then (choices J s).image (cofactor s) else ∅

private theorem seed_pos {A J : ℕ} {s : Finset ℕ} (hs : s ∈ goodSeeds A J) : 0 < seed s :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primesLE (mem_sdiff.mp
    (mem_powerset.mp (mem_filter.mp hs).1 hp)).1).pos

private theorem scale_bounds {J : ℕ} (hJ : 3 ≤ J) :
    3 ≤ firstScale J ∧ J ^ 2 ≤ firstScale J ∧ J ^ 16 ≤ firstScale J ∧
      firstScale J ≤ firstScale J ^ 256 ∧ firstScale J ^ 256 ≤ secondScale J := by
  have hp : 0 < J := by omega
  exact ⟨hJ.trans (Nat.le_self_pow (by decide : 128 ≠ 0) J),
    Nat.pow_le_pow_right hp (by decide : 2 ≤ 128), Nat.pow_le_pow_right hp (by decide : 16 ≤ 128),
    Nat.le_self_pow (by decide : 256 ≠ 0) _, Nat.le_self_pow (by decide : 64 ≠ 0) _⟩

private theorem choice_bounds {J : ℕ} {s : Finset ℕ} {a : ℕ × ℕ} (ha : a ∈ choices J s) :
    a.1.Prime ∧ a.2.Prime ∧ firstScale J < a.1 ∧ a.1 ≤ firstScale J ^ 256 ∧
      secondScale J < a.2 ∧ a.2 ≤ secondScale J ^ 256 := by
  obtain ⟨h1, h2⟩ := mem_product.mp ha
  obtain ⟨hp, hlo, hhi⟩ := mem_primeBand.mp (mem_filter.mp h1).1
  obtain ⟨hq, hq'⟩ := mem_primeBand.mp (mem_filter.mp h2).1
  exact ⟨hp, hq, hlo, hhi, hq'⟩

private theorem cofactor_injective {A J : ℕ} (hJ : 3 ≤ J) {s t : Finset ℕ}
    (hs : s ∈ goodSeeds A J) (ht : t ∈ goodSeeds A J) {a b : ℕ × ℕ}
    (ha : a ∈ choices J s) (hb : b ∈ choices J t) (he : cofactor s a = cofactor t b) :
    s = t ∧ a = b := by
  obtain ⟨_, _, h1, h2, h3⟩ := scale_bounds hJ
  obtain ⟨hp, hq, hwa, _, hua, _⟩ := choice_bounds ha
  obtain ⟨hp', hq', _, hwb, _, _⟩ := choice_bounds hb
  have hlt := (mem_filter.mp ht).2.1.trans h1
  unfold cofactor at he
  have hd : a.2 ∣ seed t * b.1 * b.2 := he ▸ dvd_mul_left a.2 (seed s * a.1)
  have hu : a.2 = b.2 := by
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · have := Nat.le_of_dvd (seed_pos ht) h; omega
      · have := Nat.le_of_dvd hp'.pos h; omega
    · exact (Nat.prime_dvd_prime_iff_eq hq hq').mp h
  rw [hu] at he
  have he' := Nat.eq_of_mul_eq_mul_right hq'.pos he
  have hw : a.1 = b.1 := by
    have hd' : a.1 ∣ seed t * b.1 := he' ▸ dvd_mul_left a.1 (seed s)
    rcases hp.dvd_mul.mp hd' with h | h
    · have := Nat.le_of_dvd (seed_pos ht) h; omega
    · exact (Nat.prime_dvd_prime_iff_eq hp hp').mp h
  rw [hw] at he'
  have hseed := Nat.eq_of_mul_eq_mul_right hp'.pos he'
  have hf (S : Finset ℕ) (hS : S ∈ goodSeeds A J) : (seed S).primeFactors = S :=
    Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primesLE
      (mem_sdiff.mp (mem_powerset.mp (mem_filter.mp hS).1 h)).1
  exact ⟨(hf s hs).symm.trans ((congrArg Nat.primeFactors hseed).trans (hf t ht)), Prod.ext hw hu⟩

private theorem extensions_disjoint {A J : ℕ} (hJ : 3 ≤ J) :
    ((seedPrimes A J).powerset : Set (Finset ℕ)).PairwiseDisjoint (extensions A J) := by
  intro s _ t _ hne
  apply disjoint_left.mpr
  intro k hs ht
  simp only [extensions] at hs ht
  split_ifs at hs ht with hsg htg <;> try simp_all only [notMem_empty]
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
  obtain ⟨b, hb, hb'⟩ := mem_image.mp ht
  exact hne (cofactor_injective hJ hsg htg ha hb hb'.symm).1

private theorem extensions_bounded {A J : ℕ} :
    family (seedPrimes A J) (extensions A J) ⊆
      Icc 1 (J ^ (16 + 128 * 256 + 128 * 256 * 64 * 256)) := by
  intro k hk
  obtain ⟨s, _, hs⟩ := mem_biUnion.mp hk
  unfold extensions at hs
  split_ifs at hs with hg
  swap
  · exact (notMem_empty _ hs).elim
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
  obtain ⟨hp, hq, _, h1, _, h2⟩ := choice_bounds ha
  refine mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos (seed_pos hg) hp.pos) hq.pos, ?_⟩
  rw [pow_add, pow_add, pow_mul J (128 * 256 * 64), pow_mul J (128 * 256), pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (mem_filter.mp hg).2.1 h1) h2

private theorem extensions_mass {A J : ℕ} (hJ : 3 ≤ J)
    (hA : 8 * btConst / (A + 1 : ℝ) ≤ log 2 / 2) {s : Finset ℕ} (hs : s ∈ goodSeeds A J) :
    (log 2 / 2) ^ 2 * (seed s : ℝ)⁻¹ ≤ ∑ k ∈ extensions A J s, (k : ℝ)⁻¹ := by
  have hinj : Set.InjOn (cofactor s) (choices J s : Set (ℕ × ℕ)) :=
    fun _ ha _ hb he => (cofactor_injective hJ hs hs ha hb he).2
  rw [extensions, ite_eq_left hs, sum_image hinj, choices, sum_product]
  obtain ⟨h1, h2, _, h3, h4⟩ := scale_bounds hJ
  have hfirst := eligible_mass hs h1 h2 hA
  have hsecond := eligible_mass hs (h1.trans (h3.trans h4)) (h2.trans (h3.trans h4)) hA
  have hlog : 0 < log 2 := log_pos (by norm_num)
  rw [sq]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hfirst hsecond (by positivity)
    (sum_nonneg fun _ _ => by positivity)) (by positivity : 0 ≤ (seed s : ℝ)⁻¹)).trans ?_
  rw [sum_mul_sum, sum_mul]
  refine sum_le_sum fun w _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun u _ => ?_
  simp only [cofactor, Nat.cast_mul, mul_inv]
  exact le_of_eq (by ring)

/-! ## The resultant and exceptional primes -/

private def rel (m n r : ℕ) : Prop :=
  m * m.totient * slope n ≡ n * n.totient * slope m [MOD r]

private theorem totient_large_prime {m u : ℕ} (hm : 0 < m) (hu : u.Prime) (hmu : m < u) :
    (m * u).totient = m.totient * (u - 1) := by
  have hc := hu.coprime_iff_not_dvd.mpr (fun h => hmu.not_ge (Nat.le_of_dvd hm h))
  rw [Nat.totient_mul hc.symm, Nat.totient_prime hu]

private theorem slope_mul_mod {m u g : ℕ} (hm : 0 < m) (hu : u.Prime) (hmu : m < u)
    (hd : g ∣ slope (m * u)) : slope m * u ≡ m.totient [MOD g] := by
  have he : slope m * u = m.totient + slope (m * u) := by
    rw [slope, slope, totient_large_prime hm hu hmu, add_mul, Nat.mul_sub_one]
    have := Nat.le_mul_of_pos_right m.totient hu.pos
    omega
  rw [he]
  simpa using (Nat.ModEq.refl m.totient).add (Nat.modEq_zero_iff_dvd.mpr hd)

private theorem compatible_rel {m n u v K : ℕ} (hm : 0 < m) (hn : 0 < n) (hu : u.Prime)
    (hv : v.Prime) (hmu : m < u) (hnv : n < v) (hc : compatible K (m * u) (n * v)) :
    rel m n (Nat.gcd (slope (m * u)) (slope (n * v))) := by
  let g := Nat.gcd (slope (m * u)) (slope (n * v))
  have h1 : slope m * u ≡ m.totient [MOD g] := slope_mul_mod hm hu hmu (Nat.gcd_dvd_left _ _)
  have h2 : slope n * v ≡ n.totient [MOD g] := slope_mul_mod hn hv hnv (Nat.gcd_dvd_right _ _)
  have h3 : m * u ≡ n * v [MOD g] := (Nat.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr hc.2.1)).symm
  calc
    m * m.totient * slope n ≡ m * (slope m * u) * slope n [MOD g] :=
      (h1.symm.mul_left m).mul_right _
    _ = m * u * (slope m * slope n) := by ring
    _ ≡ n * v * (slope m * slope n) [MOD g] := h3.mul_right _
    _ = n * (slope n * v) * slope m := by ring
    _ ≡ n * n.totient * slope m [MOD g] := (h2.mul_left n).mul_right _

private theorem quadratic_cover {F : Type*} [Field F] {a b c x y z : F} (hc : c ≠ 0)
    (hx : a * x ^ 2 + b * x + c = 0) (hy : a * y ^ 2 + b * y + c = 0)
    (hz : a * z ^ 2 + b * z + c = 0) (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  have hy' : (x - y) * (a * (x + y) + b) = 0 := by linear_combination hx - hy
  have hz' : (x - z) * (a * (x + z) + b) = 0 := by linear_combination hx - hz
  have h1 := (mul_eq_zero.mp hy').resolve_left (sub_ne_zero.mpr hxy)
  have h2 := (mul_eq_zero.mp hz').resolve_left (sub_ne_zero.mpr hxz)
  have ha : a ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_add] at h1
    simp [h, h1, hc] at hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show a * (y - z) = 0 by
    linear_combination h1 - h2)).resolve_left ha)

private theorem rel_two_classes {p j n X : ℕ} (hp : p.Prime) (hj : 0 < j) (hjX : j ≤ X)
    (hn : ¬p ∣ n * n.totient * j.totient) {S : Finset ℕ} (hs : S ⊆ primeBand X)
    (hr : ∀ w ∈ S, rel (j * w) n p) (hX : 1 < X) (hpX : p ^ 2 ≤ X) :
    (∑ w ∈ S, (w : ℝ)⁻¹) ≤ 2 * (btConst / p.totient) := by
  let : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := (j : ZMod p) * j.totient * slope n
  let b : ZMod p := -a - n * (n.totient : ZMod p) * slope j
  let c : ZMod p := n * (n.totient : ZMod p) * j.totient
  have hc : c ≠ 0 := by simpa [c, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] using hn
  have hpoly (w) (hw : w ∈ S) : a * (w : ZMod p) ^ 2 + b * w + c = 0 := by
    obtain ⟨hwpr, hwX, _⟩ := mem_primeBand.mp (hs hw)
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hr w hw)
    simp only [slope, totient_large_prime hj hwpr (hjX.trans_lt hwX), Nat.cast_mul,
      Nat.cast_add, Nat.cast_sub hwpr.pos, Nat.cast_one] at h
    unfold b c a slope
    push_cast
    linear_combination h
  by_cases hne : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
    have := btConst_pos; positivity
  obtain ⟨x, hx⟩ := hne
  let P (y : ℕ) := x ≡ y [MOD p]
  rw [← sum_filter_add_sum_filter_not S P, two_mul]
  refine add_le_add (band_mod_bound hp.pos hpX hX ((filter_subset _ _).trans hs) ?_)
    (band_mod_bound hp.pos hpX hX ((filter_subset _ _).trans hs) ?_)
  · intro y hy z hz
    exact (mem_filter.mp hy).2.symm.trans (mem_filter.mp hz).2
  · intro y hy z hz
    obtain ⟨hy, hxy⟩ := mem_filter.mp hy
    obtain ⟨hz, hxz⟩ := mem_filter.mp hz
    rw [← ZMod.natCast_eq_natCast_iff]
    exact quadratic_cover hc (hpoly x hx) (hpoly y hy) (hpoly z hz)
      (mt (ZMod.natCast_eq_natCast_iff _ _ _).mp hxy)
      (mt (ZMod.natCast_eq_natCast_iff _ _ _).mp hxz)

private def exceptional (j i w z p : ℕ) : Prop :=
  p ∣ w - 1 ∨ p ∣ z - 1 ∨
    (¬p ∣ (i * z) * (i * z).totient * j.totient) ∧ rel (j * w) (i * z) p

private def smallPrimes (X : ℕ) := X.primesLE.filter fun p => p ^ 2 ≤ X

open Classical in
private def penalty (X j i w z : ℕ) : ℝ :=
  1 + ∑ p ∈ smallPrimes X with exceptional j i w z p, (Real.sqrt p)⁻¹

open Classical in
private theorem exceptional_sum {X j i p : ℕ} (hp : p.Prime) (hpX : p ^ 2 ≤ X) (hX : 1 < X)
    (hj : 0 < j) (hjX : j ≤ X) {S T : Finset ℕ} (hs : S ⊆ primeBand X)
    (ht : T ⊆ primeBand X) :
    (∑ w ∈ S, ∑ z ∈ T, if exceptional j i w z p then (w : ℝ)⁻¹ * (z : ℝ)⁻¹ else 0) ≤
      4 * btConst ^ 2 / (p.totient : ℝ) := by
  classical
  have hmass (U : Finset ℕ) (hu : U ⊆ primeBand X) : (∑ w ∈ U, (w : ℝ)⁻¹) ≤ btConst :=
    (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)).trans (band_mass_upper hX)
  have hshift (U : Finset ℕ) (hu : U ⊆ primeBand X) :
      (∑ w ∈ U with p ∣ w - 1, (w : ℝ)⁻¹) ≤ btConst / p.totient := by
    have he (w) (hw : w ∈ U.filter fun w => p ∣ w - 1) : 1 ≡ w [MOD p] :=
      (Nat.modEq_iff_dvd' (mem_primeBand.mp (hu (mem_filter.mp hw).1)).1.pos).mpr
        (mem_filter.mp hw).2
    exact band_mod_bound hp.pos hpX hX ((filter_subset _ _).trans hu)
      (fun x hx y hy => (he x hx).symm.trans (he y hy))
  have hbt := btConst_pos
  rw [sum_comm]
  calc
    _ ≤ ∑ z ∈ T, (3 * (btConst / p.totient) + (if p ∣ z - 1 then btConst else 0)) *
        (z : ℝ)⁻¹ := by
      refine sum_le_sum fun z hz => ?_
      by_cases hz1 : p ∣ z - 1
      · simp only [exceptional, hz1, true_or, or_true, ite_true, ← sum_mul]
        exact mul_le_mul_of_nonneg_right ((hmass S hs).trans
          (le_add_of_nonneg_left (by positivity))) (by positivity)
      let R (w : ℕ) := (¬p ∣ (i * z) * (i * z).totient * j.totient) ∧ rel (j * w) (i * z) p
      have hr : (∑ w ∈ S with R w, (w : ℝ)⁻¹) ≤ 2 * (btConst / p.totient) := by
        by_cases hn : p ∣ (i * z) * (i * z).totient * j.totient
        · simp only [R, hn, not_true_eq_false, false_and, filter_false, sum_empty]
          positivity
        exact rel_two_classes hp hj hjX hn ((filter_subset _ _).trans hs)
          (fun _ hw => (mem_filter.mp hw).2.2) hX hpX
      rw [ite_eq_right hz1, add_zero, ← sum_filter, ← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine le_trans (b := (∑ w ∈ S with p ∣ w - 1, (w : ℝ)⁻¹) +
        ∑ w ∈ S with R w, (w : ℝ)⁻¹) ?_ (by linarith [hshift S hs])
      rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
      refine sum_le_sum fun w _ => ?_
      have he : exceptional j i w z p ↔ p ∣ w - 1 ∨ R w := by simp [exceptional, hz1, R]
      simp only [he]
      split_ifs <;> first | positivity | exact le_add_of_nonneg_left (by positivity) |
        exact le_add_of_nonneg_right (by positivity) | grind
    _ ≤ _ := by
      simp only [add_mul, sum_add_distrib, ← mul_sum, ite_mul, zero_mul, ← sum_filter]
      have h1 := mul_le_mul_of_nonneg_left (hmass T ht)
        (show 0 ≤ 3 * (btConst / p.totient) by positivity)
      have h2 := mul_le_mul_of_nonneg_left (hshift T ht) hbt.le
      exact (add_le_add h1 h2).trans_eq (by ring)

private def bandConstant : ℝ :=
  btConst ^ 2 + 8 * btConst ^ 2 * (∑' n : ℕ, 1 / (n : ℝ) ^ ((3 : ℝ) / 2))

private theorem bandConstant_pos : 0 < bandConstant := by
  have hh := btConst_pos
  have ht : 0 ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ ((3 : ℝ) / 2) := tsum_nonneg fun _ => by positivity
  unfold bandConstant
  positivity

private theorem prime_remainder_sum (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, (Real.sqrt p)⁻¹ * (4 * btConst ^ 2 / (p.totient : ℝ))) ≤
      8 * btConst ^ 2 * (∑' n : ℕ, 1 / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hsum : Summable fun n : ℕ => 1 / (n : ℝ) ^ ((3 : ℝ) / 2) :=
    summable_one_div_nat_rpow.mpr (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum P (fun _ _ => by positivity))
    (by positivity : 0 ≤ 8 * btConst ^ 2))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hs : (p : ℝ) ^ ((3 : ℝ) / 2) = p * Real.sqrt p := by
    rw [sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add hp0, rpow_one]
  rw [hs, Nat.totient_prime (hP p hp), Nat.cast_sub (hP p hp).one_lt.le, Nat.cast_one]
  have hbt := btConst_pos
  field_simp
  linarith

private theorem penalty_sum_le {X j i : ℕ} (hX : 1 < X) (hj : 0 < j) (hjX : j ≤ X)
    {S T : Finset ℕ} (hs : S ⊆ primeBand X) (ht : T ⊆ primeBand X) :
    (∑ w ∈ S, ∑ z ∈ T, (w : ℝ)⁻¹ * (z : ℝ)⁻¹ * penalty X j i w z) ≤ bandConstant := by
  classical
  have hb (U : Finset ℕ) (hu : U ⊆ primeBand X) : (∑ w ∈ U, (w : ℝ)⁻¹) ≤ btConst :=
    (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)).trans (band_mass_upper hX)
  have he (w z : ℕ) : (w : ℝ)⁻¹ * (z : ℝ)⁻¹ * penalty X j i w z =
      (w : ℝ)⁻¹ * (z : ℝ)⁻¹ + ∑ p ∈ smallPrimes X, (Real.sqrt p)⁻¹ *
        (if exceptional j i w z p then (w : ℝ)⁻¹ * (z : ℝ)⁻¹ else 0) := by
    rw [penalty, mul_add, mul_one, sum_filter, mul_sum]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    split_ifs <;> ring
  simp_rw [he, sum_add_distrib]
  unfold bandConstant
  refine add_le_add ?_ ?_
  · rw [← sum_mul_sum, sq]
    exact mul_le_mul (hb S hs) (hb T ht) (sum_nonneg fun _ _ => by positivity) btConst_pos.le
  · have hpr (p) (hp : p ∈ smallPrimes X) := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
    refine le_trans ?_ (prime_remainder_sum _ hpr)
    rw [show (∑ w ∈ S, ∑ z ∈ T, ∑ p ∈ smallPrimes X, (Real.sqrt p)⁻¹ *
        (if exceptional j i w z p then (w : ℝ)⁻¹ * (z : ℝ)⁻¹ else 0)) =
        ∑ p ∈ smallPrimes X, (Real.sqrt p)⁻¹ * (∑ w ∈ S, ∑ z ∈ T,
          if exceptional j i w z p then (w : ℝ)⁻¹ * (z : ℝ)⁻¹ else 0) by
      simp_rw [mul_sum]
      rw [sum_comm (s := smallPrimes X)]
      exact sum_congr rfl fun _ _ => sum_comm]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
      (exceptional_sum (hpr p hp) (mem_filter.mp hp).2 hX hj hjX hs ht) (by positivity)

/-! ## The equal-cofactor estimate -/

private def innerCost (J K Y : ℕ) (s t : Finset ℕ) (w z : ℕ) : ℝ :=
  ∑ u ∈ eligible s (secondScale J), ∑ v ∈ eligible t (secondScale J),
    weight K Y (seed s * w * u) (seed t * z * v)

private theorem divisor_power_bound (e : ℕ) :
    ∃ C : ℕ, ∀ m : ℕ, m ≠ 0 → m.divisors.card ^ e ≤ C * m := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt e (by norm_num : (1 : ℝ) < 2)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  let C := (N + 1) ^ e + 2
  have hc : 0 < C := by unfold C; omega
  have hsmall (a : ℕ) : (a + 1) ^ e ≤ C * 2 ^ a := by
    by_cases h : N ≤ a + 1
    · have hh := hN (a + 1) h
      change ((a + 1 : ℕ) : ℝ) ^ e / 2 ^ (a + 1) < 1 at hh
      rw [div_lt_iff₀ (by positivity), one_mul] at hh
      have hnat : (a + 1) ^ e < 2 ^ (a + 1) := by exact_mod_cast hh
      rw [pow_succ'] at hnat
      exact hnat.le.trans (Nat.mul_le_mul_right _ (by unfold C; omega))
    · exact (Nat.pow_le_pow_left (show a + 1 ≤ N + 1 by omega) e).trans
        (le_trans (by unfold C; omega : (N + 1) ^ e ≤ C)
          (Nat.le_mul_of_pos_right _ (by positivity)))
  have hlarge (a : ℕ) : (a + 1) ^ e ≤ (2 ^ e) ^ a := by
    have hh : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    rw [← pow_mul, mul_comm e a, pow_mul]
    exact Nat.pow_le_pow_left hh _
  refine ⟨C ^ (2 ^ e), ?_⟩
  intro m hm
  let S := m.primeFactors.filter fun p => p < 2 ^ e
  have hS : S.card ≤ 2 ^ e := (card_le_card (show S ⊆ range (2 ^ e) from
    fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans_eq (card_range _)
  calc
    _ = ∏ p ∈ m.primeFactors, (m.factorization p + 1) ^ e := by
      rw [Nat.card_divisors hm, prod_pow]
    _ ≤ ∏ p ∈ m.primeFactors, (if p < 2 ^ e then C else 1) * p ^ m.factorization p := by
      refine prod_le_prod fun p hp => ?_
      split_ifs with h
      · exact (hsmall _).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _))
      · rw [one_mul]
        exact (hlarge _).trans (Nat.pow_le_pow_left (le_of_not_gt h) _)
    _ = C ^ S.card * m := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hm,
        ← prod_filter (fun p : ℕ => p < 2 ^ e) (fun _ => C), prod_const]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc hS)

private theorem eventually_tau_le (E : ℕ) :
    ∀ᶠ J : ℕ in atTop, ∀ m : ℕ, m ≠ 0 → m ≤ J ^ E → m.divisors.card ≤ J := by
  obtain ⟨C, hC⟩ := divisor_power_bound (E + 1)
  filter_upwards [eventually_ge_atTop C] with J hJ
  intro m hm hle
  have hh := (hC m hm).trans (Nat.mul_le_mul hJ hle)
  rw [← pow_succ'] at hh
  exact le_of_not_gt fun h => hh.not_gt (Nat.pow_lt_pow_left h (by omega))

private theorem correction_le_tau {D : ℕ} (Y : ℕ) (hD : D ≠ 0) :
    correction Y D ≤ (D.divisors.card : ℝ) := by
  let S := Y.primesLE.filter fun p => p ∣ D
  have hs : S ⊆ D.primeFactors := fun p hp => Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1, (mem_filter.mp hp).2, hD⟩
  rw [correction, ← prod_filter]
  calc
    _ ≤ ∏ _p ∈ S, (2 : ℝ) := by
      have h (p) (hp : p ∈ S) : (2 : ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (hs hp)).two_le
      refine prod_le_prod₀ ?_ ?_
      · intro p hp
        exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [h p hp])))
      · intro p hp
        have h2 := h p hp
        have hi : (p : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2
        rw [← one_div, div_le_iff₀ (by linarith)]
        linarith
    _ ≤ _ := by
      rw [prod_const, Nat.card_divisors hD, Nat.cast_prod]
      refine le_trans (b := (2 : ℝ) ^ D.primeFactors.card)
        (pow_le_pow_right₀ (by norm_num) (card_le_card hs)) ?_
      rw [← prod_const]
      refine prod_le_prod₀ (fun _ _ => by norm_num) fun p hp => ?_
      have hh : 0 < D.factorization p := Nat.Prime.factorization_pos_of_dvd
        (Nat.prime_of_mem_primeFactors hp) hD (Nat.dvd_of_mem_primeFactors hp)
      exact_mod_cast (show 2 ≤ D.factorization p + 1 by omega)

private theorem sum_gcd_shift_le (A u V : ℕ) (hA : 0 < A) (T : Finset ℕ)
    (hT : ∀ v ∈ T, u < v ∧ v ≤ V) :
    (∑ v ∈ T, (Nat.gcd A (v - u) : ℝ) / v) ≤ A.divisors.card * (1 + log V) := by
  let f (v : ℕ) := Nat.gcd A (v - u)
  let g (v : ℕ) := (v - u) / f v
  have hpos (v) : 0 < f v := Nat.gcd_pos_of_pos_left _ hA
  have he (v) : f v * g v = v - u := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hm (v) (hv : v ∈ T) : f v ∈ A.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hA.ne'⟩
  have hh := harmonic_le_one_add_log V
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  rw [← sum_fiberwise_of_maps_to hm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d _ => le_trans ?_ hh
  apply sum_le_sum_of_injOn g
  · intro v hv w hw heq
    obtain ⟨hv, hv'⟩ := mem_filter.mp hv
    obtain ⟨hw, hw'⟩ := mem_filter.mp hw
    have h1 := he v
    have h2 := he w
    rw [hv', heq, ← hw', h2] at h1
    have := hT v hv
    have := hT w hw
    omega
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    obtain ⟨hlt, hle⟩ := hT v (mem_filter.mp hv).1
    have hg : 0 < f v * g v := by rw [he]; omega
    exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hg, (Nat.div_le_self _ _).trans (by omega)⟩
  · intro v hv
    obtain ⟨hlt, _⟩ := hT v (mem_filter.mp hv).1
    have hg : 0 < g v := Nat.pos_of_mul_pos_left (show 0 < f v * g v by rw [he]; omega)
    change (f v : ℝ) / v ≤ (g v : ℝ)⁻¹
    rw [← one_div, div_le_div_iff₀ (by exact_mod_cast (show 0 < v by omega)) (by positivity),
      one_mul]
    exact_mod_cast (show f v * g v ≤ v by rw [he]; omega)
  · exact fun _ _ _ => by positivity

private theorem compatible_symm {K k l : ℕ} (h : compatible K k l) : compatible K l k := by
  refine ⟨h.1.symm, ?_, fun p hp hl hk => (h.2.2 p hp hk hl).symm⟩
  rw [Nat.gcd_comm, ← neg_sub, Int.natAbs_neg]
  exact h.2.1

private theorem weight_comm (K Y k l : ℕ) : weight K Y k l = weight K Y l k := by
  have he : compatible K k l ↔ compatible K l k := ⟨compatible_symm, compatible_symm⟩
  have hd : discriminant k l = discriminant l k := by
    unfold discriminant
    rw [mul_comm (slope k), ← neg_sub, Int.natAbs_neg]
  simp only [weight, hd, Nat.gcd_comm (slope k) (slope l), mul_comm (k : ℝ) (l : ℝ)]
  split_ifs <;> grind

private theorem weight_self (K Y k : ℕ) : weight K Y k k = 0 := by
  simp [weight, compatible]

private theorem same_slope_gcd {j w u v : ℕ} (hj : 0 < j) (hw : w.Prime) (hjw : j < w)
    (hu : u.Prime) (hv : v.Prime) (hmu : j * w < u) (hmv : j * w < v) (huv : u < v) :
    Nat.gcd (slope (j * w * u)) (slope (j * w * v)) ∣
      j * Nat.gcd (slope (j * w * u)) (v - u) := by
  let m := j * w
  let g := Nat.gcd (slope (m * u)) (slope (m * v))
  have hm : 0 < m := Nat.mul_pos hj hw.pos
  have hg1 : g ∣ slope (m * u) := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ slope (m * v) := Nat.gcd_dvd_right _ _
  have he := (slope_mul_mod hm hu hmu hg1).trans (slope_mul_mod hm hv hmv hg2).symm
  have hd := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left (slope m) huv.le)).mp he
  rw [← Nat.mul_sub_left_distrib] at hd
  have hg3 : g ∣ Nat.gcd (slope m) (m.totient) * Nat.gcd g (v - u) := by
    have ht : Nat.gcd g (slope m) ∣ m.totient :=
      ((slope_mul_mod hm hu hmu hg1).dvd_iff (Nat.gcd_dvd_left _ _)).mp
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
    exact (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr hd).trans (Nat.mul_dvd_mul
      (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ht) dvd_rfl)
  have hwφ : w.Coprime m.totient := by
    rw [show m = j * w by rfl, totient_large_prime hj hw hjw, Nat.coprime_mul_iff_right]
    refine ⟨hw.coprime_iff_not_dvd.mpr (fun h => hjw.not_ge
      ((Nat.le_of_dvd (Nat.totient_pos.mpr hj) h).trans (Nat.totient_le j))), ?_⟩
    exact hw.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hw.one_lt) h
      have := hw.two_le
      omega)
  have hjd : Nat.gcd (slope m) m.totient ∣ j := by
    have hd := Nat.gcd_dvd_right (slope m) m.totient
    have hm' : Nat.gcd (slope m) m.totient ∣ j * w :=
      (Nat.dvd_add_iff_left hd).mpr (Nat.gcd_dvd_left _ _)
    exact (hwφ.symm.of_dvd_left hd).dvd_of_dvd_mul_right hm'
  exact hg3.trans (Nat.mul_dvd_mul hjd (Nat.gcd_dvd_gcd_of_dvd_left _ hg1))

private theorem same_term_bound {j w u v J : ℕ} (hj : 0 < j) (hw : w.Prime) (hjw : j < w)
    (hu : u.Prime) (hv : v.Prime) (hmu : j * w < u) (hmv : j * w < v) (huv : u < v)
    (hD : ∀ D : ℕ, D ≠ 0 → D = discriminant (j * w * u) (j * w * v) → D.divisors.card ≤ J)
    (K Y : ℕ) :
    weight K Y (j * w * u) (j * w * v) ≤
      (j * J : ℝ) / ((j * w : ℝ) ^ 2) * (u : ℝ)⁻¹ *
        (Nat.gcd (slope (j * w * u)) (v - u) / (v : ℝ)) := by
  classical
  have hw0 := hw.pos
  have hu0 := hu.pos
  have hv0 := hv.pos
  have hA : 0 < slope (j * w * u) := by unfold slope; positivity
  unfold weight
  split_ifs with h
  swap
  · positivity
  have hD0 : discriminant (j * w * u) (j * w * v) ≠ 0 := by
    have hh := h.1
    unfold discriminant slope
    apply Nat.mul_ne_zero (by positivity)
    simp [sub_eq_zero, hh]
  have hcorr := (correction_le_tau Y hD0).trans (Nat.cast_le.mpr (hD _ hD0 rfl))
  have hG := Nat.le_of_dvd (Nat.mul_pos hj (Nat.gcd_pos_of_pos_left (v-u) hA))
    (same_slope_gcd hj hw hjw hu hv hmu hmv huv)
  refine le_trans (mul_le_mul (div_le_div_of_nonneg_right (Nat.cast_le.mpr hG) (by positivity))
    hcorr (correction_pos _ _).le (by positivity)) ?_
  push_cast
  exact le_of_eq (by field_simp)

private theorem ordered_inner_le {j w J V : ℕ} {T : Finset ℕ} (hj : 0 < j) (hw : w.Prime)
    (hjw : j < w) (hT : ∀ u ∈ T, u.Prime ∧ j * w < u ∧ u ≤ V)
    (hτ : ∀ u ∈ T, (slope (j * w * u)).divisors.card ≤ J)
    (hD : ∀ u ∈ T, ∀ v ∈ T, ∀ D : ℕ, D ≠ 0 → D = discriminant (j * w * u) (j * w * v) →
      D.divisors.card ≤ J) (ht : (∑ u ∈ T, (u : ℝ)⁻¹) ≤ btConst) (K Y : ℕ) :
    (∑ u ∈ T, ∑ v ∈ T with u < v, weight K Y (j * w * u) (j * w * v)) ≤
      (j * J : ℝ) / ((j * w : ℝ) ^ 2) * btConst * (J * (1 + log V)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity))
    (by have := log_natCast_nonneg V; positivity : 0 ≤ (J : ℝ) * (1 + log V)))
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨hp, hmu, _⟩ := hT u hu
  have hA : 0 < slope (j * w * u) := by have := hp.pos; have := hw.pos; unfold slope; positivity
  have hv : ∀ v ∈ T.filter (fun v => u < v), u < v ∧ v ≤ V := fun v h =>
    ⟨(mem_filter.mp h).2, (hT v (mem_filter.mp h).1).2.2⟩
  have hG := (sum_gcd_shift_le _ _ _ hA _ hv).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hτ u hu)) (by have := log_natCast_nonneg V; positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hG (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun v h => ?_
  obtain ⟨hv, huv⟩ := mem_filter.mp h
  exact same_term_bound hj hw hjw hp (hT v hv).1 hmu (hT v hv).2.1 huv (hD u hu v hv) K Y

private def heightExponent : ℕ := 16 + 128 * 256 + 128 * 256 * 64 * 256

private theorem choice_height {J j w u : ℕ} (hj : j ≤ J ^ 16)
    (hw : w ≤ firstScale J ^ 256) (hu : u ≤ secondScale J ^ 256) :
    j * w * u ≤ J ^ heightExponent := by
  unfold heightExponent
  rw [pow_add, pow_add, pow_mul J (128 * 256 * 64), pow_mul J (128 * 256), pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul hj hw) hu

private theorem disc_height {J k l : ℕ} (hJ : 2 ≤ J)
    (hk : k ≤ J ^ heightExponent) (hl : l ≤ J ^ heightExponent) :
    discriminant k l ≤ J ^ ((heightExponent + 1) * 3) := by
  have h2 : 2 * J ^ heightExponent ≤ J ^ (heightExponent + 1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ hJ
  have h1 : slope k ≤ J ^ (heightExponent + 1) := by
    unfold slope; exact le_trans (by have := Nat.totient_le k; omega) h2
  have h3 : slope l ≤ J ^ (heightExponent + 1) := by
    unfold slope; exact le_trans (by have := Nat.totient_le l; omega) h2
  have h4 : ((k.totient : ℤ) - l.totient).natAbs ≤ J ^ (heightExponent + 1) := by
    refine (Int.natAbs_sub_le _ _).trans ?_
    simp only [Int.natAbs_natCast]
    exact le_trans (by have := Nat.totient_le k; have := Nat.totient_le l; omega) h2
  rw [pow_mul, pow_succ, sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul h1 h3) h4

private theorem cost_sum_order (j w K Y : ℕ) (T : Finset ℕ) :
    (∑ u ∈ T, ∑ v ∈ T, weight K Y (j * w * u) (j * w * v)) =
      2 * ∑ u ∈ T, ∑ v ∈ T with u < v, weight K Y (j * w * u) (j * w * v) := by
  let f (u v : ℕ) := weight K Y (j * w * u) (j * w * v)
  have he (u v : ℕ) : f u v = (if u < v then f u v else 0) + (if v < u then f v u else 0) := by
    rcases lt_trichotomy u v with h | h | h
    · simp [h, h.not_gt]
    · subst v; simp [f, weight_self]
    · simp [h, h.not_gt, f, weight_comm K Y (j * w * v) (j * w * u)]
  change (∑ u ∈ T, ∑ v ∈ T, f u v) = 2 * ∑ u ∈ T, ∑ v ∈ T with u < v, f u v
  rw [two_mul]
  conv_lhs =>
    arg 2; ext u; arg 2; ext v; rw [he]
  simp_rw [sum_add_distrib, sum_filter]
  congr 1
  exact sum_comm

private theorem seedPair_self_ge {B s : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) :
    1 / ((seed s : ℝ) ^ 2) ≤ seedPair B s s := by
  rw [sq, seedPair]
  refine div_le_div_of_nonneg_right (one_le_prod₀ ?_) (by positivity)
  intro p hp
  have h1 : (1 : ℝ) < p := by exact_mod_cast (hB p hp).one_lt
  unfold commonCost
  split_ifs <;> first | exact le_rfl | rw [le_div_iff₀ (by linarith)]; nlinarith

private theorem diagonal_inner (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ J : ℕ in atTop, ∀ K Y : ℕ, ∀ s ∈ goodSeeds A J,
      ∀ w ∈ eligible s (firstScale J),
        innerCost J K Y s s w w ≤ C * seedPair (seedPrimes A J) s s * (w : ℝ)⁻¹ := by
  have hb := btConst_pos
  refine ⟨2 * btConst * (1 + heightExponent), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 3, eventually_tau_le (heightExponent + 1),
    eventually_tau_le ((heightExponent + 1) * 3)] with J hJ hτ hD
  intro K Y s hs w hw
  let T := eligible s (secondScale J)
  let j := seed s
  let V := secondScale J ^ 256
  have hj : 0 < j := seed_pos hs
  have hj16 : j ≤ J ^ 16 := (mem_filter.mp hs).2.1
  obtain ⟨h1, _, h16, hle, hle'⟩ := scale_bounds hJ
  obtain ⟨hwp, hwa, hwb⟩ := mem_primeBand.mp (mem_filter.mp hw).1
  have hw0 := hwp.pos
  have hjw := (hj16.trans h16).trans_lt hwa
  have hJ0 : 0 < J := by omega
  have hjwU : j * w ≤ secondScale J := by
    exact (Nat.mul_le_mul ((hj16.trans h16).trans hle) hwb).trans
      (by rw [← sq]; exact Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 64))
  have hT (u) (hu : u ∈ T) : u.Prime ∧ j * w < u ∧ u ≤ V := by
    obtain ⟨hp, hlt, hhi⟩ := mem_primeBand.mp (mem_filter.mp hu).1
    exact ⟨hp, hjwU.trans_lt hlt, hhi⟩
  have hk (u) (hu : u ∈ T) := choice_height hj16 hwb (hT u hu).2.2
  have hτ' (u) (hu : u ∈ T) : (slope (j * w * u)).divisors.card ≤ J := by
    apply hτ
    · have := (hT u hu).1.pos; unfold slope; positivity
    · have htwo := Nat.mul_le_mul_right (J ^ heightExponent) (show 2 ≤ J by omega)
      rw [pow_succ']
      unfold slope
      have := Nat.totient_le (j * w * u)
      have := hk u hu
      omega
  have hD' (u) (hu : u ∈ T) (v) (hv : v ∈ T) (D : ℕ) (hd : D ≠ 0)
      (he : D = discriminant (j * w * u) (j * w * v)) : D.divisors.card ≤ J := by
    subst D
    exact hD _ hd (disc_height (by omega) (hk u hu) (hk v hv))
  have ht : (∑ u ∈ T, (u : ℝ)⁻¹) ≤ btConst :=
    (sum_le_sum_of_subset_of_nonneg (show T ⊆ primeBand (secondScale J) from filter_subset _ _)
      (fun _ _ _ => by positivity)).trans (band_mass_upper (by omega))
  have hS := ordered_inner_le hj hwp hjw hT hτ' hD' ht K Y
  have hV : V ≤ J ^ heightExponent := by
    simpa using choice_height (J := J) (j := 1) (w := 1) (u := V)
      (Nat.one_le_pow _ _ hJ0) (Nat.one_le_pow _ _ (by omega)) le_rfl
  have hvpos : 0 < V := by unfold V secondScale firstScale; positivity
  have hl : 1 + log V ≤ (1 + (heightExponent : ℝ)) * J := by
    have hlog := log_le_log (by positivity : 0 < (V : ℝ)) (Nat.cast_le.mpr hV)
    conv_rhs at hlog => rw [Nat.cast_pow, log_pow]
    have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ0
    linarith [mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg J))
      (Nat.cast_nonneg heightExponent)]
  have hscale : (j : ℝ) * J ^ 3 ≤ (w : ℝ) := by
    have h : j * J ^ 3 ≤ w := (Nat.mul_le_mul_right _ hj16).trans (by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right hJ0 (by decide : 16 + 3 ≤ 128)).trans hwa.le)
    exact_mod_cast h
  have hh := seedPair_self_ge (s := s) (B := seedPrimes A J) (fun _ hp =>
    Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)
  unfold innerCost
  rw [cost_sum_order]
  refine (mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity))
  change 2 * ((j * J : ℝ) / ((j * w : ℝ) ^ 2) * btConst * (J * (1 + log V))) ≤
    2 * btConst * (1 + (heightExponent : ℝ)) * (1 / (j : ℝ) ^ 2) * (w : ℝ)⁻¹
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ (j : ℝ) * J ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hscale (show (0 : ℝ) ≤ 1 + heightExponent by positivity)]

/-! ## Vanishing of the resultant -/

private def resultant (m n : ℕ) : ℕ :=
  ((m * m.totient * slope n : ℤ) - n * n.totient * slope m).natAbs

private theorem dvd_resultant_iff {m n r : ℕ} : r ∣ resultant m n ↔ rel m n r := by
  unfold resultant rel
  rw [← Int.natCast_dvd, Nat.modEq_iff_dvd, ← Int.dvd_neg, neg_sub]
  push_cast
  rfl

private theorem last_prime_le {i j w z : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hw : w.Prime) (hz : z.Prime) (hjw : j < w) (hiw : i < w) (hiz : i < z)
    (h : j * w * (j * w).totient * slope (i * z) =
      i * z * (i * z).totient * slope (j * w)) : w ≤ z := by
  have hφ (a : ℕ) (ha : 0 < a) (haw : a < w) : ¬ w ∣ a.totient :=
    fun hd => haw.not_ge ((Nat.le_of_dvd (Nat.totient_pos.mpr ha) hd).trans (Nat.totient_le a))
  have hwa : ¬ w ∣ slope (j * w) := by
    rw [slope, ← Nat.dvd_add_iff_right (dvd_mul_left w j), totient_large_prime hj hw hjw,
      hw.dvd_mul, or_iff_right (hφ j hj hjw)]
    intro hd
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hw.one_lt) hd
    have := hw.two_le
    omega
  have hd : w ∣ i * z * (i * z).totient * slope (j * w) := by
    rw [← h]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  rw [totient_large_prime hi hz hiz, hw.dvd_mul, or_iff_left hwa, hw.dvd_mul,
    hw.dvd_mul, hw.dvd_mul, or_iff_right (hφ i hi hiw),
    or_iff_right (show ¬ w ∣ i from fun h => hiw.not_ge (Nat.le_of_dvd hi h))] at hd
  rcases hd with h | h
  · exact Nat.le_of_dvd hz.pos h
  · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hz.one_lt) h).trans (Nat.sub_le _ _)

private theorem resultant_zero {i j w z : ℕ} (hi : 0 < i) (hj : 0 < j) (hw : w.Prime)
    (hz : z.Prime) (hjw : j < w) (hiw : i < w) (hjz : j < z) (hiz : i < z)
    (h0 : resultant (j * w) (i * z) = 0) : j = i ∧ w = z := by
  have h : j * w * (j * w).totient * slope (i * z) = i * z * (i * z).totient * slope (j * w) := by
    rw [resultant, Int.natAbs_eq_zero, sub_eq_zero] at h0
    exact_mod_cast h0
  have he := le_antisymm (last_prime_le hi hj hw hz hjw hiw hiz h)
    (last_prime_le hj hi hz hw hiz hjz hjw h.symm)
  subst z
  rw [totient_large_prime hj hw hjw, totient_large_prime hi hw hiw] at h
  have hc : j * j.totient * slope (i * w) = i * i.totient * slope (j * w) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hw.pos (Nat.sub_pos_of_lt hw.one_lt))
    calc
      _ = j * w * (j.totient * (w-1)) * slope (i * w) := by ring
      _ = _ := h
      _ = _ := by ring
  have hm (a : ℕ) (ha : 0 < a) (haw : a < w) :
      slope (a * w) + a.totient ≡ 0 [MOD w] := by
    have hh : slope (a * w) + a.totient = (a + a.totient) * w := by
      rw [slope, totient_large_prime ha hw haw, add_mul, Nat.mul_sub_one]
      have := Nat.le_mul_of_pos_right a.totient hw.pos
      omega
    rw [hh]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  let : Fact w.Prime := ⟨hw⟩
  have hcast := congrArg (Nat.cast : ℕ → ZMod w) hc
  have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hm i hi hiw)
  have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hm j hj hjw)
  push_cast at hcast h1 h2
  have hne (a : ℕ) (ha : 0 < a) (haw : a < w) : (a.totient : ZMod w) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => haw.not_ge ((Nat.le_of_dvd (Nat.totient_pos.mpr ha) hd).trans
      (Nat.totient_le a))
  have hij : (j : ZMod w) = i := by
    apply mul_right_cancel₀ (hne i hi hiw)
    apply mul_right_cancel₀ (hne j hj hjw)
    linear_combination -hcast + (j : ZMod w) * j.totient * h1 - (i : ZMod w) * i.totient * h2
  exact ⟨((ZMod.natCast_eq_natCast_iff _ _ _).mp hij).eq_of_lt_of_lt hjw hiw, rfl⟩

private theorem resultant_eq_seed {A J : ℕ} (hJ : 3 ≤ J) {s t : Finset ℕ}
    (hs : s ∈ goodSeeds A J) (ht : t ∈ goodSeeds A J) {w z : ℕ}
    (hw : w ∈ eligible s (firstScale J)) (hz : z ∈ eligible t (firstScale J))
    (h : resultant (seed s * w) (seed t * z) = 0) : s = t ∧ w = z := by
  obtain ⟨hp, hp', _⟩ := mem_primeBand.mp (mem_filter.mp hw).1
  obtain ⟨hq, hq', _⟩ := mem_primeBand.mp (mem_filter.mp hz).1
  have hs1 := (mem_filter.mp hs).2.1.trans (scale_bounds hJ).2.2.1
  have ht1 := (mem_filter.mp ht).2.1.trans (scale_bounds hJ).2.2.1
  obtain ⟨he, hwz⟩ := resultant_zero (seed_pos ht) (seed_pos hs) hp hq (hs1.trans_lt hp')
    (ht1.trans_lt hp') (hs1.trans_lt hq') (ht1.trans_lt hq') h
  have hf (S : Finset ℕ) (hS : S ∈ goodSeeds A J) : (seed S).primeFactors = S :=
    Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primesLE
      (mem_sdiff.mp (mem_powerset.mp (mem_filter.mp hS).1 h)).1
  exact ⟨(hf s hs).symm.trans ((congrArg Nat.primeFactors he).trans (hf t ht)), hwz⟩

/-! ## The common factor and congruence classes -/

private def seedGcd (j i : ℕ) : ℕ := Nat.gcd (Nat.gcd j j.totient) (Nat.gcd i i.totient)

private theorem coprime_eligible {A J X : ℕ} {s : Finset ℕ} (hs : s ∈ goodSeeds A J)
    {u : ℕ} (hu : u ∈ eligible s X) : (seed s).Coprime (u - 1) := by
  refine Nat.coprime_prod_left_iff.mpr fun p hp => ?_
  have hpr := Nat.prime_of_mem_primesLE (mem_sdiff.mp (mem_powerset.mp (mem_filter.mp hs).1 hp)).1
  exact hpr.coprime_iff_not_dvd.mpr ((mem_filter.mp hu).2 p hp)

private theorem eligible_data {A J : ℕ} (hJ : 3 ≤ J) {s : Finset ℕ} (hs : s ∈ goodSeeds A J)
    {w u : ℕ} (hw : w ∈ eligible s (firstScale J)) (hu : u ∈ eligible s (secondScale J)) :
    (seed s) < w ∧ seed s * w < u ∧ (seed s * w * u).totient =
      (seed s).totient * (w - 1) * (u - 1) := by
  obtain ⟨hp, hlow, hhi⟩ := mem_primeBand.mp (mem_filter.mp hw).1
  obtain ⟨hq, hu', _⟩ := mem_primeBand.mp (mem_filter.mp hu).1
  obtain ⟨h1, _, h16, hle, _⟩ := scale_bounds hJ
  have hsj := (mem_filter.mp hs).2.1.trans h16
  have hsw := hsj.trans_lt hlow
  have hsu : seed s * w < u := by
    apply lt_of_le_of_lt _ hu'
    exact (Nat.mul_le_mul (hsj.trans hle) hhi).trans
      (by rw [← sq]; exact Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 64))
  exact ⟨hsw, hsu, by rw [totient_large_prime (Nat.mul_pos (seed_pos hs) hp.pos) hq hsu,
    totient_large_prime (seed_pos hs) hp hsw]⟩

private theorem small_seed_gcd {A J : ℕ} (hJ : 3 ≤ J) {s : Finset ℕ} (hs : s ∈ goodSeeds A J)
    {w u d : ℕ} (hw : w ∈ eligible s (firstScale J)) (hu : u ∈ eligible s (secondScale J))
    (hd : 0 < d) (hdw : d < w) (hk : d ∣ seed s * w * u) (hφ : d ∣ (seed s * w * u).totient) :
    d ∣ Nat.gcd (seed s) (seed s).totient := by
  obtain ⟨_, hlt, he⟩ := eligible_data hJ hs hw hu
  have hp := (mem_primeBand.mp (mem_filter.mp hw).1).1
  have hq := (mem_primeBand.mp (mem_filter.mp hu).1).1
  have hdu := hdw.trans ((Nat.le_mul_of_pos_left _ (seed_pos hs)).trans_lt hlt)
  have hd1 := (hp.coprime_iff_not_dvd.mpr (fun h => hdw.not_ge (Nat.le_of_dvd hd h))).symm
  have hd2 := (hq.coprime_iff_not_dvd.mpr (fun h => hdu.not_ge (Nat.le_of_dvd hd h))).symm
  have hds := hd1.dvd_of_dvd_mul_right (hd2.dvd_of_dvd_mul_right hk)
  rw [he] at hφ
  exact Nat.dvd_gcd hds (((coprime_eligible hs hw).of_dvd_left hds).dvd_of_dvd_mul_right
    (((coprime_eligible hs hu).of_dvd_left hds).dvd_of_dvd_mul_right hφ))

private theorem common_gcd {A J K : ℕ} (hJ : 3 ≤ J) {s t : Finset ℕ}
    (hs : s ∈ goodSeeds A J) (ht : t ∈ goodSeeds A J) {w z u v : ℕ}
    (hw : w ∈ eligible s (firstScale J)) (hz : z ∈ eligible t (firstScale J))
    (hu : u ∈ eligible s (secondScale J)) (hv : v ∈ eligible t (secondScale J))
    (hc : compatible K (seed s * w * u) (seed t * z * v)) :
    Nat.gcd (slope (seed s * w))
      (Nat.gcd (slope (seed s * w * u)) (slope (seed t * z * v))) = seedGcd (seed s) (seed t) := by
  let m := seed s * w
  let n := seed t * z
  let g := Nat.gcd (slope (m * u)) (slope (n * v))
  let d := Nat.gcd (slope m) g
  obtain ⟨hjs, hmu, hφ⟩ := eligible_data hJ hs hw hu
  obtain ⟨_, _, hψ⟩ := eligible_data hJ ht hz hv
  have hw' := (mem_primeBand.mp (mem_filter.mp hw).1).1
  have hu' := (mem_primeBand.mp (mem_filter.mp hu).1).1
  have hm : 0 < m := Nat.mul_pos (seed_pos hs) hw'.pos
  have ham := Nat.gcd_dvd_left (slope m) g
  have hg := Nat.gcd_dvd_right (slope m) g
  have hgm : g ∣ slope (m * u) := Nat.gcd_dvd_left _ _
  have hgn : g ∣ slope (n * v) := Nat.gcd_dvd_right _ _
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by unfold slope; omega)
  have hmt : d ∣ m.totient := ((slope_mul_mod hm hu' hmu hgm).dvd_iff hg).mp
    (dvd_mul_of_dvd_left ham _)
  have hdm : d ∣ m := (Nat.dvd_add_iff_left hmt).mpr ham
  have hcw : w.Coprime m.totient := by
    rw [show m = seed s * w by rfl, totient_large_prime (seed_pos hs) hw' hjs,
      Nat.coprime_mul_iff_right]
    refine ⟨hw'.coprime_iff_not_dvd.mpr (fun h => hjs.not_ge
      ((Nat.le_of_dvd (Nat.totient_pos.mpr (seed_pos hs)) h).trans (Nat.totient_le _))), ?_⟩
    exact hw'.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hw'.one_lt) h
      have := hw'.two_le
      omega)
  have hdj : d ∣ seed s := (hcw.symm.of_dvd_left hmt).dvd_of_dvd_mul_right hdm
  have hdle := (Nat.le_of_dvd (seed_pos hs) hdj).trans ((mem_filter.mp hs).2.1.trans
    (scale_bounds hJ).2.2.1)
  have hdk := dvd_mul_of_dvd_left hdm u
  have he : m * u ≡ n * v [MOD g] := (Nat.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr hc.2.1)).symm
  have hdl := (he.dvd_iff hg).mp hdk
  refine Nat.dvd_antisymm (Nat.dvd_gcd
    (small_seed_gcd hJ hs hw hu hd (hdle.trans_lt (mem_primeBand.mp (mem_filter.mp hw).1).2.1)
      hdk ((Nat.dvd_add_iff_right hdk).mpr (hg.trans hgm)))
    (small_seed_gcd hJ ht hz hv hd (hdle.trans_lt (mem_primeBand.mp (mem_filter.mp hz).1).2.1)
      hdl ((Nat.dvd_add_iff_right hdl).mpr (hg.trans hgn)))) ?_
  let e := seedGcd (seed s) (seed t)
  have h1 : e ∣ Nat.gcd (seed s) (seed s).totient := Nat.gcd_dvd_left _ _
  have h2 : e ∣ Nat.gcd (seed t) (seed t).totient := Nat.gcd_dvd_right _ _
  have hd1 : e ∣ m := dvd_mul_of_dvd_left (h1.trans (Nat.gcd_dvd_left _ _)) _
  have hd2 : e ∣ n := dvd_mul_of_dvd_left (h2.trans (Nat.gcd_dvd_left _ _)) _
  have ht1 := h1.trans (Nat.gcd_dvd_right _ _)
  have ht2 := h2.trans (Nat.gcd_dvd_right _ _)
  refine Nat.dvd_gcd (dvd_add hd1 ?_) (Nat.dvd_gcd (dvd_add (dvd_mul_of_dvd_left hd1 u) ?_)
    (dvd_add (dvd_mul_of_dvd_left hd2 v) ?_))
  · rw [totient_large_prime (seed_pos hs) hw' hjs]; exact dvd_mul_of_dvd_left ht1 _
  · rw [hφ]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht1 _) _
  · rw [hψ]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht2 _) _

private def fibre (J : ℕ) (s : Finset ℕ) (w e d : ℕ) :=
  (eligible s (secondScale J)).filter fun u => e * d ∣ slope (seed s * w * u) ∧
    Nat.gcd (slope (seed s * w)) (e * d) = e

private theorem fibre_congruent {A J : ℕ} (hJ : 3 ≤ J) {s : Finset ℕ} (hs : s ∈ goodSeeds A J)
    {w u v e d : ℕ} (hw : w ∈ eligible s (firstScale J)) (he : 0 < e)
    (hu : u ∈ fibre J s w e d) (hv : v ∈ fibre J s w e d) : u ≡ v [MOD d] := by
  obtain ⟨hu, hu', hg⟩ := mem_filter.mp hu
  obtain ⟨hv, hv', _⟩ := mem_filter.mp hv
  let m := seed s * w
  have hm : 0 < m := Nat.mul_pos (seed_pos hs) (mem_primeBand.mp (mem_filter.mp hw).1).1.pos
  have hu1 := slope_mul_mod hm (mem_primeBand.mp (mem_filter.mp hu).1).1
    (eligible_data hJ hs hw hu).2.1 hu'
  have hv1 := slope_mul_mod hm (mem_primeBand.mp (mem_filter.mp hv).1).1
    (eligible_data hJ hs hw hv).2.1 hv'
  have hh := hu1.trans hv1.symm
  change Nat.gcd (slope m) (e * d) = e at hg
  have ht := Nat.coprime_div_gcd_div_gcd (m := slope m) (n := e * d) (by rw [hg]; exact he)
  rw [hg, Nat.mul_div_cancel_left _ he] at ht
  have hed : e ∣ slope m := hg ▸ Nat.gcd_dvd_left _ _
  apply Nat.ModEq.cancel_left_of_coprime ht.symm.gcd_eq_one
  apply Nat.ModEq.mul_left_cancel' he.ne'
  rw [← mul_assoc, Nat.mul_div_cancel' hed, ← mul_assoc, Nat.mul_div_cancel' hed]
  exact hh

private theorem resultant_small {A J : ℕ} (hJ : 3 ≤ J) {s t : Finset ℕ}
    (hs : s ∈ goodSeeds A J) (ht : t ∈ goodSeeds A J) {w z : ℕ}
    (hw : w ∈ eligible s (firstScale J)) (hz : z ∈ eligible t (firstScale J)) :
    resultant (seed s * w) (seed t * z) ^ 4 ≤ secondScale J := by
  let W := firstScale J ^ 256
  obtain ⟨h3, _, h16, hle, _⟩ := scale_bounds hJ
  have hW : 3 ≤ W := h3.trans hle
  have hW0 : 0 < W := by omega
  have hm : seed s * w ≤ W ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul ((mem_filter.mp hs).2.1.trans (h16.trans hle))
      (mem_primeBand.mp (mem_filter.mp hw).1).2.2
  have hn : seed t * z ≤ W ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul ((mem_filter.mp ht).2.1.trans (h16.trans hle))
      (mem_primeBand.mp (mem_filter.mp hz).1).2.2
  have hprod (a b : ℕ) (ha : a ≤ W ^ 2) (hb : b ≤ W ^ 2) :
      a * a.totient * slope b ≤ W ^ 7 := by
    have hh : slope b ≤ W ^ 3 := by
      have h2 := Nat.mul_le_mul_right (W ^ 2) (show 2 ≤ W by omega)
      rw [pow_succ']; unfold slope; have := Nat.totient_le b; omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul ha ((Nat.totient_le a).trans ha)) hh).trans_eq (by ring)
  have hR : resultant (seed s * w) (seed t * z) ≤ W ^ 8 := by
    unfold resultant
    refine (Int.natAbs_sub_le _ _).trans ?_
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    have h2 := Nat.mul_le_mul_right (W ^ 7) (show 2 ≤ W by omega)
    rw [pow_succ']
    exact (Nat.add_le_add (hprod _ _ hm hn) (hprod _ _ hn hm)).trans (by omega)
  refine (Nat.pow_le_pow_left hR 4).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hW0 (by decide : 8 * 4 ≤ 64)

private theorem small_fibre {A J : ℕ} (hJ : 3 ≤ J) {s : Finset ℕ} (hs : s ∈ goodSeeds A J)
    {w e d : ℕ} (hw : w ∈ eligible s (firstScale J)) (he : 0 < e)
    (hd : 0 < d) (hdu : d ^ 4 ≤ secondScale J) :
    (∑ u ∈ fibre J s w e d, (u : ℝ)⁻¹) ≤ btConst / d.totient := by
  obtain ⟨h1, _, _, h2, h3⟩ := scale_bounds hJ
  have hu : 1 < secondScale J := by omega
  have hle := (Nat.pow_le_pow_right hd (by decide : 2 ≤ 4)).trans hdu
  exact band_mod_bound hd hle hu ((filter_subset _ _).trans (filter_subset _ _))
    (fun _ h _ h' => fibre_congruent hJ hs hw he h h')

open Classical in
private def externalPrimes (J j i w z : ℕ) : Finset ℕ :=
  (smallPrimes (firstScale J)).filter fun p => exceptional j i w z p

private def scaleProduct (S : Finset ℕ) (c : ℝ) : ℝ := ∏ p ∈ S, (1 + c / p)

private def lineGcd (s t : Finset ℕ) (w z u v : ℕ) :=
  Nat.gcd (slope (seed s * w * u)) (slope (seed t * z * v))

open Classical in
private def group (K : ℕ) (s t : Finset ℕ) (w z u v d : ℕ) : Prop :=
  compatible K (seed s * w * u) (seed t * z * v) ∧
    lineGcd s t w z u v = seedGcd (seed s) (seed t) * d

open Classical in
private def active (J K : ℕ) (s t : Finset ℕ) (w z : ℕ) : Finset ℕ :=
  (resultant (seed s * w) (seed t * z)).divisors.filter fun d =>
    ∃ u ∈ eligible s (secondScale J), ∃ v ∈ eligible t (secondScale J), group K s t w z u v d

private theorem seedGcd_pos {s t : Finset ℕ} {A J : ℕ} (hs : s ∈ goodSeeds A J)
    (_ht : t ∈ goodSeeds A J) : 0 < seedGcd (seed s) (seed t) :=
  Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (seed_pos hs))

private theorem group_fibres {A J K : ℕ} (hJ : 3 ≤ J) {s t : Finset ℕ}
    (hs : s ∈ goodSeeds A J) (ht : t ∈ goodSeeds A J) {w z u v d : ℕ}
    (hw : w ∈ eligible s (firstScale J)) (hz : z ∈ eligible t (firstScale J))
    (hu : u ∈ eligible s (secondScale J)) (hv : v ∈ eligible t (secondScale J))
    (hg : group K s t w z u v d) :
    u ∈ fibre J s w (seedGcd (seed s) (seed t)) d ∧
    v ∈ fibre J t z (seedGcd (seed s) (seed t)) d := by
  have h1 := common_gcd hJ hs ht hw hz hu hv hg.1
  have h2 := common_gcd hJ ht hs hz hw hv hu (compatible_symm hg.1)
  rw [Nat.gcd_comm (slope (seed t * z * v)), seedGcd, Nat.gcd_comm (Nat.gcd (seed t) _)] at h2
  unfold fibre
  rw [← hg.2]
  exact ⟨mem_filter.mpr ⟨hu, Nat.gcd_dvd_left _ _, h1⟩,
    mem_filter.mpr ⟨hv, Nat.gcd_dvd_right _ _, h2⟩⟩

private theorem group_exists {A J K : ℕ} (hJ : 3 ≤ J) {s t : Finset ℕ}
    (hs : s ∈ goodSeeds A J) (ht : t ∈ goodSeeds A J) {w z u v : ℕ}
    (hw : w ∈ eligible s (firstScale J)) (hz : z ∈ eligible t (firstScale J))
    (hu : u ∈ eligible s (secondScale J)) (hv : v ∈ eligible t (secondScale J))
    (hR : resultant (seed s * w) (seed t * z) ≠ 0)
    (hc : compatible K (seed s * w * u) (seed t * z * v)) :
    ∃ d ∈ active J K s t w z, group K s t w z u v d := by
  classical
  have hm := Nat.mul_pos (seed_pos hs) (mem_primeBand.mp (mem_filter.mp hw).1).1.pos
  have hn := Nat.mul_pos (seed_pos ht) (mem_primeBand.mp (mem_filter.mp hz).1).1.pos
  have hrel := compatible_rel hm hn (mem_primeBand.mp (mem_filter.mp hu).1).1
    (mem_primeBand.mp (mem_filter.mp hv).1).1 (eligible_data hJ hs hw hu).2.1
    (eligible_data hJ ht hz hv).2.1 hc
  have hg : seedGcd (seed s) (seed t) ∣ lineGcd s t w z u v := by
    rw [← common_gcd hJ hs ht hw hz hu hv hc]; exact Nat.gcd_dvd_right _ _
  obtain ⟨d, hd⟩ := hg
  have hgd : group K s t w z u v d := ⟨hc, hd⟩
  have hdg : d ∣ lineGcd s t w z u v := hd ▸ dvd_mul_left _ _
  exact ⟨d, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdg.trans (dvd_resultant_iff.mpr hrel), hR⟩,
    u, hu, v, hv, hgd⟩, hgd⟩

private def telescopeConst : ℝ := (34 * 64 : ℝ) ^ 32 * 2

private theorem scaleProduct_small {p : ℕ} {S : Finset ℕ} (hp : p.Prime) (hs : S ⊆ p.primesLE) :
    scaleProduct S 32 ≤ telescopeConst * Real.sqrt p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : 1 ≤ log (p + 1 : ℝ) := by
    conv_lhs => rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by linarith [exp_one_lt_d9])
  have hm := seedMass_le hs hp.one_lt hlog
  have hpos : 0 ≤ seedMass S := prod_nonneg fun _ _ => by positivity
  calc
    _ ≤ seedMass S ^ 32 := by
      unfold scaleProduct seedMass
      rw [← prod_pow]
      refine prod_le_prod₀ (fun _ _ => by positivity) fun q hq => ?_
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ (q : ℝ)⁻¹ by
        linarith [show 0 ≤ (q : ℝ)⁻¹ by positivity]) 32
      norm_num at h
      rw [div_eq_mul_inv]
      linarith
    _ ≤ (34 * log (p + 1 : ℝ)) ^ 32 := pow_le_pow_left₀ hpos hm _
    _ ≤ (34 * 64 * ((p + 1 : ℝ) ^ ((1 : ℝ) / 64))) ^ 32 := by
      apply pow_le_pow_left₀ (by linarith) _
      linarith [log_le_rpow_div (show (0 : ℝ) ≤ p + 1 by positivity)
        (show (0 : ℝ) < 1 / 64 by norm_num)]
    _ ≤ _ := by
      rw [mul_pow, ← rpow_mul_natCast (by positivity : (0 : ℝ) ≤ p + 1),
        show (1 : ℝ) / 64 * (32 : ℕ) = 1 / 2 by norm_num, ← sqrt_eq_rpow, telescopeConst,
        mul_assoc]
      gcongr
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_sqrt (by positivity), mul_pow, sq_sqrt hp0.le]
      linarith

private theorem scaleProduct_telescope {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) :
    scaleProduct S 32 ≤ 1 + (32 * telescopeConst) * ∑ p ∈ S, (Real.sqrt p)⁻¹ := by
  induction S using induction_on_max with
  | empty => simp [scaleProduct]
  | @insert p S hlt ih =>
    have hp := hs p (mem_insert_self _ _)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hpS : p ∉ S := fun h => (hlt p h).false
    have hS (q) (hq : q ∈ S) := hs q (mem_insert_of_mem hq)
    have hsub : S ⊆ p.primesLE := fun q hq => Nat.mem_primesLE.mpr ⟨(hlt q hq).le, hS q hq⟩
    have hprod := scaleProduct_small hp hsub
    have hstep : 32 / (p : ℝ) * scaleProduct S 32 ≤ 32 * telescopeConst * (Real.sqrt p)⁻¹ := by
      refine (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 32 / (p : ℝ))).trans_eq ?_
      field_simp
      rw [sq_sqrt hp0.le, mul_comm]
    rw [show scaleProduct (insert p S) 32 = (1 + 32 / (p : ℝ)) * scaleProduct S 32 from
      prod_insert hpS, sum_insert hpS]
    linarith only [ih hS, hstep]

private theorem penalty_product_bound (J j i w z : ℕ) :
    scaleProduct (externalPrimes J j i w z) 2 * scaleProduct (externalPrimes J j i w z) 8 ≤
      (1 + 32 * telescopeConst) * penalty (firstScale J) j i w z := by
  classical
  let S := externalPrimes J j i w z
  have hS (p) (hp : p ∈ S) := Nat.prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp hp).1).1
  refine le_trans (b := scaleProduct S 32) ?_ ?_
  · rw [scaleProduct, scaleProduct, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    have h0 : (0 : ℝ) < p := by linarith
    field_simp
    linarith
  · have hpos : 0 ≤ telescopeConst := by unfold telescopeConst; positivity
    have hs : 0 ≤ ∑ p ∈ S, (Real.sqrt p)⁻¹ := sum_nonneg fun _ _ => by positivity
    change _ ≤ (1 + 32 * telescopeConst) * (1 + ∑ p ∈ S, (Real.sqrt p)⁻¹)
    linarith only [scaleProduct_telescope hS, hpos, hs]

open Classical in
private def groupCost (J K Y : ℕ) (s t : Finset ℕ) (w z d : ℕ) :=
  ∑ u ∈ eligible s (secondScale J), ∑ v ∈ eligible t (secondScale J),
    if group K s t w z u v d then weight K Y (seed s * w * u) (seed t * z * v) else 0

private theorem innerCost_le_sum {A J K Y : ℕ} (hJ : 3 ≤ J) {s t : Finset ℕ}
    (hs : s ∈ goodSeeds A J) (ht : t ∈ goodSeeds A J) {w z : ℕ}
    (hw : w ∈ eligible s (firstScale J)) (hz : z ∈ eligible t (firstScale J))
    (hR : resultant (seed s * w) (seed t * z) ≠ 0) :
    innerCost J K Y s t w z ≤ ∑ d ∈ active J K s t w z, groupCost J K Y s t w z d := by
  classical
  rw [innerCost]
  unfold groupCost
  rw [sum_comm (s := active J K s t w z)]
  refine sum_le_sum fun u hu => ?_
  rw [sum_comm (s := active J K s t w z)]
  refine sum_le_sum fun v hv => ?_
  by_cases hc : compatible K (seed s * w * u) (seed t * z * v)
  · obtain ⟨d, hd, hg⟩ := group_exists hJ hs ht hw hz hu hv hR hc
    refine le_trans ?_ (single_le_sum (fun d _ => ?_) hd)
    · rw [ite_eq_left hg]
    · split_ifs
      · exact weight_nonneg _ _ _ _
      · exact le_rfl
  · simp [weight, hc, group]

/-! ## A divisor sum over the active classes -/

private theorem totient_ratio_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (∑ d ∈ (p ^ n).divisors, (d : ℝ) / (d.totient : ℝ) ^ 2) ≤ 1 + 8 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have h (k : ℕ) : (↑(p ^ (k + 1)) : ℝ) / ((p ^ (k + 1)).totient : ℝ) ^ 2 ≤
      8 / (p : ℝ) * ((p : ℝ)⁻¹ ^ k - (p : ℝ)⁻¹ ^ (k + 1)) := by
    rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one,
      Nat.cast_pow, Nat.cast_pow, inv_pow, inv_pow, pow_succ]
    have hpow := pow_le_pow_left₀ hp0.le (show (p : ℝ) ≤ 2 * (p - 1 : ℝ) by linarith) 3
    field_simp
    linarith only [hpow]
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ']
  simp only [pow_zero, Nat.totient_one, Nat.cast_one, one_pow, div_one]
  rw [add_comm]
  refine add_le_add le_rfl ((sum_le_sum (fun k _ => h k)).trans ?_)
  rw [← mul_sum, sum_range_sub', pow_zero]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

open ArithmeticFunction in
private theorem totient_ratio_divisors {N : ℕ} (hN : N ≠ 0) :
    (∑ d ∈ N.divisors, (d : ℝ) / (d.totient : ℝ) ^ 2) ≤ scaleProduct N.primeFactors 8 := by
  let f : ArithmeticFunction ℝ := ⟨fun d => (d : ℝ) / (d.totient : ℝ) ^ 2, by simp⟩
  have hf : f.IsMultiplicative := by
    constructor
    · change (1 : ℕ) / ((1 : ℕ).totient : ℝ) ^ 2 = 1
      simp
    · intro a b hab
      change ((a * b : ℕ) : ℝ) / ((a * b).totient : ℝ) ^ 2 =
        (a : ℝ) / (a.totient : ℝ) ^ 2 * ((b : ℝ) / (b.totient : ℝ) ^ 2)
      rw [Nat.totient_mul hab, Nat.cast_mul, Nat.cast_mul, mul_pow, div_mul_div_comm]
  have hg : (f * ↑zeta).IsMultiplicative := hf.mul isMultiplicative_zeta.natCast
  change (∑ d ∈ N.divisors, f d) ≤ _
  rw [← coe_mul_zeta_apply, IsMultiplicative.multiplicative_factorization _ hg hN,
    Finsupp.prod, Nat.support_factorization]
  simp_rw [coe_mul_zeta_apply]
  refine prod_le_prod₀ (fun p _ => sum_nonneg fun d _ => ?_) fun p hp =>
    totient_ratio_prime (Nat.prime_of_mem_primeFactors hp) _
  exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

private theorem scaleProduct_nonneg (S : Finset ℕ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ scaleProduct S c := prod_nonneg fun _ _ => by positivity

private theorem scaleProduct_cover {S T U : Finset ℕ} {c : ℝ} (hc : 0 ≤ c) (h : S ⊆ T ∪ U) :
    scaleProduct S c ≤ scaleProduct T c * scaleProduct U c := by
  have hm {V W : Finset ℕ} (hv : V ⊆ W) : scaleProduct V c ≤ scaleProduct W c :=
    prod_le_prod_of_subset_of_one_le₀ hv (fun _ _ => by positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  refine (hm h).trans ?_
  have he : scaleProduct T c * scaleProduct U c =
      scaleProduct (T ∪ U) c * scaleProduct (T ∩ U) c := prod_union_inter.symm
  rw [he]
  exact le_mul_of_one_le_right (scaleProduct_nonneg _ hc)
    (by simpa [scaleProduct] using hm (empty_subset (T ∩ U)))

private theorem scaleProduct_exp (S : Finset ℕ) {c : ℝ} (hc : 0 ≤ c) :
    scaleProduct S c ≤ exp (c * ∑ p ∈ S, (p : ℝ)⁻¹) := by
  rw [mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
  rw [div_eq_mul_inv, add_comm]
  exact add_one_le_exp _

private theorem scaleProduct_seed {s : Finset ℕ} {A J : ℕ} (hs : s ∈ goodSeeds A J)
    {c : ℝ} (hc : 0 ≤ c) : scaleProduct s c ≤ exp (c * 4) := by
  refine (scaleProduct_exp s hc).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hc))
  exact (mem_filter.mp hs).2.2.trans (div_le_self (by norm_num) (by simp))

private theorem scaleProduct_large {D J E : ℕ} (hJ : 3 ≤ J) (hD : D ≠ 0) (hE : D ≤ J ^ E)
    {c : ℝ} (hc : 0 ≤ c) :
    scaleProduct (D.primeFactors \ smallPrimes (firstScale J)) c ≤ exp (c * E) := by
  let S := D.primeFactors \ smallPrimes (firstScale J)
  have hbig (p : ℕ) (hp : p ∈ S) : J ≤ p := by
    by_contra! h
    have hle := (Nat.pow_le_pow_left h.le 2).trans (scale_bounds hJ).2.1
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨(Nat.le_self_pow (by decide : 2 ≠ 0) p).trans hle,
        Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1⟩, hle⟩)
  have hprod : (∏ p ∈ S, p) ∣ D :=
    (prod_dvd_prod_of_subset S D.primeFactors id sdiff_subset).trans D.prod_primeFactors_dvd
  have hcard : S.card ≤ E := by
    apply (Nat.pow_le_pow_iff_right (show 1 < J by omega)).mp
    rw [← prod_const]
    exact (prod_le_prod hbig).trans ((Nat.le_of_dvd (Nat.pos_of_ne_zero hD) hprod).trans hE)
  refine (scaleProduct_exp S hc).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hc))
  calc
    _ ≤ ∑ _p ∈ S, (1 : ℝ) := sum_le_sum fun p hp =>
      inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ p by have := hbig p hp; omega))
    _ ≤ _ := by simpa using Nat.cast_le (α := ℝ) |>.mpr hcard

private def scaleConstant (E : ℕ) (c : ℝ) := exp (c * 4) * exp (c * 4) * exp (c * E)

private theorem scaleProduct_parts {D J E A : ℕ} (hJ : 3 ≤ J) (hD : D ≠ 0) (hE : D ≤ J ^ E)
    {c : ℝ} (hc : 0 ≤ c) {s t : Finset ℕ} (hs : s ∈ goodSeeds A J) (ht : t ∈ goodSeeds A J)
    {P Q : Finset ℕ} (hP : P ⊆ D.primeFactors)
    (hQ : ∀ p ∈ P, p ∈ smallPrimes (firstScale J) → p ∉ s → p ∉ t → p ∈ Q) :
    scaleProduct P c ≤ scaleConstant E c * scaleProduct Q c := by
  let T := D.primeFactors \ smallPrimes (firstScale J)
  have hsub : P ⊆ (s ∪ t) ∪ T ∪ Q := by
    intro p hp
    by_cases h : p ∈ smallPrimes (firstScale J)
    · simp only [mem_union]
      specialize hQ p hp h
      tauto
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hP hp, h⟩))
  refine (scaleProduct_cover hc hsub).trans (mul_le_mul_of_nonneg_right ?_
    (scaleProduct_nonneg _ hc))
  refine (scaleProduct_cover hc (Subset.refl (s ∪ t ∪ T))).trans ?_
  exact mul_le_mul ((scaleProduct_cover hc (Subset.refl (s ∪ t))).trans
    (mul_le_mul (scaleProduct_seed hs hc) (scaleProduct_seed ht hc) (scaleProduct_nonneg _ hc)
      (exp_pos _).le)) (scaleProduct_large hJ hD hE hc) (scaleProduct_nonneg _ hc) (by positivity)

private theorem seed_prime {s : Finset ℕ} {A J : ℕ} (hs : s ∈ goodSeeds A J)
    (p : ℕ) (hp : p ∈ s) : p.Prime :=
  Nat.prime_of_mem_primesLE (mem_sdiff.mp (mem_powerset.mp (mem_filter.mp hs).1 hp)).1

private theorem small_not_dvd {A J : ℕ} (hJ : 3 ≤ J) {s : Finset ℕ} (hs : s ∈ goodSeeds A J)
    {w u p : ℕ} (hw : w ∈ eligible s (firstScale J)) (hu : u ∈ eligible s (secondScale J))
    (hp : p ∈ smallPrimes (firstScale J)) (hps : p ∉ s) : ¬p ∣ seed s * w * u := by
  obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  obtain ⟨hw', hlt, _⟩ := mem_primeBand.mp (mem_filter.mp hw).1
  obtain ⟨hu', hlt', _⟩ := mem_primeBand.mp (mem_filter.mp hu).1
  obtain ⟨_, _, _, h1, h2⟩ := scale_bounds hJ
  rw [hpr.dvd_mul, hpr.dvd_mul, Nat.prime_dvd_prime_iff_eq hpr hw',
    Nat.prime_dvd_prime_iff_eq hpr hu']
  exact not_or.mpr ⟨not_or.mpr ⟨prime_not_dvd_seed hpr (seed_prime hs) hps,
    (hle.trans_lt hlt).ne⟩, (hle.trans_lt (h1.trans_lt (h2.trans_lt hlt'))).ne⟩

private theorem active_external {A J K : ℕ} (hJ : 3 ≤ J) {s t : Finset ℕ}
    (hs : s ∈ goodSeeds A J) (ht : t ∈ goodSeeds A J) {w z d p : ℕ}
    (hw : w ∈ eligible s (firstScale J)) (hz : z ∈ eligible t (firstScale J))
    (hd : d ∈ active J K s t w z) (hp : p ∈ smallPrimes (firstScale J))
    (hps : p ∉ s) (hpt : p ∉ t) (hpd : p ∣ d) :
    p ∈ externalPrimes J (seed s) (seed t) w z := by
  classical
  obtain ⟨hdr, u, hu, v, hv, hg⟩ := mem_filter.mp hd
  have hpr := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hpk := small_not_dvd hJ hs hw hu hp hps
  have hpl := small_not_dvd hJ ht hz hv hp hpt
  have hpg : p ∣ lineGcd s t w z u v := by rw [hg.2]; exact dvd_mul_of_dvd_right hpd _
  refine mem_filter.mpr ⟨hp, Or.inr (Or.inr ⟨?_, dvd_resultant_iff.mp
    (hpd.trans (Nat.dvd_of_mem_divisors hdr))⟩)⟩
  rw [hpr.dvd_mul, hpr.dvd_mul]
  rintro ((h | h) | h)
  · exact hpl (dvd_mul_of_dvd_left h _)
  · have hφ := h.trans (Nat.totient_dvd_of_dvd (dvd_mul_right (seed t * z) v))
    exact hpl ((Nat.dvd_add_iff_left hφ).mpr (hpg.trans (Nat.gcd_dvd_right _ _)))
  · have hφ := h.trans (Nat.totient_dvd_of_dvd (dvd_mul_of_dvd_left (dvd_mul_right (seed s) w) u))
    exact hpk ((Nat.dvd_add_iff_left hφ).mpr (hpg.trans (Nat.gcd_dvd_left _ _)))

private theorem active_sum_le (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ J : ℕ in atTop,
      ∀ K ≥ J, ∀ s ∈ goodSeeds A J, ∀ t ∈ goodSeeds A J,
      ∀ w ∈ eligible s (firstScale J), ∀ z ∈ eligible t (firstScale J),
        resultant (seed s * w) (seed t * z) ≠ 0 →
        (∑ d ∈ active J K s t w z, (d : ℝ) / (d.totient : ℝ) ^ 2) ≤
          C * scaleProduct (externalPrimes J (seed s) (seed t) w z) 8 := by
  classical
  refine ⟨scaleConstant (128 * 256 * 64) 8, by unfold scaleConstant; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with J hJ K _ s hs t ht w hw z hz hR
  let T := active J K s t w z
  let M := ∏ d ∈ T, d
  have hM : M ≠ 0 := prod_ne_zero_iff.mpr fun d hd =>
    (Nat.pos_of_mem_divisors (mem_filter.mp hd).1).ne'
  have hT : T ⊆ M.divisors := fun d hd => Nat.mem_divisors.mpr ⟨dvd_prod_of_mem id hd, hM⟩
  have hfac (p) (hp : p ∈ M.primeFactors) : ∃ d ∈ T, p ∣ d :=
    ((Nat.prime_of_mem_primeFactors hp).prime.dvd_finsetProd_iff id).mp
      (Nat.dvd_of_mem_primeFactors hp)
  have hE : resultant (seed s * w) (seed t * z) ≤ J ^ (128 * 256 * 64) := by
    rw [pow_mul, pow_mul]
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (resultant_small hJ hs ht hw hz)
  refine (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => by positivity)).trans
    ((totient_ratio_divisors hM).trans (scaleProduct_parts hJ hR hE (by norm_num) hs ht ?_ ?_))
  · intro p hp
    obtain ⟨d, hd, hpd⟩ := hfac p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      hpd.trans (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1), hR⟩
  · intro p hp hp' hps hpt
    obtain ⟨d, hd, hpd⟩ := hfac p hp
    exact active_external hJ hs ht hw hz hd hp' hps hpt hpd

/-! ## The contribution of common prime factors -/

private def charged (B s t : Finset ℕ) :=
  B.filter fun p => p ∣ (seed s).totient ∧ p ∣ (seed t).totient

private def primeWeight (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹

private theorem seedPrime_isSmall {A J p : ℕ} (hJ : 3 ≤ J) (hp : p ∈ seedPrimes A J) :
    p ∈ smallPrimes (firstScale J) := by
  obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
  have h := (Nat.pow_le_pow_left hle 2).trans (scale_bounds hJ).2.1
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
    ⟨(Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h, hpr⟩, h⟩

private theorem seed_compat {A J K : ℕ} (hJ : 3 ≤ J) (hK : J ≤ K) {s t : Finset ℕ}
    (hs : s ∈ goodSeeds A J) (ht : t ∈ goodSeeds A J) {w z u v : ℕ}
    (hw : w ∈ eligible s (firstScale J)) (hz : z ∈ eligible t (firstScale J))
    (hu : u ∈ eligible s (secondScale J)) (hv : v ∈ eligible t (secondScale J))
    (hc : compatible K (seed s * w * u) (seed t * z * v)) {p : ℕ}
    (hp : p ∈ charged (seedPrimes A J) s t) : p ∈ s ↔ p ∈ t := by
  obtain ⟨hp, hφ, hψ⟩ := mem_filter.mp hp
  obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
  have he := hc.2.2 p (Nat.mem_primesLE.mpr ⟨hle.trans hK, hpr⟩)
    (hφ.trans (Nat.totient_dvd_of_dvd (dvd_mul_of_dvd_left (dvd_mul_right (seed s) w) u)))
    (hψ.trans (Nat.totient_dvd_of_dvd (dvd_mul_of_dvd_left (dvd_mul_right (seed t) z) v)))
  constructor
  · intro hps
    by_contra hpt
    exact small_not_dvd hJ ht hz hv (seedPrime_isSmall hJ hp) hpt
      (he.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_prod_of_mem id hps) _) _))
  · intro hpt
    by_contra hps
    exact small_not_dvd hJ hs hw hu (seedPrime_isSmall hJ hp) hps
      (he.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_prod_of_mem id hpt) _) _))

private theorem seedPair_eq {A J : ℕ} {s t : Finset ℕ} (hs : s ∈ goodSeeds A J)
    (ht : t ∈ goodSeeds A J)
    (hc : ∀ p ∈ charged (seedPrimes A J) s t, p ∈ s ↔ p ∈ t) :
    seedPair (seedPrimes A J) s t =
      (seedGcd (seed s) (seed t) : ℝ) * primeWeight (charged (seedPrimes A J) s t) /
        ((seed s : ℝ) * seed t) := by
  let B := seedPrimes A J
  let e := seedGcd (seed s) (seed t)
  have hed : e ∣ seed s := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have heφ : e ∣ (seed s).totient := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have heψ : e ∣ (seed t).totient := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hsf : (seed s).primeFactors = s := Nat.primeFactors_prod (seed_prime hs)
  have hsq := (seed s).squarefree_prod_primeFactors
  rw [hsf] at hsq
  have he : e.primeFactors = B.filter fun p => p ∣ e := by
    ext p
    constructor
    · intro hp
      have hps := Nat.primeFactors_mono hed (seed_pos hs).ne' hp
      rw [hsf] at hps
      exact mem_filter.mpr ⟨mem_powerset.mp (mem_filter.mp hs).1 hps,
        Nat.dvd_of_mem_primeFactors hp⟩
    · intro hp
      obtain ⟨hb, hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE (mem_sdiff.mp hb).1, hd,
        (seedGcd_pos hs ht).ne'⟩
  have he' : (e : ℝ) = ∏ p ∈ B, if p ∣ e then (p : ℝ) else 1 := by
    rw [← prod_filter, ← he, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree
      (show Squarefree e from fun x h => hsq x (h.trans hed))]
  rw [seedPair, primeWeight, charged]
  change _ / _ = (e : ℝ) * _ / _
  rw [he', prod_filter, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  by_cases h : p ∣ (seed s).totient ∧ p ∣ (seed t).totient
  · have heq := hc p (mem_filter.mpr ⟨hp, h⟩)
    have hcost : (1 - (p : ℝ)⁻¹)⁻¹ = p / (p - 1 : ℝ) := by
      have hn := sub_pos.mpr hp1
      rw [show 1 - (p : ℝ)⁻¹ = (p - 1 : ℝ) / p by field_simp, inv_div]
    by_cases hps : p ∈ s
    · have hpe : p ∣ e := Nat.dvd_gcd (Nat.dvd_gcd (dvd_prod_of_mem id hps) h.1)
        (Nat.dvd_gcd (dvd_prod_of_mem id (heq.mp hps)) h.2)
      simp only [commonCost, h, hps, heq.mp hps, hpe, ite_true, and_self, hcost]
      ring
    · have hpe : ¬p ∣ e := fun hd => prime_not_dvd_seed hpr (seed_prime hs) hps (hd.trans hed)
      simp [commonCost, h, hps, mt heq.mpr hps, hpe, hcost]
  · have hpe : ¬p ∣ e := fun hd => h ⟨hd.trans heφ, hd.trans heψ⟩
    simp [commonCost, h, hpe]

private theorem seed_totient_prime_le {A J p : ℕ} {s : Finset ℕ} (hs : s ∈ goodSeeds A J)
    (hp : p.Prime) (hd : p ∣ (seed s).totient) : p ≤ J := by
  have hsf : (seed s).primeFactors = s := Nat.primeFactors_prod (seed_prime hs)
  rw [Nat.totient_eq_div_primeFactors_mul, hsf, ← show seed s = ∏ q ∈ s, q by rfl,
    Nat.div_self (seed_pos hs), one_mul] at hd
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have hqJ := (Nat.mem_primesLE.mp (mem_sdiff.mp (mem_powerset.mp
    (mem_filter.mp hs).1 hq)).1).1
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt (seed_prime hs _ hq).one_lt) hpq).trans
    ((Nat.sub_le _ _).trans hqJ)

private theorem primeWeight_one {p : ℕ} (hp : p.Prime) : 1 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact one_le_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ h)) |>.mpr (sub_le_self _ (by positivity))

private theorem correction_parts {D : ℕ} (hD : D ≠ 0) (Y : ℕ) {C : Finset ℕ}
    (hC : ∀ p ∈ C, p.Prime) :
    correction Y D ≤ primeWeight C * scaleProduct (D.primeFactors \ C) 2 := by
  let P := Y.primesLE.filter fun p => p ∣ D
  have hp : P ⊆ C ∪ (D.primeFactors \ C) := by
    intro p h
    by_cases hm : p ∈ C
    · exact mem_union_left _ hm
    exact mem_union_right _ (mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primesLE (mem_filter.mp h).1, (mem_filter.mp h).2, hD⟩, hm⟩)
  have hu (p) (h : p ∈ C ∪ (D.primeFactors \ C)) : p.Prime :=
    (mem_union.mp h).elim (hC p) fun h' => Nat.prime_of_mem_primeFactors (mem_sdiff.mp h').1
  have hu' (p) (h : p ∈ C ∪ (D.primeFactors \ C)) := primeWeight_one (hu p h)
  rw [correction, ← prod_filter]
  refine (prod_le_prod_of_subset_of_one_le₀ hp (fun p h => zero_le_one.trans (hu' p (hp h)))
    (fun p h _ => hu' p h)).trans ?_
  rw [prod_union disjoint_sdiff_self_right]
  have hpos : 0 ≤ primeWeight C :=
    prod_nonneg fun p h => zero_le_one.trans (primeWeight_one (hC p h))
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ ?_) hpos
  · exact fun p h => zero_le_one.trans (hu' p (mem_union_right _ h))
  · intro p h
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hu p (mem_union_right _ h)).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have h1 : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
    rw [← one_div, div_le_iff₀ h1]
    field_simp
    linarith

private def freePrimes (J m n d : ℕ) := (smallPrimes (firstScale J)).filter fun p =>
  ¬p ∣ m ∧ ¬p ∣ n ∧ ¬p ∣ d ∧ ¬(p ∣ m.totient ∧ p ∣ n.totient)

private def freeProduct (J m n d u v : ℕ) := scaleProduct
  ((freePrimes J m n d).filter fun p => p ∣ discriminant (m * u) (n * v)) 32

private theorem freeProduct_nonneg (J m n d u v : ℕ) : 0 ≤ freeProduct J m n d u v :=
  scaleProduct_nonneg _ (by norm_num)

private theorem outside_charged {A J K : ℕ} (hJ : 3 ≤ J) {s t : Finset ℕ}
    (hs : s ∈ goodSeeds A J) (ht : t ∈ goodSeeds A J) {w z d p : ℕ}
    (hw : w ∈ eligible s (firstScale J)) (hz : z ∈ eligible t (firstScale J))
    (hd : d ∈ active J K s t w z) (hp : p ∈ smallPrimes (firstScale J))
    (hps : p ∉ s) (hpt : p ∉ t) (hc : p ∉ charged (seedPrimes A J) s t)
    (ha : p ∉ A.primesLE) (hx : p ∉ externalPrimes J (seed s) (seed t) w z) :
    p ∈ freePrimes J (seed s * w) (seed t * z) d := by
  classical
  obtain ⟨_, u, hu, v, hv, _⟩ := mem_filter.mp hd
  have hm := small_not_dvd hJ hs hw hu hp hps
  have hn := small_not_dvd hJ ht hz hv hp hpt
  refine mem_filter.mpr ⟨hp, fun h => hm (dvd_mul_of_dvd_left h _),
    fun h => hn (dvd_mul_of_dvd_left h _),
    fun h => hx (active_external hJ hs ht hw hz hd hp hps hpt h), ?_⟩
  rintro ⟨hφ, hψ⟩
  have hpr := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  rw [totient_large_prime (seed_pos hs) (mem_primeBand.mp (mem_filter.mp hw).1).1
    (eligible_data hJ hs hw hu).1, hpr.dvd_mul] at hφ
  rw [totient_large_prime (seed_pos ht) (mem_primeBand.mp (mem_filter.mp hz).1).1
    (eligible_data hJ ht hz hv).1, hpr.dvd_mul] at hψ
  rcases hφ with hφ | hφ
  · rcases hψ with hψ | hψ
    · exact hc (mem_filter.mpr ⟨mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr
        ⟨seed_totient_prime_le hs hpr hφ, hpr⟩, ha⟩, hφ, hψ⟩)
    · exact hx (mem_filter.mpr ⟨hp, Or.inr (Or.inl hψ)⟩)
  · exact hx (mem_filter.mpr ⟨hp, Or.inl hφ⟩)

private def correctionConstant (A : ℕ) :=
  scaleConstant ((heightExponent + 1) * 3) 2 * scaleProduct A.primesLE 2

private theorem correctionConstant_pos (A : ℕ) : 0 < correctionConstant A := by
  exact mul_pos (by unfold scaleConstant; positivity) (prod_pos fun _ _ => by positivity)

private theorem correction_group {A J K Y : ℕ} (hJ : 3 ≤ J) {s t : Finset ℕ}
    (hs : s ∈ goodSeeds A J) (ht : t ∈ goodSeeds A J) {w z d u v : ℕ}
    (hw : w ∈ eligible s (firstScale J)) (hz : z ∈ eligible t (firstScale J))
    (hu : u ∈ eligible s (secondScale J)) (hv : v ∈ eligible t (secondScale J))
    (hd : d ∈ active J K s t w z) (hc : compatible K (seed s * w * u) (seed t * z * v)) :
    correction Y (discriminant (seed s * w * u) (seed t * z * v)) ≤
      primeWeight (charged (seedPrimes A J) s t) * correctionConstant A *
        scaleProduct (externalPrimes J (seed s) (seed t) w z) 2 *
          freeProduct J (seed s * w) (seed t * z) d u v := by
  classical
  let D := discriminant (seed s * w * u) (seed t * z * v)
  let C := charged (seedPrimes A J) s t
  let E := externalPrimes J (seed s) (seed t) w z
  let P := (freePrimes J (seed s * w) (seed t * z) d).filter fun p => p ∣ D
  have hC (p) (hp : p ∈ C) := Nat.prime_of_mem_primesLE (mem_sdiff.mp (mem_filter.mp hp).1).1
  have hD : D ≠ 0 := by
    have hh := hc.1
    have hj := seed_pos hs
    have hi := seed_pos ht
    have hw' := (mem_primeBand.mp (mem_filter.mp hw).1).1.pos
    have hz' := (mem_primeBand.mp (mem_filter.mp hz).1).1.pos
    have hu' := (mem_primeBand.mp (mem_filter.mp hu).1).1.pos
    have hv' := (mem_primeBand.mp (mem_filter.mp hv).1).1.pos
    unfold D discriminant slope
    apply Nat.mul_ne_zero (by positivity)
    simp [sub_eq_zero, hh]
  have hH := disc_height (by omega : 2 ≤ J)
    (choice_height (mem_filter.mp hs).2.1 (mem_primeBand.mp (mem_filter.mp hw).1).2.2
      (mem_primeBand.mp (mem_filter.mp hu).1).2.2)
    (choice_height (mem_filter.mp ht).2.1 (mem_primeBand.mp (mem_filter.mp hz).1).2.2
      (mem_primeBand.mp (mem_filter.mp hv).1).2.2)
  have hsub : scaleProduct (D.primeFactors \ C) 2 ≤
      scaleConstant ((heightExponent + 1) * 3) 2 * scaleProduct (A.primesLE ∪ E ∪ P) 2 := by
    refine scaleProduct_parts hJ hD hH (by norm_num) hs ht sdiff_subset ?_
    intro p hp hpr hps hpt
    by_cases h : p ∈ A.primesLE ∪ E
    · exact mem_union_left _ h
    obtain ⟨ha, hx⟩ := not_or.mp (mt mem_union.mpr h)
    exact mem_union_right _ (mem_filter.mpr ⟨outside_charged hJ hs ht hw hz hd hpr hps hpt
      (mem_sdiff.mp hp).2 ha hx, Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hp).1⟩)
  have hcover : scaleProduct (A.primesLE ∪ E ∪ P) 2 ≤
      scaleProduct A.primesLE 2 * scaleProduct E 2 * scaleProduct P 32 := by
    refine (scaleProduct_cover (by norm_num) (Subset.refl (A.primesLE ∪ E ∪ P))).trans
      (mul_le_mul (scaleProduct_cover (by norm_num) (Subset.refl (A.primesLE ∪ E))) ?_
        (scaleProduct_nonneg _ (by norm_num))
        (mul_nonneg (scaleProduct_nonneg _ (by norm_num)) (scaleProduct_nonneg _ (by norm_num))))
    refine prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
    gcongr
    norm_num
  have hpc : 0 ≤ primeWeight C :=
    prod_nonneg fun p h => zero_le_one.trans (primeWeight_one (hC p h))
  have hprod := hsub.trans (mul_le_mul_of_nonneg_left hcover (by unfold scaleConstant; positivity))
  refine (correction_parts hD Y hC).trans ((mul_le_mul_of_nonneg_left hprod hpc).trans_eq ?_)
  unfold correctionConstant
  change primeWeight C * (_ * (_ * scaleProduct E 2 * scaleProduct P 32)) =
    primeWeight C * _ * scaleProduct E 2 * scaleProduct P 32
  ring

/-! ## Harmonic sums in restricted residue classes -/

private theorem fibre_mod_bound {A J : ℕ} (hJ : 3 ≤ J) {s : Finset ℕ}
    (hs : s ∈ goodSeeds A J) {w e d p : ℕ} (hw : w ∈ eligible s (firstScale J))
    (he : 0 < e) (hd : 0 < d) (hdu : d ^ 4 ≤ secondScale J)
    (hp : p ∈ smallPrimes (firstScale J)) (hpd : ¬p ∣ d) {S : Finset ℕ}
    (hS : S ⊆ fibre J s w e d) (h : ∀ u ∈ S, ∀ v ∈ S, u ≡ v [MOD p]) :
    (∑ u ∈ S, (u : ℝ)⁻¹) ≤ btConst / (d.totient * (p.totient : ℝ)) := by
  obtain ⟨h1, _, _, h2, h3⟩ := scale_bounds hJ
  have hpr := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hcop := (hpr.coprime_iff_not_dvd.mpr hpd).symm
  have hp4 : p ^ 4 ≤ secondScale J := by
    rw [show 4 = 2 * 2 by rfl, pow_mul]
    exact (Nat.pow_le_pow_left (mem_filter.mp hp).2 2).trans
      ((Nat.pow_le_pow_right (by omega : 0 < firstScale J) (by decide : 2 ≤ 256)).trans h3)
  have hsize : (d * p) ^ 2 ≤ secondScale J := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul, mul_pow, sq (secondScale J)]
    exact Nat.mul_le_mul hdu hp4
  rw [← Nat.cast_mul, ← Nat.totient_mul hcop]
  exact band_mod_bound (Nat.mul_pos hd hpr.pos) hsize (by omega)
    (hS.trans ((filter_subset _ _).trans (filter_subset _ _))) fun u hu v hv =>
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨fibre_congruent hJ hs hw he (hS hu) (hS hv), h u hu v hv⟩

open Classical in
private theorem restricted_sum {A J : ℕ} (hJ : 3 ≤ J) {s t : Finset ℕ}
    (hs : s ∈ goodSeeds A J) (ht : t ∈ goodSeeds A J) {w z e d p : ℕ}
    (hw : w ∈ eligible s (firstScale J)) (hz : z ∈ eligible t (firstScale J))
    (he : 0 < e) (hd : 0 < d) (hdu : d ^ 4 ≤ secondScale J)
    (hp : p ∈ smallPrimes (firstScale J)) (hpd : ¬p ∣ d)
    (R : ℕ → ℕ → Prop) (h : ∀ v, ∀ u ∈ fibre J s w e d, ∀ x ∈ fibre J s w e d,
      R u v → R x v → u ≡ x [MOD p]) :
    (∑ u ∈ fibre J s w e d, ∑ v ∈ fibre J t z e d,
      if R u v then (u : ℝ)⁻¹ * (v : ℝ)⁻¹ else 0) ≤
        btConst ^ 2 / p.totient / (d.totient : ℝ) ^ 2 := by
  classical
  have hb := btConst_pos
  rw [sum_comm]
  refine le_trans (b := ∑ v ∈ fibre J t z e d,
    btConst / (d.totient * (p.totient : ℝ)) * (v : ℝ)⁻¹) ?_ ?_
  · refine sum_le_sum fun v _ => ?_
    rw [← sum_filter, ← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact fibre_mod_bound hJ hs hw he hd hdu hp hpd (filter_subset _ _) fun u hu x hx =>
      h v u (mem_filter.mp hu).1 x (mem_filter.mp hx).1 (mem_filter.mp hu).2 (mem_filter.mp hx).2
  · rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (small_fibre hJ ht hz he hd hdu) (by positivity)).trans_eq
      (by ring)

private theorem slope_class {m p u x : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : ¬p ∣ m)
    (hu : u.Prime) (hx : x.Prime) (hmu : m < u) (hmx : m < x)
    (hsu : p ∣ slope (m * u)) (hsx : p ∣ slope (m * x)) : u ≡ x [MOD p] := by
  have h1 := slope_mul_mod hm hu hmu hsu
  have h2 := slope_mul_mod hm hx hmx hsx
  have hn : ¬p ∣ slope m := by
    intro h
    have hφ := (h1.dvd_iff dvd_rfl).mp (dvd_mul_of_dvd_left h _)
    exact hpm ((Nat.dvd_add_iff_left hφ).mpr h)
  exact Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hn).gcd_eq_one
    (h1.trans h2.symm)

private theorem totient_class {m p u x : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : ¬p ∣ m.totient)
    (hu : u.Prime) (hx : x.Prime) (hmu : m < u) (hmx : m < x)
    (h : (m * u).totient ≡ (m * x).totient [MOD p]) : u ≡ x [MOD p] := by
  rw [totient_large_prime hm hu hmu, totient_large_prime hm hx hmx] at h
  have h' :=
    (Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hpm).gcd_eq_one h).add_right 1
  rwa [Nat.sub_add_cancel hu.pos, Nat.sub_add_cancel hx.pos] at h'

private def badSlope (m p u _v : ℕ) : Prop := p ∣ slope (m * u)

private def badTotient (m n p u v : ℕ) : Prop :=
  ¬p ∣ m.totient ∧ (m * u).totient ≡ (n * v).totient [MOD p]

open Classical in
private theorem bad_sum {A J : ℕ} (hJ : 3 ≤ J) {s t : Finset ℕ}
    (hs : s ∈ goodSeeds A J) (ht : t ∈ goodSeeds A J) {w z e d p : ℕ}
    (hw : w ∈ eligible s (firstScale J)) (hz : z ∈ eligible t (firstScale J))
    (he : 0 < e) (hd : 0 < d) (hdu : d ^ 4 ≤ secondScale J)
    (hp : p ∈ smallPrimes (firstScale J)) (hpd : ¬p ∣ d) (hpm : ¬p ∣ seed s * w) :
    (∑ u ∈ fibre J s w e d, ∑ v ∈ fibre J t z e d,
      ((if badSlope (seed s * w) p u v then (u : ℝ)⁻¹ * (v : ℝ)⁻¹ else 0) +
      (if badTotient (seed s * w) (seed t * z) p u v then (u : ℝ)⁻¹ * (v : ℝ)⁻¹ else 0))) ≤
        2 * (btConst ^ 2 / p.totient / (d.totient : ℝ) ^ 2) := by
  have hm := Nat.mul_pos (seed_pos hs) (mem_primeBand.mp (mem_filter.mp hw).1).1.pos
  have hpr := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have ha (u) (hu : u ∈ fibre J s w e d) : u.Prime ∧ seed s * w < u :=
    ⟨(mem_primeBand.mp (mem_filter.mp (mem_filter.mp hu).1).1).1,
      (eligible_data hJ hs hw (mem_filter.mp hu).1).2.1⟩
  simp only [sum_add_distrib, two_mul]
  refine add_le_add (restricted_sum hJ hs ht hw hz he hd hdu hp hpd _ ?_)
    (restricted_sum hJ hs ht hw hz he hd hdu hp hpd _ ?_)
  · exact fun _ u hu x hx => slope_class hm hpr hpm (ha u hu).1 (ha x hx).1
      (ha u hu).2 (ha x hx).2
  · intro v u hu x hx h1 h2
    exact totient_class hm hpr h1.1 (ha u hu).1 (ha x hx).1 (ha u hu).2 (ha x hx).2
      (h1.2.trans h2.2.symm)

open Classical in
private def badMass (m n p u v : ℕ) :=
  (if badSlope m p u v then (u : ℝ)⁻¹ * (v : ℝ)⁻¹ else 0) +
  (if badTotient m n p u v then (u : ℝ)⁻¹ * (v : ℝ)⁻¹ else 0)

private theorem badMass_nonneg (m n p u v : ℕ) : 0 ≤ badMass m n p u v := by
  unfold badMass
  split_ifs <;> positivity

private theorem badMass_ge {m n p u v : ℕ} (h : badSlope m p u v ∨ badTotient m n p u v) :
    (u : ℝ)⁻¹ * (v : ℝ)⁻¹ ≤ badMass m n p u v := by
  unfold badMass
  rcases h with h | h
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (by split_ifs <;> positivity)
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_left (by split_ifs <;> positivity)

private theorem badMass_cover {J m n d p : ℕ} (hp : p ∈ freePrimes J m n d) (u v : ℕ) :
    (if p ∣ discriminant (m * u) (n * v) then (u : ℝ)⁻¹ * (v : ℝ)⁻¹ else 0) ≤
      badMass m n p u v + badMass n m p v u := by
  obtain ⟨hp, _, _, _, hn⟩ := mem_filter.mp hp
  have hpr := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  split_ifs with h
  · have hor : (badSlope m p u v ∨ badTotient m n p u v) ∨
        (badSlope n p v u ∨ badTotient n m p v u) := by
      rw [discriminant, hpr.dvd_mul, hpr.dvd_mul] at h
      rcases h with ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      have he : (n * v).totient ≡ (m * u).totient [MOD p] :=
        Nat.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr h)
      by_cases hm : p ∣ m.totient
      · exact Or.inr (Or.inr ⟨fun hh => hn ⟨hm, hh⟩, he⟩)
      · exact Or.inl (Or.inr ⟨hm, he.symm⟩)
    rcases hor with h | h
    · exact (badMass_ge h).trans (le_add_of_nonneg_right (badMass_nonneg _ _ _ _ _))
    · rw [mul_comm]
      exact (badMass_ge h).trans (le_add_of_nonneg_left (badMass_nonneg _ _ _ _ _))
  exact add_nonneg (badMass_nonneg _ _ _ _ _) (badMass_nonneg _ _ _ _ _)

private theorem free_prime_sum {A J : ℕ} (hJ : 3 ≤ J) {s t : Finset ℕ}
    (hs : s ∈ goodSeeds A J) (ht : t ∈ goodSeeds A J) {w z e d p : ℕ}
    (hw : w ∈ eligible s (firstScale J)) (hz : z ∈ eligible t (firstScale J))
    (he : 0 < e) (hd : 0 < d) (hdu : d ^ 4 ≤ secondScale J)
    (hp : p ∈ freePrimes J (seed s * w) (seed t * z) d) :
    (∑ u ∈ fibre J s w e d, ∑ v ∈ fibre J t z e d,
      if p ∣ discriminant (seed s * w * u) (seed t * z * v) then (u : ℝ)⁻¹ * (v : ℝ)⁻¹ else 0) ≤
      4 * btConst ^ 2 / p.totient / (d.totient : ℝ) ^ 2 := by
  refine (sum_le_sum fun u _ => sum_le_sum fun v _ => badMass_cover hp u v).trans ?_
  obtain ⟨hp, hm, hn, hpd, _⟩ := mem_filter.mp hp
  simp only [sum_add_distrib]
  conv_lhs => rhs; rw [sum_comm]
  exact (add_le_add (bad_sum hJ hs ht hw hz he hd hdu hp hpd hm)
    (bad_sum hJ ht hs hz hw he hd hdu hp hpd hn)).trans_eq (by ring)

private def freeConstant :=
  btConst ^ 2 + 32 * telescopeConst *
    (8 * btConst ^ 2 * ∑' n : ℕ, 1 / (n : ℝ) ^ ((3 : ℝ) / 2))

private theorem freeConstant_pos : 0 < freeConstant := by
  have ht : 0 ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ ((3 : ℝ) / 2) := tsum_nonneg fun _ => by positivity
  have hb := btConst_pos
  unfold freeConstant telescopeConst
  positivity

private theorem freeProduct_term (J m n d u v : ℕ) :
    (u : ℝ)⁻¹ * (v : ℝ)⁻¹ * freeProduct J m n d u v ≤
    (u : ℝ)⁻¹ * (v : ℝ)⁻¹ + 32 * telescopeConst *
      ∑ p ∈ freePrimes J m n d, (Real.sqrt p)⁻¹ *
        (if p ∣ discriminant (m * u) (n * v) then (u : ℝ)⁻¹ * (v : ℝ)⁻¹ else 0) := by
  unfold freeProduct
  refine (mul_le_mul_of_nonneg_left (scaleProduct_telescope ?_) (by positivity)).trans_eq ?_
  · intro p hp
    exact Nat.prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  rw [mul_add, mul_one, mul_left_comm, sum_filter, mul_sum]
  congr 2
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

private theorem freeProduct_sum {A J : ℕ} (hJ : 3 ≤ J) {s t : Finset ℕ}
    (hs : s ∈ goodSeeds A J) (ht : t ∈ goodSeeds A J) {w z e d : ℕ}
    (hw : w ∈ eligible s (firstScale J)) (hz : z ∈ eligible t (firstScale J))
    (he : 0 < e) (hd : 0 < d) (hdu : d ^ 4 ≤ secondScale J) :
    (∑ u ∈ fibre J s w e d, ∑ v ∈ fibre J t z e d,
      (u : ℝ)⁻¹ * (v : ℝ)⁻¹ * freeProduct J (seed s * w) (seed t * z) d u v) ≤
      freeConstant / (d.totient : ℝ) ^ 2 := by
  let S := fibre J s w e d
  let T := fibre J t z e d
  let P := freePrimes J (seed s * w) (seed t * z) d
  have hP (p) (hp : p ∈ P) := Nat.prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp hp).1).1
  have hb := btConst_pos
  refine (sum_le_sum fun u _ => sum_le_sum fun v _ => freeProduct_term _ _ _ _ u v).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  rw [freeConstant, add_div, mul_div_assoc]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by unfold telescopeConst; positivity))
  · rw [← sum_mul, ← div_pow, sq]
    exact mul_le_mul (small_fibre hJ hs hw he hd hdu) (small_fibre hJ ht hz he hd hdu)
      (sum_nonneg fun _ _ => by positivity) (by positivity)
  · refine le_trans ?_ (div_le_div_of_nonneg_right (prime_remainder_sum P hP) (by positivity))
    rw [sum_div]
    let a := fun u v p => if p ∣ discriminant (seed s * w * u) (seed t * z * v)
      then (u : ℝ)⁻¹ * (v : ℝ)⁻¹ else 0
    rw [show (∑ u ∈ S, ∑ v ∈ T, ∑ p ∈ P, (Real.sqrt p)⁻¹ * a u v p) =
        ∑ p ∈ P, (Real.sqrt p)⁻¹ * (∑ u ∈ S, ∑ v ∈ T, a u v p) by
      simp_rw [mul_sum]
      rw [sum_comm (s := P)]
      exact sum_congr rfl fun _ _ => sum_comm]
    refine sum_le_sum fun p hp => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (free_prime_sum hJ hs ht hw hz he hd hdu hp) (by positivity)

private theorem weight_group {A J K Y : ℕ} (hJ : 3 ≤ J) (hK : J ≤ K) {s t : Finset ℕ}
    (hs : s ∈ goodSeeds A J) (ht : t ∈ goodSeeds A J) {w z d u v : ℕ}
    (hw : w ∈ eligible s (firstScale J)) (hz : z ∈ eligible t (firstScale J))
    (hu : u ∈ eligible s (secondScale J)) (hv : v ∈ eligible t (secondScale J))
    (hd : d ∈ active J K s t w z) (hg : group K s t w z u v d) :
    weight K Y (seed s * w * u) (seed t * z * v) ≤
      correctionConstant A * seedPair (seedPrimes A J) s t * ((w : ℝ)⁻¹ * (z : ℝ)⁻¹) *
        scaleProduct (externalPrimes J (seed s) (seed t) w z) 2 * d *
        ((u : ℝ)⁻¹ * (v : ℝ)⁻¹ * freeProduct J (seed s * w) (seed t * z) d u v) := by
  rw [weight, ite_eq_left hg.1, seedPair_eq hs ht (fun _ h => seed_compat hJ hK hs ht hw hz hu hv
    hg.1 h)]
  refine (mul_le_mul_of_nonneg_left (correction_group hJ hs ht hw hz hu hv hd hg.1)
    (by positivity)).trans_eq ?_
  have he := hg.2
  unfold lineGcd at he
  rw [he]
  push_cast
  ring

private theorem groupCost_le (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ J : ℕ in atTop,
      ∀ K ≥ J, ∀ Y : ℕ, ∀ s ∈ goodSeeds A J, ∀ t ∈ goodSeeds A J,
      ∀ w ∈ eligible s (firstScale J), ∀ z ∈ eligible t (firstScale J),
        resultant (seed s * w) (seed t * z) ≠ 0 → ∀ d ∈ active J K s t w z,
        groupCost J K Y s t w z d ≤ C * seedPair (seedPrimes A J) s t *
          ((w : ℝ)⁻¹ * (z : ℝ)⁻¹) * scaleProduct (externalPrimes J (seed s) (seed t) w z) 2 *
          ((d : ℝ) / (d.totient : ℝ) ^ 2) := by
  classical
  refine ⟨correctionConstant A * freeConstant,
    mul_pos (correctionConstant_pos _) freeConstant_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with J hJ K hK Y s hs t ht w hw z hz _ d hd
  let e := seedGcd (seed s) (seed t)
  let S := fibre J s w e d
  let T := fibre J t z e d
  let c := correctionConstant A * seedPair (seedPrimes A J) s t * ((w : ℝ)⁻¹ * (z : ℝ)⁻¹) *
    scaleProduct (externalPrimes J (seed s) (seed t) w z) 2 * d
  have hc : 0 ≤ c := by
    have h1 := correctionConstant_pos A
    have h2 := seedPair_nonneg (seedPrimes A J) s t fun _ hp =>
      Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
    have h3 := scaleProduct_nonneg (externalPrimes J (seed s) (seed t) w z)
      (by norm_num : (0 : ℝ) ≤ 2)
    unfold c
    positivity
  have hd0 := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
  have hdu := (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp
    (mem_filter.mp hd).1).2) (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)) 4).trans
      (resultant_small hJ hs ht hw hz)
  let f := fun u v => if group K s t w z u v d then
    weight K Y (seed s * w * u) (seed t * z * v) else 0
  have hS : S ⊆ eligible s (secondScale J) := filter_subset _ _
  have hT : T ⊆ eligible t (secondScale J) := filter_subset _ _
  have hr : groupCost J K Y s t w z d = ∑ u ∈ S, ∑ v ∈ T, f u v := by
    unfold groupCost
    symm
    refine (sum_congr rfl fun u hu => sum_subset hT (f := f u) ?_).trans (sum_subset hS ?_)
    · intro v hv hn
      exact ite_eq_right (fun hg => hn (group_fibres hJ hs ht hw hz (hS hu) hv hg).2)
    · intro u hu hn
      exact sum_eq_zero fun v hv => ite_eq_right
        (fun hg => hn (group_fibres hJ hs ht hw hz hu hv hg).1)
  rw [hr]
  refine le_trans (b := c * ∑ u ∈ S, ∑ v ∈ T,
    (u : ℝ)⁻¹ * (v : ℝ)⁻¹ * freeProduct J (seed s * w) (seed t * z) d u v) ?_ ?_
  · simp only [mul_sum]
    refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
    unfold f
    split_ifs with hg
    · exact weight_group hJ hK hs ht hw hz (hS hu) (hT hv) hd hg
    · exact mul_nonneg hc (mul_nonneg (by positivity) (freeProduct_nonneg _ _ _ _ _ _))
  · refine (mul_le_mul_of_nonneg_left (freeProduct_sum hJ hs ht hw hz (seedGcd_pos hs ht)
      hd0 hdu) hc).trans_eq ?_
    unfold c
    ring

private theorem regular_inner (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ J : ℕ in atTop,
      ∀ K ≥ J, ∀ Y : ℕ, ∀ s ∈ goodSeeds A J, ∀ t ∈ goodSeeds A J,
      ∀ w ∈ eligible s (firstScale J), ∀ z ∈ eligible t (firstScale J),
        resultant (seed s * w) (seed t * z) ≠ 0 →
        innerCost J K Y s t w z ≤ C * seedPair (seedPrimes A J) s t *
          ((w : ℝ)⁻¹ * (z : ℝ)⁻¹ * penalty (firstScale J) (seed s) (seed t) w z) := by
  obtain ⟨C, hC, h⟩ := groupCost_le A
  obtain ⟨D, hD, h'⟩ := active_sum_le A
  have ht0 : 0 < telescopeConst := by unfold telescopeConst; positivity
  refine ⟨C * D * (1 + 32 * telescopeConst), by positivity, ?_⟩
  filter_upwards [h, h', eventually_ge_atTop 3] with J hgroup hsum hJ
  intro K hK Y s hs t ht w hw z hz hr
  let S := externalPrimes J (seed s) (seed t) w z
  let M := C * seedPair (seedPrimes A J) s t * ((w : ℝ)⁻¹ * (z : ℝ)⁻¹)
  have hs0 := seedPair_nonneg (seedPrimes A J) s t
    (fun _ hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)
  have hm : 0 ≤ M := by unfold M; positivity
  have hp : 0 ≤ scaleProduct S 2 := prod_nonneg fun _ _ => by positivity
  refine (innerCost_le_sum hJ hs ht hw hz hr).trans ((sum_le_sum
    (hgroup K hK Y s hs t ht w hw z hz hr)).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hsum K hK s hs t ht w hw z hz hr) (mul_nonneg hm hp)).trans ?_
  calc
    _ = M * D * (scaleProduct S 2 * scaleProduct S 8) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (penalty_product_bound J (seed s) (seed t) w z)
      (mul_nonneg hm hD.le)).trans_eq (by unfold M; ring)

private theorem innerCost_le (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ J : ℕ in atTop,
      ∀ K ≥ J, ∀ Y : ℕ, ∀ s ∈ goodSeeds A J, ∀ t ∈ goodSeeds A J,
      ∀ w ∈ eligible s (firstScale J), ∀ z ∈ eligible t (firstScale J),
        innerCost J K Y s t w z ≤ C * seedPair (seedPrimes A J) s t *
          ((w : ℝ)⁻¹ * (z : ℝ)⁻¹ * penalty (firstScale J) (seed s) (seed t) w z +
            if w = z then (w : ℝ)⁻¹ else 0) := by
  obtain ⟨C, hC, h⟩ := regular_inner A
  obtain ⟨D, hD, h'⟩ := diagonal_inner A
  refine ⟨C+D, by positivity, ?_⟩
  filter_upwards [h, h', eventually_ge_atTop 3] with J hreg hdiag hJ
  intro K hK Y s hs t ht w hw z hz
  have hp : 0 ≤ penalty (firstScale J) (seed s) (seed t) w z := by
    unfold penalty
    exact add_nonneg zero_le_one (sum_nonneg fun _ _ => by positivity)
  have hsp := seedPair_nonneg (seedPrimes A J) s t
    (fun _ h => Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1)
  by_cases hr : resultant (seed s * w) (seed t * z) = 0
  · obtain ⟨rfl, rfl⟩ := resultant_eq_seed hJ hs ht hw hz hr
    rw [ite_eq_left rfl]
    refine (hdiag K Y s hs w hw).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hsp)
      (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)
  · refine (hreg K hK Y s hs t ht w hw z hz hr).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) hsp)
      (le_add_of_nonneg_right (by split_ifs <;> positivity)) (by positivity) (by positivity)

private theorem extension_cost (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ J : ℕ in atTop,
      ∀ K ≥ J, ∀ Y : ℕ, ∀ s ∈ goodSeeds A J, ∀ t ∈ goodSeeds A J,
        (∑ a ∈ choices J s, ∑ b ∈ choices J t, weight K Y (cofactor s a) (cofactor t b)) ≤
          C * seedPair (seedPrimes A J) s t := by
  obtain ⟨C, hC, h⟩ := innerCost_le A
  have hb := bandConstant_pos
  have hbt := btConst_pos
  refine ⟨C * (bandConstant + btConst), by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 3] with J hJ h3
  intro K hK Y s hs t ht
  let X := firstScale J
  let S := eligible s X
  let T := eligible t X
  have hX : 1 < X := by have := (scale_bounds h3).1; unfold X; omega
  have hs' : S ⊆ primeBand X := filter_subset _ _
  have ht' : T ⊆ primeBand X := filter_subset _ _
  have hjX := (mem_filter.mp hs).2.1.trans (scale_bounds h3).2.2.1
  have hpen := penalty_sum_le (i := seed t) hX (seed_pos hs) hjX hs' ht'
  have hdiag : (∑ w ∈ S, ∑ z ∈ T, if w = z then (w : ℝ)⁻¹ else 0) ≤ btConst := by
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => by positivity)).trans
      (band_mass_upper hX))
    refine sum_le_sum fun w _ => ?_
    rw [sum_ite_eq]
    split_ifs <;> first | exact le_rfl | positivity
  have hn := mul_nonneg hC.le (seedPair_nonneg (seedPrimes A J) s t
    (fun _ hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1))
  calc
    _ = ∑ w ∈ S, ∑ z ∈ T, innerCost J K Y s t w z := by
      simp_rw [choices, sum_product, cofactor]
      exact sum_congr rfl fun w _ => sum_comm
    _ ≤ _ := by
      refine (sum_le_sum fun w hw => sum_le_sum fun z hz => hJ K hK Y s hs t ht w hw z hz).trans ?_
      simp_rw [← mul_sum, sum_add_distrib]
      exact (mul_le_mul_of_nonneg_left (add_le_add hpen hdiag) hn).trans_eq (by ring)

private theorem prime_extensions :
    ∃ A D : ℕ, 0 < D ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ F : ℕ → Finset ℕ → Finset ℕ,
      ∀ᶠ J : ℕ in atTop,
        ((seedPrimes A J).powerset : Set (Finset ℕ)).PairwiseDisjoint (F J) ∧
        family (seedPrimes A J) (F J) ⊆ Icc 1 (J ^ D) ∧
        (∀ s ∈ goodSeeds A J, c * (seed s : ℝ)⁻¹ ≤ ∑ k ∈ F J s, (k : ℝ)⁻¹) ∧
        ∀ K ≥ J, ∀ Y : ℕ, ∀ s ∈ (seedPrimes A J).powerset, ∀ t ∈ (seedPrimes A J).powerset,
          (∑ k ∈ F J s, ∑ l ∈ F J t, weight K Y k l) ≤ C * seedPair (seedPrimes A J) s t := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨A, hA⟩ := exists_nat_gt (8 * btConst / (log 2 / 2))
  have hA' : 8 * btConst / (A + 1 : ℝ) ≤ log 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hA
    linarith
  obtain ⟨C, hC, h⟩ := extension_cost A
  refine ⟨A, 16 + 128 * 256 + 128 * 256 * 64 * 256, by decide, (log 2 / 2) ^ 2, C,
    by positivity, hC, extensions A, ?_⟩
  filter_upwards [h, eventually_ge_atTop 3] with J hcost hJ
  refine ⟨extensions_disjoint hJ, extensions_bounded, fun _ hs => extensions_mass hJ hA' hs, ?_⟩
  intro K hK Y s _ t _
  have hn := mul_nonneg hC.le (seedPair_nonneg (seedPrimes A J) s t
    (fun _ hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1))
  have hi (r) (hr : r ∈ goodSeeds A J) : Set.InjOn (cofactor r) (choices J r : Set (ℕ × ℕ)) :=
    fun _ ha _ hb he => (cofactor_injective hJ hr hr ha hb he).2
  by_cases hs : s ∈ goodSeeds A J
  swap
  · simpa [extensions, hs] using hn
  by_cases ht : t ∈ goodSeeds A J
  swap
  · simpa [extensions, ht] using hn
  simp only [extensions, ite_eq_left hs, ite_eq_left ht, sum_image (hi s hs), sum_image (hi t ht)]
  exact hcost K hK Y s hs t ht

private theorem cofactor_blocks :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ (B : ℕ → Finset ℕ) (F : ℕ → Finset ℕ → Finset ℕ),
      ∀ᶠ N : ℕ in atTop, B N ⊆ (boundLevel N).primesLE ∧
        ((B N).powerset : Set (Finset ℕ)).PairwiseDisjoint (F N) ∧
        family (B N) (F N) ⊆ Icc 1 (cutoff N) ∧
        c * log N ≤ ∑ k ∈ family (B N) (F N), (k : ℝ)⁻¹ ∧
        ∀ s ∈ (B N).powerset, ∀ t ∈ (B N).powerset,
          (∑ k ∈ F N s, ∑ l ∈ F N t, weight (cutoff N) (boundLevel N) k l) ≤
            C * seedPair (B N) s t := by
  obtain ⟨A, D, hD, c, C, hc, hC, F, h⟩ := prime_extensions
  let e := (1 : ℝ) / (3072 * D)
  let J (N : ℕ) := ⌊(N : ℝ) ^ e⌋₊
  have he : 0 < e := by unfold e; positivity
  have ht : Tendsto J atTop atTop := by
    apply tendsto_atTop.2
    intro b
    have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ e) atTop atTop :=
      (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
    exact (hpow.eventually (eventually_ge_atTop (b : ℝ))).mono fun _ hh => Nat.le_floor hh
  have hA : 0 < seedMass A.primesLE := prod_pos fun p _ => by positivity
  refine ⟨c * e / (8 * seedMass A.primesLE), C, by positivity, hC, fun N => seedPrimes A (J N),
    fun N => F (J N), ?_⟩
  filter_upwards [ht.eventually h, ht.eventually (eventually_ge_atTop A),
    ht.eventually (eventually_ge_atTop 2), eventually_ge_atTop 1] with N hh hAJ hJ hN
  obtain ⟨hd, hs, hm, hp⟩ := hh
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 := zero_lt_one.trans_le hN1
  have hJY : J N ^ D ≤ boundLevel N := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    have ht' := pow_le_pow_left₀ (Nat.cast_nonneg (J N))
      (show (J N : ℝ) ≤ (N : ℝ) ^ e from Nat.floor_le (by positivity)) D
    have hde : e * D = (1 : ℝ) / 3072 := by unfold e; field_simp
    rw [← rpow_mul_natCast hN0.le, hde] at ht'
    exact ht'
  have hj : J N ≤ boundLevel N := (Nat.le_self_pow hD.ne' _).trans hJY
  have hyk : boundLevel N ≤ cutoff N := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  refine ⟨sdiff_subset.trans (Nat.primesLE_mono hj), hd,
    hs.trans (Icc_subset_Icc le_rfl (hJY.trans hyk)), ?_, hp _ (hj.trans hyk) _⟩
  rw [family, sum_biUnion hd]
  have hlog : e * log N ≤ log (J N + 1 : ℝ) := by
    rw [← log_rpow hN0]
    exact log_le_log (by positivity) (Nat.lt_floor_add_one _).le
  calc
    _ ≤ c * ∑ s ∈ goodSeeds A (J N), (seed s : ℝ)⁻¹ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left (hlog.trans (goodSeeds_mass hAJ hJ)) hc.le]
    _ ≤ ∑ s ∈ goodSeeds A (J N), ∑ k ∈ F (J N) s, (k : ℝ)⁻¹ := by
      rw [mul_sum]; exact sum_le_sum hm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sum_nonneg fun _ _ => by positivity)

private theorem weight_sum_le :
    ∃ (L : ℕ → Finset ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      L N ⊆ Icc 1 (cutoff N) ∧ c * log N ≤ ∑ k ∈ L N, (k : ℝ)⁻¹ ∧
      (∑ kl ∈ (L N ×ˢ L N).filter (fun kl => kl.1 ≠ kl.2),
        weight (cutoff N) (boundLevel N) kl.1 kl.2) ≤ C * log (boundLevel N + 1 : ℝ) ^ 2 := by
  obtain ⟨c, C, hc, hC, B, F, h⟩ := cofactor_blocks
  refine ⟨fun N => family (B N) (F N), c, 2 * 34 ^ 2 * C, hc, by positivity, ?_⟩
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 3072)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3072)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h, ht.eventually (eventually_ge_atTop 2)] with N hN h2
  obtain ⟨hB, hd, hs, hm, hp⟩ := hN
  have hY : 1 < boundLevel N := Nat.le_floor (by norm_num; exact h2)
  have hl : 1 ≤ log (boundLevel N + 1 : ℝ) := by
    conv_lhs => rw [← Real.log_exp 1]
    apply log_le_log (Real.exp_pos 1)
    have h3 : (2 : ℝ) ≤ boundLevel N := by exact_mod_cast hY
    linarith [Real.exp_one_lt_d9]
  exact ⟨hs, hm, sum_family_le hC hB hY hl hd hp⟩

/-! ## The collision bound and lower density -/

/-- The total number of off-diagonal solutions is `O(N)`. -/
private theorem sum_lineCount_le :
    ∃ (L : ℕ → Finset ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      L N ⊆ Icc 1 (cutoff N) ∧ c * log N ≤ ∑ k ∈ L N, (k : ℝ)⁻¹ ∧
      ((∑ kl ∈ (L N ×ˢ L N).filter (fun kl =>
        kl.1 ≠ kl.2), lineCount N (cutoff N) kl.1 kl.2 : ℕ) : ℝ) ≤ C * N := by
  obtain ⟨L, c, C, hc, hC, h⟩ := weight_sum_le
  refine ⟨L, c, 4 * C + 2, hc, by linarith, ?_⟩
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 3072)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3072)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h, ht.eventually (eventually_ge_atTop 2)] with N hsum hN
  obtain ⟨hL, hm, hsum⟩ := hsum
  refine ⟨hL, hm, ?_⟩
  let K := cutoff N
  let Y := boundLevel N
  have hY : 1 < Y := Nat.le_floor (by norm_num; exact hN)
  have hKY : Y ^ 384 ≤ K := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg Y)
      (show (Y : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3072) from Nat.floor_le (by positivity)) 384
    rw [← rpow_mul_natCast (Nat.cast_nonneg _)] at hh
    norm_num at hh
    exact hh
  have hK : 1 ≤ K := le_trans (Nat.one_le_pow _ _ (by omega)) hKY
  have h3 : K ^ 3 ≤ N := (Nat.pow_le_pow_right hK (by decide : 3 ≤ 8)).trans (cutoff_pow_le N)
  have h2 : K ^ 2 ≤ N := (Nat.pow_le_pow_right hK (by decide : 2 ≤ 3)).trans h3
  let S := (L N ×ˢ L N).filter fun kl => kl.1 ≠ kl.2
  have hcard : S.card * K ≤ N := by
    have hle : (L N).card ≤ K := (card_le_card hL).trans (by simp [K])
    have hh : S.card ≤ K * K := (card_filter_le _ _).trans (by
      rw [card_product]; exact Nat.mul_le_mul hle hle)
    exact (Nat.mul_le_mul_right K hh).trans (by simpa [pow_succ] using h3)
  have herr : (S.card : ℝ) * K ≤ N := by exact_mod_cast hcard
  have hlog : 0 < log (Y + 1 : ℝ) := log_pos (by exact_mod_cast (show 1 < Y + 1 by omega))
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ kl ∈ S, (4 * N * weight K Y kl.1 kl.2 / log (Y + 1 : ℝ) ^ 2 + 2 * K) := by
      refine sum_le_sum fun kl hkl => ?_
      obtain ⟨hm, hne⟩ := mem_filter.mp hkl
      exact lineCount_estimate (hL (mem_product.mp hm).1) (hL (mem_product.mp hm).2) hne hKY hY h2
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_div, ← mul_sum, sum_const, nsmul_eq_mul]
      have hmain : 4 * (N : ℝ) * (∑ kl ∈ S, weight K Y kl.1 kl.2) / log (Y + 1 : ℝ) ^ 2 ≤
          4 * N * C := by
        rw [div_le_iff₀ (by positivity), mul_assoc (4 * (N : ℝ))]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
      linarith

end

private theorem many_pairs_few_collisions :
    ∃ (L : ℕ → Finset ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let s := selectedPairs N (cutoff N) (L N)
      c * N ≤ s.card ∧ (((s ×ˢ s).filter fun x => kpValue x.1 = kpValue x.2).card : ℝ) ≤ C * N := by
  obtain ⟨L, c, C, hc, hC, h⟩ := sum_lineCount_le
  refine ⟨L, c / 6, C + 1, by positivity, by positivity, ?_⟩
  have hcard := card_selectedPairs_ge L hc (h.mono fun _ hh => ⟨hh.1, hh.2.1⟩)
  filter_upwards [h, hcard] with N hN h1
  refine ⟨h1, ?_⟩
  have h2 := (collisions_le_add N (cutoff N) (L N)).trans
    (Nat.add_le_add_left (card_offDiagonal_le_sum N (cutoff N) (L N)) N)
  refine (Nat.cast_le.mpr h2).trans ?_
  rw [Nat.cast_add]
  linarith only [hN.2.2]

/-- Every value of a pair lies in the set and below `2 N + 1`. -/
private theorem image_kpValue_subset (N K : ℕ) :
    ((kpPairs N K).image kpValue : Set ℕ) ⊆
      (Set.range fun n => n + Nat.totient n) ∩ Set.Iio (2 * N + 1) := by
  intro m hm
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, kpPairs, Finset.mem_filter] at hm
  obtain ⟨x, ⟨-, -, -, hxN⟩, rfl⟩ := hm
  refine ⟨⟨x.1 * x.2, rfl⟩, ?_⟩
  have := Nat.totient_le (x.1 * x.2)
  simp only [kpValue, Set.mem_Iio]
  omega

/-- Many values below `2 N + 1`. -/
private theorem eventually_card_values_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * N ≤ (((Set.range fun n => n + Nat.totient n) ∩ Set.Iio (2 * N + 1)).ncard : ℝ) := by
  obtain ⟨L, c, C, hc, hC, h⟩ := many_pairs_few_collisions
  refine ⟨c ^ 2 / C, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with N hh hN
  set s := selectedPairs N (cutoff N) (L N)
  obtain ⟨h1, h2⟩ := hh
  have hfin : ((Set.range fun n => n + Nat.totient n) ∩ Set.Iio (2 * N + 1)).Finite :=
    (Set.finite_Iio _).inter_of_right _
  have himg : ((s.image kpValue).card : ℝ) ≤
      (((Set.range fun n => n + Nat.totient n) ∩ Set.Iio (2 * N + 1)).ncard : ℝ) := by
    have hsub : s.image kpValue ⊆ (kpPairs N (cutoff N)).image kpValue :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    have := Set.ncard_le_ncard ((Finset.coe_subset.mpr hsub).trans
      (image_kpValue_subset N (cutoff N))) hfin
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  have hcs : ((s.card : ℝ)) ^ 2 ≤ ((s.image kpValue).card : ℝ) *
      (((s ×ˢ s).filter fun x => kpValue x.1 = kpValue x.2).card : ℝ) := by
    exact_mod_cast card_sq_le_card_image_mul_collisions s kpValue
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : (c * N) ^ 2 ≤ (s.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have himg0 : (0 : ℝ) ≤ (s.image kpValue).card := Nat.cast_nonneg _
  have key : (c * N) ^ 2 ≤ ((s.image kpValue).card : ℝ) * (C * N) :=
    hsq.trans (hcs.trans (mul_le_mul_of_nonneg_left h2 himg0))
  have h3 : (c ^ 2 * N) * N ≤ (((s.image kpValue).card : ℝ) * C) * N := by nlinarith [key]
  have h4 := le_of_mul_le_mul_right h3 hNpos
  have h5 : c ^ 2 / C * N ≤ (s.image kpValue).card := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    exact h4
  exact h5.trans himg

/-- From the values below `2 N + 1` to every cut-off `b`. -/
private theorem eventually_partialDensity_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
      c ≤ (Set.range fun n => n + Nat.totient n).partialDensity Set.univ b := by
  obtain ⟨c, hc, h⟩ := eventually_card_values_ge
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  refine ⟨c / 4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * N₀ + 4)] with b hb
  have hNge : N₀ ≤ (b - 1) / 2 := by omega
  have h2N : 2 * ((b - 1) / 2) + 1 ≤ b := by omega
  have h4N : b ≤ 4 * ((b - 1) / 2) := by omega
  have hsub : (Set.range fun n => n + Nat.totient n) ∩ Set.Iio (2 * ((b - 1) / 2) + 1) ⊆
      (Set.range fun n => n + Nat.totient n) ∩ Set.Iio b :=
    Set.inter_subset_inter_right _ (Set.Iio_subset_Iio h2N)
  have hfin : ((Set.range fun n => n + Nat.totient n) ∩ Set.Iio b).Finite :=
    (Set.finite_Iio _).inter_of_right _
  have hle : (((Set.range fun n => n + Nat.totient n) ∩
      Set.Iio (2 * ((b - 1) / 2) + 1)).ncard : ℝ) ≤
      (((Set.range fun n => n + Nat.totient n) ∩ Set.Iio b).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hbN : (b : ℝ) ≤ 4 * (((b - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h4N
  have h1 := hN₀ ((b - 1) / 2) hNge
  have h6 : c / 4 * b ≤ c * (((b - 1) / 2 : ℕ) : ℝ) := by nlinarith
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
  rw [le_div_iff₀ hb0]
  linarith

/-- **Erdős Problem 822.** The statement that the set $\{n + \varphi(n) : n \in \mathbb{N}\}$,
where $\varphi$ is Euler's totient function, has positive lower density in $\mathbb{N}$. -/
def conjecture : Prop :=
  0 < (Set.range fun n => n + Nat.totient n).lowerDensity

/--
**Erdős Problem 822.**
The statement that the set $\{n + \varphi(n) : n \in \mathbb{N}\}$, where $\varphi$ is Euler's
totient function, has positive lower density in $\mathbb{N}$.

erdosproblems.com/822 states: "This is true, and was proved by Gabdullin, Iudelevich, and Luca
[GIL24]." The paper is M. R. Gabdullin, V. V. Iudelevich and F. Luca, Numbers of the form k + f(k),
J. Number Theory 262 (2024), 58–85.

We prove `conjecture_holds` here, following the lower bound in M. R. Gabdullin, V. V. Iudelevich
and F. Luca, Numbers of the form k + f(k), J. Number Theory 262 (2024), 58–85, Theorem 1.4
(read in arXiv:2306.16035v1).

Source: T. F. Bloom, Erdős Problems, Problem #822, https://www.erdosproblems.com/822 (page last
edited 14 October 2025; status record: teorth/erdosproblems at commit
7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines 15473–15477, informal status
"proved", last update 2025-10-14); M. R. Gabdullin, V. V. Iudelevich and F. Luca, Numbers of the
form k + f(k), J. Number Theory 262 (2024), 58–85, https://doi.org/10.1016/j.jnt.2024.03.010.
-/
public theorem conjecture_holds : conjecture := by
  obtain ⟨c, hc, h⟩ := eventually_partialDensity_ge
  exact lowerDensity_pos_of_eventually_le hc h

end MathlibExt.NumberTheory.ErdosProblem822Wanted
