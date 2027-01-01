/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős problem 427
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.PrimesCongruentOne
import MathlibExt.NumberTheory.ErdosProblem6
import MathlibExt.NumberTheory.PrimeCounting.ResidueClass

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem427Wanted

/-- For every start index `n` and nonzero `d`, some nonempty run of consecutive primes `Nat.nth
Nat.Prime i`, `n ≤ i < n + k`, has sum divisible by `d` (zero-based indexing). -/
def primeSumDivisible : Prop :=
  ∀ n d : ℕ, d ≠ 0 → ∃ k : ℕ, k ≠ 0 ∧
    d ∣ ∑ i ∈ Finset.Ico n (n + k), i.nth Nat.Prime

open MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarsh

-- For `d > 0`, prime `r` and `n ≥ 1`, put `P = sievePrimeProduct K r`. Every prime in
-- `[d * P * n + r, d * P * n + K]` has offset `r ^ e`, hence is `1` modulo `d` if `r` is.
private theorem modEq_one_of_mem_window {d r K n q : ℕ} (hd : 0 < d) (hr : r.Prime)
    (hr1 : r ≡ 1 [MOD d]) (hn : 0 < n) (hq : q.Prime)
    (hlo : d * sievePrimeProduct K r * n + r ≤ q) (hhi : q ≤ d * sievePrimeProduct K r * n + K) :
    q ≡ 1 [MOD d] := by
  set g := d * sievePrimeProduct K r with hg
  have hgn : 0 < g * n :=
    Nat.mul_pos (Nat.mul_pos hd (Nat.pos_of_ne_zero (sievePrimeProduct_squarefree K r).ne_zero)) hn
  obtain ⟨y, rfl⟩ : ∃ y, q = g * n + y := ⟨q - g * n, by omega⟩
  have hy0 : y ≠ 0 := by have := hr.two_le; omega
  have hpow : y = r ^ y.primeFactorsList.length := by
    refine Nat.eq_prime_pow_of_unique_prime_dvd hy0 fun {p} hp hpy => ?_
    by_contra hpr
    have hpy' := Nat.le_of_dvd (Nat.pos_of_ne_zero hy0) hpy
    have hpP : p ∣ sievePrimeProduct K r := (prime_dvd_sievePrimeProduct K r p hp).mpr
      ⟨by omega, fun h => hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)⟩
    have hpg : p ∣ g * n := (hpP.mul_left d).mul_right n
    have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (dvd_add hpg hpy)
    omega
  have h0 : g * n ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_right d _).mul_right n)
  rw [hpow]
  simpa using h0.add (hr1.pow y.primeFactorsList.length)

-- The primes among the numbers `x + h`, `h ∈ H`, with `H ⊆ [a, b]`, all lie in `[x + a, x + b]`.
private theorem count_add_le_count {H : Finset ℕ} {x a b : ℕ} (hab : a ≤ b)
    (hH : ∀ h ∈ H, a ≤ h ∧ h ≤ b) :
    Nat.count Nat.Prime (x + a) + (H.filter fun h => (x + h).Prime).card ≤
      Nat.count Nat.Prime (x + b + 1) := by
  have hinj : Set.InjOn (fun h => h - a) (H.filter fun h => (x + h).Prime) := by
    intro u hu v hv huv
    have := (hH u (Finset.mem_filter.mp hu).1).1
    have := (hH v (Finset.mem_filter.mp hv).1).1
    simp only at huv
    omega
  have hsub : (H.filter fun h => (x + h).Prime).image (fun h => h - a) ⊆
      (Finset.range (b + 1 - a)).filter fun i => (x + a + i).Prime := by
    intro i hi
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hhH, hp⟩ := Finset.mem_filter.mp hh
    obtain ⟨h1, h2⟩ := hH h hhH
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rwa [show x + a + (h - a) = x + h by omega]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hcard
  rw [show x + b + 1 = x + a + (b + 1 - a) by omega, Nat.count_add Nat.Prime (x + a) (b + 1 - a),
    Nat.count_eq_card_filter_range (fun i => (x + a + i).Prime)]
  exact Nat.add_le_add_left hcard _

-- For `d > 0`, arbitrarily late runs of `m` consecutive primes are all `1` modulo `d`.
private theorem exists_consecutive_modEq_one (d m B : ℕ) (hd : 0 < d) :
    ∃ j, B < j ∧ ∀ i < m, Nat.nth Nat.Prime (j + i) ≡ 1 [MOD d] := by
  obtain ⟨K, hK⟩ := ErdosProblem6Wanted.Internal.exists_infinite_le_card_prime m
  obtain ⟨r, hr, hdr, hr1⟩ := Nat.exists_prime_gt_modEq_one d hd.ne'
  set k := K + 1 with hk
  set g := d * sievePrimeProduct (r ^ k) r with hg
  have hg0 : 0 < g := Nat.mul_pos hd (Nat.pos_of_ne_zero (sievePrimeProduct_squarefree _ _).ne_zero)
  have hrg : ¬ r ∣ g := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).mp h with h | h
    · exact absurd (Nat.le_of_dvd hd h) (by omega)
    · exact ((prime_dvd_sievePrimeProduct _ r r hr).mp h).2 dvd_rfl
  let H := (Finset.Icc 1 k).image (r ^ ·)
  have hcard : H.card = k := by
    rw [Finset.card_image_of_injective _ (Nat.pow_right_injective hr.two_le), Nat.card_Icc]
    omega
  have hmem : ∀ h ∈ H, r ≤ h ∧ h ≤ r ^ k := by
    intro h hh
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    exact ⟨by simpa using Nat.pow_le_pow_right hr.pos hj1, Nat.pow_le_pow_right hr.pos hjk⟩
  have hadm : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ h ∈ H, ¬ p ∣ g * n + h := by
    intro p hp
    by_cases hpr : p = r
    · refine ⟨1, fun h hh hdvd => hrg ?_⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hh
      have hrj : r ∣ r ^ j := dvd_pow_self r (by have := (Finset.mem_Icc.mp hj).1; omega)
      rw [hpr] at hdvd
      simpa using (Nat.dvd_add_left hrj).mp hdvd
    · refine ⟨0, fun h hh hdvd => hpr ?_⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hh
      rw [mul_zero, zero_add] at hdvd
      exact (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hdvd)
  have hinf := hK hg0 (by omega) (fun h hh => hr.pos.trans_le (hmem h hh).1) hadm
  obtain ⟨n, hn, hnB⟩ := hinf.exists_gt (Nat.nth Nat.Prime B)
  have hn0 : 0 < n := by omega
  have hgn : n ≤ g * n := Nat.le_mul_of_pos_left n hg0
  have hcount := count_add_le_count (x := g * n) (le_self_pow hr.one_lt.le (by omega)) hmem
  have hm : m ≤ (H.filter fun h => (g * n + h).Prime).card := hn
  refine ⟨Nat.count Nat.Prime (g * n + r),
    (Nat.lt_nth_iff_count_lt (p := Nat.Prime) Nat.infinite_setOfPred_prime).mpr (by omega),
    fun i hi => ?_⟩
  have hlo : g * n + r ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime (g * n + r) + i) :=
    (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp (Nat.le_add_right _ _)
  have hhi : Nat.nth Nat.Prime (Nat.count Nat.Prime (g * n + r) + i) < g * n + r ^ k + 1 :=
    Nat.nth_lt_of_lt_count (by omega)
  exact modEq_one_of_mem_window hd hr hr1 hn0 (Nat.prime_nth_prime _) hlo (by rw [← hg]; omega)

/--
Resolved true: Positive. For a fixed starting index n and modulus d, Shiu gives a run of d
consecutive primes all congruent to 1 mod d after index n. The partial sums across that run take
every residue mod d, so some k>0 has d dividing p_{n+1}+...+p_{n+k} (Pilatte's argument, as
recorded). The Lean target uses zero-based Nat.nth, so its sum over [n, n+k) is the source's
p_{n+1}+...+p_{n+k}. k≠0 excludes the empty sum and d≠0 excludes the degenerate modulus. The
upstream Lean proof is only conditional on Shiu, but Shiu's theorem is peer-reviewed. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
Source: Erdos Problems #427, https://www.erdosproblems.com/427; D. K. L. Shiu, Strings of
congruent primes, J. London Math. Soc. (2) 61 (2000), no. 2, 359-373,
https://doi.org/10.1112/S0024610799007863. Moved from
`OpenConjectures/NumberTheory/ErdosProblem427`.
-/
public theorem primeSumDivisible_holds : primeSumDivisible := by
  intro n d hd
  obtain ⟨j, hj, hcong⟩ := exists_consecutive_modEq_one d d n (Nat.pos_of_ne_zero hd)
  set A := ∑ i ∈ Finset.Ico n j, Nat.nth Nat.Prime i with hA
  have hS : ∀ t ≤ d, (∑ i ∈ Finset.range t, Nat.nth Nat.Prime (j + i)) ≡ t [MOD d] := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Finset.sum_range_succ]
      exact (ih (by omega)).add (hcong t (by omega))
  have hmod := Nat.mod_lt A (Nat.pos_of_ne_zero hd)
  refine ⟨(j - n) + (d - A % d), by omega, ?_⟩
  rw [← Finset.sum_Ico_consecutive _ hj.le (by omega : j ≤ n + ((j - n) + (d - A % d))),
    Finset.sum_Ico_eq_sum_range (fun i => Nat.nth Nat.Prime i) j,
    show n + ((j - n) + (d - A % d)) - j = d - A % d by omega, ← hA]
  have hzero : A + (d - A % d) ≡ 0 [MOD d] := by
    refine Nat.modEq_zero_iff_dvd.mpr ⟨A / d + 1, ?_⟩
    have := Nat.div_add_mod A d
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact Nat.modEq_zero_iff_dvd.mp (((hS _ (Nat.sub_le _ _)).add_left A).trans hzero)

end MathlibExt.NumberTheory.ErdosProblem427Wanted
