/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/936.lean`, `FormalConjectures/ErdosProblems/977.lean`,
and `FormalConjectures/ErdosProblems/364.lean` (google-deepmind/formal-conjectures,
commit 052e41081fc7cd924311c33dbde51b56b2d6dd40), for the problem statements of
Erdős #936 (the four powerful-value families), #977 (the factorial variant), and
#364 (consecutive powerful triples):
Copyright 2025, 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.NumberTheory.AbcConjecture
public import MathlibExt.NumberTheory.KFull
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.NumberTheory.Primorial
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Tactic

/-!
# Powerful values of 2^n ± 1, n! ± 1, and consecutive powerful triples from the abc conjecture

We prove that under the abc conjecture of Masser and Oesterlé, the sets of `n` for which
`2^n + 1`, `2^n - 1`, `n! + 1`, or `n! - 1` is powerful (2-full) are all finite
(Erdős #936). We also prove that the largest prime factor of `n! + 1` grows super-linearly
(Erdős #977, factorial variant), and that there are only finitely many `n` for which `n`,
`n + 1`, and `n + 2` are all powerful (Erdős #364, conditional finiteness).

The powerful-number predicate is `Nat.IsKFull 2` from `MathlibExt.NumberTheory.KFull`,
which excludes `0` and includes `1`. The abc conjecture is taken as a hypothesis
`MetaMathlibExt.AbcConjecture` from the shared bridge `MathlibExt.NumberTheory.AbcConjecture`;
nothing here proves the conjecture.

## References

* T. F. Bloom, Erdős Problems, Problem #936, https://www.erdosproblems.com/936.
* T. F. Bloom, Erdős Problems, Problem #977, https://www.erdosproblems.com/977.
* T. F. Bloom, Erdős Problems, Problem #364, https://www.erdosproblems.com/364.
* [M. Ram Murty and Siman Wong, *The ABC conjecture and prime divisors of the Lucas and
  Lehmer sequences* (Number Theory for the Millennium III, 2002, pp. 43–54)][murty2002abc]:
  credited in Formal Conjectures `erdos_977.variants.factorial_of_abc` for the conditional
  implication from abc.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosPowerfulFromAbc

open Filter Nat UniqueFactorizationMonoid MetaMathlibExt

/-- The radical of `n!` is at most `4^n`. -/
theorem radical_factorial_le (n : ℕ) : radical n.factorial ≤ 4 ^ n := by
  refine le_trans (le_of_eq ?_) (primorial_le_four_pow n)
  rw [Nat.radical_eq_prod_primeFactors, primorial]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  rw [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => ⟨(Nat.Prime.dvd_factorial h.1).mp h.2.1, h.1⟩,
    fun h => ⟨h.2, (Nat.Prime.dvd_factorial h.2).mpr h.1, Nat.factorial_ne_zero _⟩⟩

/-- For a powerful positive `n`, `radical n ^ 2 ≤ n`. Here `Nat.IsKFull 2 n` supplies
`n ≠ 0`, so `0` is excluded and `1` is included. -/
theorem radical_sq_le {n : ℕ} (hp : Nat.IsKFull 2 n) : radical n ^ 2 ≤ n := by
  have hn : n ≠ 0 := hp.1
  rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow]
  refine le_trans ?_ (Nat.prod_primeFactors_pow_factorization hn).symm.le
  apply Finset.prod_le_prod
  intro p h
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors h
  have hp_dvd : p ∣ n := (Nat.mem_primeFactors.mp h).2.1
  exact Nat.pow_le_pow_right (Nat.pos_of_mem_primeFactors h)
    ((hp_prime.pow_dvd_iff_le_factorization hn).mp (hp.2 p hp_prime hp_dvd))

/-- Under the abc conjecture, there is a constant `C` such that for any two positive
integers `x`, `y` differing by 1 with `y` powerful, `x ≤ C * (radical x)^4`. -/
theorem neighbor_bound (h_abc : MetaMathlibExt.AbcConjecture) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℕ, 0 < x → 0 < y → (x + 1 = y ∨ y + 1 = x) →
      Nat.IsKFull 2 y → (x : ℝ) ≤ C * ((radical x : ℕ) : ℝ) ^ 4 := by
  obtain ⟨K, hK0, hK⟩ := h_abc.nat (1/3) (by norm_num)
  refine ⟨|K| ^ 3, by positivity, ?_⟩
  intro x y hx hy hxy hp
  let c := max x y
  have hc : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by unfold c; omega)
  have prod : min x y * 1 * c = x * y := by
    rw [mul_one]
    exact min_mul_max x y
  have h := hK (min x y) 1 c (by omega) one_pos (Nat.coprime_one_right _)
    (by unfold c; omega)
  rw [prod] at h
  let R : ℝ := (radical (x * y) : ℕ)
  have hR : 0 ≤ R := by unfold R; positivity
  have h' : (c : ℝ) ≤ |K| * R ^ (1 + 1/3 : ℝ) :=
    h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hpow : (R ^ (1 + 1/3 : ℝ)) ^ 3 = R ^ 4 := by
    rw [← Real.rpow_mul_natCast hR, show (1 + 1/3 : ℝ) * ↑(3 : ℕ) = ↑(4 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hr : R ≤ ((radical x : ℕ) : ℝ) * ((radical y : ℕ) : ℝ) := by
    unfold R
    exact_mod_cast Nat.le_of_dvd (mul_pos (Nat.radical_pos x) (Nat.radical_pos y)) radical_mul_dvd
  have hyc : ((radical y : ℕ) : ℝ) ^ 2 ≤ c := by
    have hsq : radical y ^ 2 ≤ y := radical_sq_le hp
    exact_mod_cast hsq.trans (le_max_right x y)
  have bound : (c : ℝ) ≤ |K| ^ 3 * ((radical x : ℕ) : ℝ) ^ 4 := by
    apply le_of_mul_le_mul_right _ (show 0 < (c : ℝ) ^ 2 by positivity)
    calc
      (c : ℝ) * c ^ 2 = (c : ℝ) ^ 3 := by ring
      _ ≤ (|K| * R ^ (1 + 1/3 : ℝ)) ^ 3 := by gcongr
      _ = |K| ^ 3 * R ^ 4 := by rw [mul_pow, hpow]
      _ ≤ |K| ^ 3 * (((radical x : ℕ) : ℝ) * ((radical y : ℕ) : ℝ)) ^ 4 := by gcongr
      _ = |K| ^ 3 * ((radical x : ℕ) : ℝ) ^ 4 * (((radical y : ℕ) : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  exact le_trans (by exact_mod_cast le_max_left x y) bound

private theorem both {f : ℕ → ℕ} (h_abc : MetaMathlibExt.AbcConjecture)
    (large : ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop, C * ((radical (f n) : ℕ) : ℝ) ^ 4 < f n) :
    (∀ᶠ n in atTop, ¬ Nat.IsKFull 2 (f n + 1)) ∧ (∀ᶠ n in atTop, ¬ Nat.IsKFull 2 (f n - 1)) := by
  obtain ⟨C, hC, bound⟩ := neighbor_bound h_abc
  have h : ∀ᶠ n in atTop, ¬ Nat.IsKFull 2 (f n + 1) ∧ ¬ Nat.IsKFull 2 (f n - 1) := by
    filter_upwards [large C hC, large 1 zero_le_one] with n hn hn'
    have hpos : (1 : ℝ) ≤ radical (f n) := by exact_mod_cast Nat.radical_pos _
    have hx : 1 < f n := by
      rw [one_mul] at hn'
      exact_mod_cast lt_of_le_of_lt (one_le_pow₀ hpos) hn'
    exact ⟨fun hp => hn.not_ge (bound _ _ (by omega) (by omega) (.inl rfl) hp),
      fun hp => hn.not_ge (bound _ _ (by omega) (by omega) (.inr (by omega)) hp)⟩
  exact eventually_and.mp h

private theorem powers (h_abc : MetaMathlibExt.AbcConjecture) :
    (∀ᶠ n in atTop, ¬ Nat.IsKFull 2 (2 ^ n + 1)) ∧
      (∀ᶠ n in atTop, ¬ Nat.IsKFull 2 (2 ^ n - 1)) := by
  refine both (f := fun n => 2 ^ n) h_abc ?_
  intro C hC
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).eventually
    (eventually_gt_atTop (C * ((radical (2 : ℕ) : ℕ) : ℝ) ^ 4)), eventually_gt_atTop 0] with n h hn
  simpa only [radical_pow _ hn.ne', Nat.cast_pow, Nat.cast_ofNat] using h

private theorem factorials (h_abc : MetaMathlibExt.AbcConjecture) :
    (∀ᶠ n in atTop, ¬ Nat.IsKFull 2 (Nat.factorial n + 1)) ∧
      (∀ᶠ n in atTop, ¬ Nat.IsKFull 2 (Nat.factorial n - 1)) := by
  refine both (f := Nat.factorial) h_abc ?_
  intro C hC
  have lim := (FloorSemiring.tendsto_pow_div_factorial_atTop ((4 : ℝ) ^ 4)).const_mul C
  filter_upwards [lim.eventually_lt_const (show C * 0 < 1 by simp)] with n h
  rw [← mul_div_assoc, div_lt_one (by exact_mod_cast Nat.factorial_pos n)] at h
  refine lt_of_le_of_lt ?_ h
  rw [← pow_mul, mul_comm 4 n, pow_mul]
  have hr : ((radical n.factorial : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast radical_factorial_le n
  gcongr

/-- If `f n` is eventually not powerful, then `{n | Nat.IsKFull 2 (f n)}` is finite. -/
theorem finite_of_eventually_not_powerful {f : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, ¬ Nat.IsKFull 2 (f n)) : {n : ℕ | Nat.IsKFull 2 (f n)}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact (Set.finite_Iio N).subset fun n hn => lt_of_not_ge fun hle => hN n hle hn

/-- **Erdős Problem #936** (first variant): under the abc conjecture, only finitely many
`n` have `2^n + 1` powerful (2-full). The set uses `Nat.IsKFull 2`, which excludes `0`
and includes `1`.

Source: T. F. Bloom, Erdős Problems, Problem #936, https://www.erdosproblems.com/936
(states the problem); the conditional proof from the abc conjecture is derived here. -/
theorem erdos_936_two_pow_add_one (h_abc : MetaMathlibExt.AbcConjecture) :
    {n : ℕ | Nat.IsKFull 2 (2 ^ n + 1)}.Finite :=
  finite_of_eventually_not_powerful (powers h_abc).1

/-- **Erdős Problem #936** (second variant): under the abc conjecture, only finitely many
`n` have `2^n - 1` powerful (2-full). Because `Nat.IsKFull 2` excludes `0`, the value
`n = 0` (where `2^0 - 1 = 0`) is not counted.

Source: T. F. Bloom, Erdős Problems, Problem #936, https://www.erdosproblems.com/936
(states the problem); the conditional proof from the abc conjecture is derived here. -/
theorem erdos_936_two_pow_sub_one (h_abc : MetaMathlibExt.AbcConjecture) :
    {n : ℕ | Nat.IsKFull 2 (2 ^ n - 1)}.Finite :=
  finite_of_eventually_not_powerful (powers h_abc).2

/-- **Erdős Problem #936** (third variant): under the abc conjecture, only finitely many
`n` have `n! + 1` powerful (2-full).

Source: T. F. Bloom, Erdős Problems, Problem #936, https://www.erdosproblems.com/936
(states the problem); the conditional proof from the abc conjecture is derived here. -/
theorem erdos_936_factorial_add_one (h_abc : MetaMathlibExt.AbcConjecture) :
    {n : ℕ | Nat.IsKFull 2 (n.factorial + 1)}.Finite :=
  finite_of_eventually_not_powerful (factorials h_abc).1

/-- **Erdős Problem #936** (fourth variant): under the abc conjecture, only finitely many
`n` have `n! - 1` powerful (2-full). Because `Nat.IsKFull 2` excludes `0`, the values
`n = 0` and `n = 1` (where `n! - 1 = 0`) are not counted.

Source: T. F. Bloom, Erdős Problems, Problem #936, https://www.erdosproblems.com/936
(states the problem); the conditional proof from the abc conjecture is derived here. -/
theorem erdos_936_factorial_sub_one (h_abc : MetaMathlibExt.AbcConjecture) :
    {n : ℕ | Nat.IsKFull 2 (n.factorial - 1)}.Finite :=
  finite_of_eventually_not_powerful (factorials h_abc).2

/-- If all prime factors of `n` are at most `b`, then `radical n ≤ 4^b`. -/
theorem radical_le_exp_of_smooth {n b : ℕ} (h : n.maxPrimeFac ≤ b) :
    radical n ≤ 4 ^ b := by
  refine le_trans (Nat.le_of_dvd (primorial_pos b) ?_) (primorial_le_four_pow b)
  rw [Nat.radical_eq_prod_primeFactors, primorial]
  refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
  intro p hp
  obtain ⟨pp, dvd, hn⟩ := Nat.mem_primeFactors.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Nat.le_maxPrimeFac hn pp dvd).trans h)), pp⟩

/-- **Erdős Problem #977** (factorial variant): under the abc conjecture, the largest prime
factor of `n! + 1` grows super-linearly: `(maxPrimeFac (n! + 1) : ℝ) / n → ∞` as `n → ∞`.

This is the factorial variant of Problem #977; the main question on the Erdős Problems
site asks about `2^n - 1` instead. The conclusion here is a conditional divergence
(under the abc conjecture), not an unconditional result.

Source: T. F. Bloom, Erdős Problems, Problem #977, https://www.erdosproblems.com/977
(states the problem) and Formal Conjectures `erdos_977.variants.factorial_of_abc` at the
pinned commit 052e41081fc7cd924311c33dbde51b56b2d6dd40 (states this conditional variant);
the implication from abc is due to Murty and Wong, as credited there
[M. Ram Murty and Siman Wong, *The ABC conjecture and prime divisors of the Lucas and
Lehmer sequences* (Theorem 5, p. 4)](https://mrammurty-ai.github.io/murty-wong.pdf#page=4);
the Lean proof here is derived independently. -/
theorem erdos_977_max_prime_fac_factorial_add_one (h_abc : MetaMathlibExt.AbcConjecture) :
    Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n) atTop atTop := by
  obtain ⟨K, hK0, hK⟩ := h_abc.nat 1 one_pos
  refine tendsto_atTop.2 fun t => ?_
  obtain ⟨b, hb⟩ := exists_nat_ge t
  let B : ℝ := (4 * 4 ^ b) ^ 2
  have lim := (FloorSemiring.tendsto_pow_div_factorial_atTop B).const_mul |K|
  filter_upwards [lim.eventually_lt_const (show |K| * 0 < 1 by simp), eventually_gt_atTop 0]
    with n hn hn0
  rw [← mul_div_assoc, div_lt_one (by exact_mod_cast Nat.factorial_pos n)] at hn
  refine hb.trans ((le_div_iff₀ (by exact_mod_cast hn0 : (0 : ℝ) < n)).mpr ?_)
  suffices b * n ≤ (n.factorial + 1).maxPrimeFac by exact_mod_cast this
  by_contra! small
  have rad : radical (n.factorial * (n.factorial + 1)) ≤ 4 ^ n * 4 ^ (b * n) :=
    (Nat.le_of_dvd (mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) radical_mul_dvd).trans
      (Nat.mul_le_mul (radical_factorial_le n) (radical_le_exp_of_smooth small.le))
  have abc := hK n.factorial 1 (n.factorial + 1) (Nat.factorial_pos _) one_pos
    (Nat.coprime_one_right _) rfl
  rw [mul_one, show (1 : ℝ) + 1 = ↑(2 : ℕ) by norm_num, Real.rpow_natCast] at abc
  have upper : ((radical (n.factorial * (n.factorial + 1)) : ℕ) : ℝ) ≤ (4 * 4 ^ b : ℝ) ^ n := by
    rw [mul_pow, ← pow_mul]
    exact_mod_cast rad
  apply hn.not_ge
  calc
    (n.factorial : ℝ) ≤ ((n.factorial + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    _ ≤ _ := abc
    _ ≤ |K| * ((4 * 4 ^ b : ℝ) ^ n) ^ 2 := by gcongr; exact le_abs_self _
    _ = |K| * B ^ n := by unfold B; rw [← pow_mul, mul_comm n, pow_mul]

/-- `2` is not powerful (2-full). -/
theorem not_powerful_two : ¬ Nat.IsKFull 2 2 := by
  intro h
  have h4 : 2 ^ 2 ∣ 2 := h.2 2 Nat.prime_two (dvd_refl 2)
  norm_num at h4

/-- The abc conjecture gives a linear radical bound with a small power of the sum
for triples of the form `a + 1 = c`. -/
private theorem abc_one_gap (habc : MetaMathlibExt.AbcConjecture) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a c : ℕ, 0 < a → a + 1 = c →
      (c : ℝ) ≤ K * (radical (a * c) : ℕ) * (c : ℝ) ^ δ := by
  obtain ⟨K, hK0, hK⟩ := habc.nat (δ / 2) (by positivity)
  refine ⟨max 1 K, le_max_left _ _, ?_⟩
  intro a c ha hsum
  have hc : 0 < c := by omega
  have h := hK a 1 c ha one_pos (Nat.coprime_one_right _) hsum
  rw [mul_one] at h
  have hR : (0 : ℝ) < (radical (a * c) : ℕ) := by exact_mod_cast Nat.radical_pos _
  have hrad : ((radical (a * c) : ℕ) : ℝ) ≤ (c : ℝ) ^ 2 := by
    exact_mod_cast (Nat.radical_le_self_iff.mpr (mul_ne_zero ha.ne' hc.ne')).trans
      (show a * c ≤ c ^ 2 by rw [pow_two]; gcongr; omega)
  have hexp : ((c : ℝ) ^ 2) ^ (δ / 2) = (c : ℝ) ^ δ := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
    ring_nf
  calc
    (c : ℝ) ≤ K * ((radical (a * c) : ℕ) : ℝ) ^ (1 + δ / 2) := h
    _ ≤ max 1 K * ((radical (a * c) : ℕ) : ℝ) ^ (1 + δ / 2) := by
      gcongr
      exact le_max_right _ _
    _ = max 1 K * (radical (a * c) : ℕ) *
        ((radical (a * c) : ℕ) : ℝ) ^ (δ / 2) := by
      rw [Real.rpow_add hR, Real.rpow_one, mul_assoc]
    _ ≤ max 1 K * (radical (a * c) : ℕ) * (c : ℝ) ^ δ := by
      rw [← hexp]
      gcongr

/-- **Erdős Problem #364** (conditional finiteness): under the abc conjecture, only finitely
many `n` have `n`, `n + 1`, and `n + 2` all powerful (2-full). The indexing `n, n+1, n+2`
avoids a truncated-subtraction case at centre zero.

This proves conditional finiteness of the set; it does not prove nonexistence of such
triples. Erdős's stronger gap conjecture (recorded on Erdős Problems #364 and in Formal
Conjectures as `erdos_364.variants.strong`) is a different statement: for some fixed
`c > 0` and every `k`, the `k`-th positive powerful number `n_k` satisfies
`n_{k+2} - n_k > n_k^c` (upstream `WantedExt` declaration
`MathlibExt.NumberTheory.ErdosProblem364StrongWanted.powerful_second_successor_gap_lower_bound`).
Adjacent gaps do not grow without bound: `MathlibExt/NumberTheory/WalkerPowerfulPairs.lean`
proves infinitely many consecutive powerful pairs at gap 1 (Walker's theorem).

The proof uses `a = n(n+2)`, `b = 1`, `c = (n+1)^2` with `a + b = c` and
`rad(a*c)^2 ≤ n(n+1)(n+2) ≤ (n+2)^3` by powerfulness. The abc bound with `δ = 1/8` gives
`(n+1)^2 ≤ K·rad(a*c)·(n+1)^(1/4)`; raising to the fourth power and using
`rad(a*c)^4 ≤ (2(n+1))^6` yields `n+1 ≤ 64·K^4`.

Source: T. F. Bloom, Erdős Problems, Problem #364, https://www.erdosproblems.com/364
(states the problem); the conditional proof from the abc conjecture is derived here. -/
theorem erdos_364_consecutive_powerful (habc : MetaMathlibExt.AbcConjecture) :
    {n : ℕ | Nat.IsKFull 2 n ∧ Nat.IsKFull 2 (n + 1) ∧ Nat.IsKFull 2 (n + 2)}.Finite := by
  obtain ⟨K, hK, hgap⟩ := abc_one_gap habc (by norm_num : (0 : ℝ) < 1 / 8)
  have hK0 : 0 < K := by linarith
  obtain ⟨M, hM⟩ := exists_nat_ge (64 * K ^ 4)
  refine (Set.finite_Iio (M + 1)).subset ?_
  intro n hn
  rw [Set.mem_ofPred_eq] at hn
  obtain ⟨hn0, hn1, hn2⟩ := hn
  rw [Set.mem_Iio]
  have hn1' : 1 ≤ n := by
    by_contra! hlt
    have hnz : n = 0 := by omega
    subst n
    exact not_powerful_two hn2
  set a := n * (n + 2) with ha_def
  set c := (n + 1) ^ 2 with hc_def
  have ha_pos : 0 < a := by rw [ha_def]; positivity
  have hsum : a + 1 = c := by rw [ha_def, hc_def]; ring
  have h := hgap a c ha_pos hsum
  have hx_pos : 0 < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
  have hc_real : (c : ℝ) = ((n + 1 : ℕ) : ℝ) ^ 2 := by simp [hc_def]
  have hpow : ((c : ℕ) : ℝ) ^ (1 / 8 : ℝ) = ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hc_real, ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 2, Nat.cast_ofNat,
      ← Real.rpow_mul (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)) (2 : ℝ) (1 / 8 : ℝ),
      show (2 : ℝ) * (1 / 8 : ℝ) = (1 / 4 : ℝ) by ring]
  rw [hpow, hc_real] at h
  have hmain : ((n + 1 : ℕ) : ℝ) ^ 2 ≤
      K * ((radical (a * c) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    exact h
  have hpow4 (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
    rw [← Real.rpow_mul_natCast hx, show (1 / 4 : ℝ) * ↑(4 : ℕ) = 1 by norm_num, Real.rpow_one]
  have h8 : ((n + 1 : ℕ) : ℝ) ^ 8 ≤
      K ^ 4 * ((radical (a * c) : ℕ) : ℝ) ^ 4 * ((n + 1 : ℕ) : ℝ) := by
    calc
      ((n + 1 : ℕ) : ℝ) ^ 8 = (((n + 1 : ℕ) : ℝ) ^ 2) ^ 4 := by ring
      _ ≤ (K * ((radical (a * c) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hmain 4
      _ = K ^ 4 * ((radical (a * c) : ℕ) : ℝ) ^ 4 * (((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by ring
      _ = K ^ 4 * ((radical (a * c) : ℕ) : ℝ) ^ 4 * ((n + 1 : ℕ) : ℝ) := by
        rw [hpow4 _ (by positivity)]
  have hdvd : radical (a * c) ∣ radical n * radical (n + 1) * radical (n + 2) := by
    rw [ha_def, hc_def]
    refine (radical_mul_dvd (a := n * (n + 2)) (b := (n + 1) ^ 2)).trans ?_
    refine (mul_dvd_mul radical_mul_dvd radical_pow_dvd).trans ?_
    rw [show radical n * radical (n + 2) * radical (n + 1) =
      radical n * radical (n + 1) * radical (n + 2) by ring]
  have hRnat : radical (a * c) ≤ radical n * radical (n + 1) * radical (n + 2) :=
    Nat.le_of_dvd (by positivity) hdvd
  have hsq : radical (a * c) ^ 2 ≤ (n + 2) ^ 3 := by
    calc
      radical (a * c) ^ 2 ≤ (radical n * radical (n + 1) * radical (n + 2)) ^ 2 :=
        Nat.pow_le_pow_left hRnat 2
      _ = radical n ^ 2 * radical (n + 1) ^ 2 * radical (n + 2) ^ 2 := by ring
      _ ≤ n * (n + 1) * (n + 2) := by
        have h0 : radical n ^ 2 ≤ n := radical_sq_le hn0
        have h1 : radical (n + 1) ^ 2 ≤ n + 1 := radical_sq_le hn1
        have h2 : radical (n + 2) ^ 2 ≤ n + 2 := radical_sq_le hn2
        exact Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
      _ ≤ (n + 2) ^ 3 := by
        rw [show (n + 2) ^ 3 = (n + 2) * (n + 2) * (n + 2) by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (le_refl _)
  have hR2 : (((radical (a * c) : ℕ) : ℝ)) ^ 2 ≤ (((n + 2 : ℕ) : ℝ)) ^ 3 := by
    exact_mod_cast hsq
  have hyx : ((n + 2 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show n + 2 ≤ 2 * (n + 1) by omega)
  have hR4le : ((radical (a * c) : ℕ) : ℝ) ^ 4 ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ 6 := by
    calc
      ((radical (a * c) : ℕ) : ℝ) ^ 4 = (((radical (a * c) : ℕ) : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ ((((n + 2 : ℕ) : ℝ)) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hR2 2
      _ = (((n + 2 : ℕ) : ℝ)) ^ 6 := by ring
      _ ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ 6 := pow_le_pow_left₀ (by positivity) hyx 6
  have hfinal : ((n + 1 : ℕ) : ℝ) ≤ 64 * K ^ 4 := by
    have hcomb : ((n + 1 : ℕ) : ℝ) ^ 8 ≤ (64 * K ^ 4) * ((n + 1 : ℕ) : ℝ) ^ 7 := by
      calc
        ((n + 1 : ℕ) : ℝ) ^ 8 ≤ K ^ 4 * ((radical (a * c) : ℕ) : ℝ) ^ 4 * ((n + 1 : ℕ) : ℝ) := h8
        _ ≤ K ^ 4 * (2 * ((n + 1 : ℕ) : ℝ)) ^ 6 * ((n + 1 : ℕ) : ℝ) := by gcongr
        _ = (64 * K ^ 4) * ((n + 1 : ℕ) : ℝ) ^ 7 := by ring
    have h7pos : 0 < ((n + 1 : ℕ) : ℝ) ^ 7 := pow_pos hx_pos 7
    apply le_of_mul_le_mul_right ?_ h7pos
    calc
      ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 7 = ((n + 1 : ℕ) : ℝ) ^ 8 := by ring
      _ ≤ (64 * K ^ 4) * ((n + 1 : ℕ) : ℝ) ^ 7 := hcomb
  have hn_le : (n : ℝ) ≤ (M : ℝ) := by
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ n)
    linarith
  have hnM : n ≤ M := by exact_mod_cast hn_le
  omega

end MathlibExt.NumberTheory.ErdosPowerfulFromAbc
