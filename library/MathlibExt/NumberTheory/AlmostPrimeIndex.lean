/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.AlmostPrime
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.NumberTheory.PrimeCounting.LandauAlmostPrimeAsymptotic
import MathlibExt.NumberTheory.PrimeCounting.AlmostPrimeUniformUpperBound

/-!
# Almost primes of almost prime index

The reciprocal sum over an iterated almost prime index set with at least two positive factor
counts converges (`summable_inv_almostPrimeIndexSet`), and these sums tend to zero when the last
factor count grows and at least two positive factor counts are fixed
(`tendsto_tsum_inv_almostPrimeIndexSet_append_zero`). With exactly two fixed positive counts,
`tsum_inv_almostPrimeIndexSet_triple_isBigO` bounds the sum by `O(exp(-k/2))` in the last count.

Landau's estimate gives growth of at least `n (log n)^(1-a)` for any fixed `0 < a ≤ 1`.
For convergence take `a = 1/4` and apply Cauchy condensation to two enumerations. For the
rate take `a = 1/16`: each term with innermost index in `[2^m, 2^(m+1))` is then at most a
constant times `2^(-m) m^(-15/8)` for large `m`. Interpolating the shell size with the
Erdős–Sárközy count costs `m^(4/5)` and leaves the summable majorant `m^(-43/40)`.
-/

namespace MetaMathlibExt

open Filter Topology

@[expose] public section

/-- **Almost primes of almost prime index.** For natural numbers $k_1, \dots, k_m$ with $m \ge 1$,
the set $N_{k_1 \cdots k_m}$ of natural numbers is defined by recursion on $m$: $N_{k_1}$ is the
set of $k_1$-almost primes (the $n \ne 0$ with exactly $k_1$ prime factors counted with
multiplicity), and for $m \ge 2$, $N_{k_1 \cdots k_m}$ is the set of the $i$th $k_1$-almost
primes, in increasing order and counted from $1$, for $i \ge 1$ in $N_{k_2 \cdots k_m}$. When
there are fewer than $i$ $k_1$-almost primes (only for $k_1 = 0$, where $1$ is the only one),
the $i$th one is taken to be $0$.

Source: Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*,
INTEGERS 24 (2024), Article A99, Section 1 (definitions of `N_k`, `N_{j,k}`, and
`N_{k_1 ⋯ k_m}`). -/
public def almostPrimeIndexSet (k : ℕ) : List ℕ → Set ℕ
  | [] => {n | Nat.IsAlmostPrime k n}
  | j :: L => {n | ∃ i ∈ almostPrimeIndexSet j L, 1 ≤ i ∧ n = Nat.nth (Nat.IsAlmostPrime k) (i - 1)}

/-- **Almost prime index sets with one index.** For every natural number $k$, the almost prime
index set $N_k$ with the single index $k$ is the set of $k$-almost primes, the natural numbers
$n \ne 0$ with exactly $k$ prime factors counted with multiplicity.

Source: Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*,
INTEGERS 24 (2024), Article A99, Section 1 (definition of `N_k`). -/
public theorem almostPrimeIndexSet_nil (k : ℕ) :
    almostPrimeIndexSet k [] = {n | Nat.IsAlmostPrime k n} := rfl

/-- **Membership in an almost prime index set.** For natural numbers $k$, $j$, $n$ and
$\ell_1, \dots, \ell_r$ (with $r \ge 0$), $n$ lies in the almost prime index set
$N_{k j \ell_1 \cdots \ell_r}$ if and only if there is an $i \ge 1$ in $N_{j \ell_1 \cdots \ell_r}$
such that $n$ is the $i$th $k$-almost prime in increasing order, counted from $1$ (taken to be $0$
if there are fewer than $i$ of them).

Source: Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*,
INTEGERS 24 (2024), Article A99, Section 1 (definition of `N_{k_1 ⋯ k_m}`). -/
public theorem mem_almostPrimeIndexSet_cons (k j : ℕ) (L : List ℕ) (n : ℕ) :
    n ∈ almostPrimeIndexSet k (j :: L) ↔
      ∃ i ∈ almostPrimeIndexSet j L, 1 ≤ i ∧ n = Nat.nth (Nat.IsAlmostPrime k) (i - 1) :=
  Iff.rfl

end

namespace AlmostPrimeIndex

private lemma infinite_almostPrimes {k : ℕ} (hk : 1 ≤ k) :
    (Set.ofPred (Nat.IsAlmostPrime k)).Infinite := by
  refine Set.infinite_iff_exists_gt.mpr fun n ↦ ?_
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes (n + 1)
  refine ⟨p ^ k, ⟨pow_ne_zero _ hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime_pow hp⟩, ?_⟩
  exact lt_of_lt_of_le hnp (by simpa using Nat.pow_le_pow_right hp.pos hk)

/-- One-based enumeration, extended by zero at index zero. -/
private noncomputable def enum (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => Nat.nth (Nat.IsAlmostPrime k) i

private lemma enum_strictMono {k : ℕ} (hk : 1 ≤ k) : StrictMono (enum k) := by
  apply strictMono_nat_of_lt_succ
  rintro (_ | n)
  · exact Nat.pos_of_ne_zero (Nat.nth_mem_of_infinite (infinite_almostPrimes hk) 0).1
  · exact Nat.nth_strictMono (infinite_almostPrimes hk) (Nat.lt_succ_self n)

private lemma count_enum {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    almostPrimeCounting k (enum k i) = i := by
  cases i with
  | zero => simp [enum, almostPrimeCounting_eq_card_filter]
  | succ i =>
    change almostPrimeCounting k (Nat.nth _ i) = i + 1
    rw [← Nat.count_nth_succ_of_infinite (infinite_almostPrimes hk) i,
      Nat.count_eq_card_filter_range]
    rw [almostPrimeCounting_eq_card_filter,
      ← show Finset.Icc 1 (Nat.nth (Nat.IsAlmostPrime k) i) =
          Finset.Ioc 0 (Nat.nth (Nat.IsAlmostPrime k) i) from Finset.Icc_succ_left_eq_Ioc 0 _]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    exact ⟨fun ⟨⟨_, h⟩, hp⟩ ↦ ⟨by omega, hp⟩,
      fun ⟨h, hp⟩ ↦ ⟨⟨Nat.pos_of_ne_zero hp.1, by omega⟩, hp⟩⟩

/-- A fixed power of the iterated logarithm costs at most any positive power of the logarithm
in Landau's counting estimate. -/
private lemma count_mul_log_le {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℕ in atTop,
      (almostPrimeCounting k x : ℝ) * Real.log x ^ (1 - a) ≤ x := by
  obtain ⟨C, hC, hbound⟩ := (landau_almostPrimeCounting_isEquivalent k hk).isBigO.exists_pos
  have hlog := (isLittleO_log_rpow_rpow_atTop ((k - 1 : ℕ) : ℝ)
    ha).comp_tendsto
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hbound.bound, hlog.bound (inv_pos.mpr hC),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with x hcount hsmall hx
  change 1 ≤ Real.log (x : ℝ) at hx
  have hL : 0 < Real.log (x : ℝ) := by linarith
  have hLL : 0 ≤ Real.log (Real.log (x : ℝ)) := Real.log_nonneg hx
  have hfac : (1 : ℝ) ≤ (k - 1).factorial := by exact_mod_cast Nat.factorial_pos (k - 1)
  simp only [Function.comp_apply, Real.rpow_natCast] at hsmall
  rw [Real.norm_of_nonneg (pow_nonneg hLL _),
    Real.norm_of_nonneg (Real.rpow_nonneg hL.le _)] at hsmall
  have hnum : C * Real.log (Real.log (x : ℝ)) ^ (k - 1) ≤ Real.log x ^ a := by
    calc
      _ ≤ C * (C⁻¹ * Real.log x ^ a) := by gcongr
      _ = _ := by field_simp
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hcount
  have hmain : (almostPrimeCounting k x : ℝ) ≤
      (x : ℝ) * Real.log x ^ a / Real.log x := by
    refine hcount.trans ?_
    rw [← mul_div_assoc, mul_left_comm C]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg _))
      hL (le_mul_of_one_le_left hL.le hfac)
  calc
    _ ≤ ((x : ℝ) * Real.log x ^ a / Real.log x) *
        Real.log x ^ (1 - a) := by gcongr
    _ = x := by
      rw [div_mul_eq_mul_div, mul_assoc, ← Real.rpow_add hL]
      simp [hL.ne']

private lemma enum_growth {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * Real.log n ^ (1 - a) ≤ enum k n := by
  have hmono := enum_strictMono hk
  filter_upwards [hmono.tendsto_atTop.eventually (count_mul_log_le hk ha), eventually_ge_atTop 1]
    with n h hn
  rw [count_enum hk] at h
  refine le_trans ?_ h
  have hle : (n : ℝ) ≤ enum k n := by exact_mod_cast hmono.id_le n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp := sub_nonneg.mpr ha₁
  gcongr

private lemma pair_growth {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) {a : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * Real.log n ^ ((1 - a) + (1 - a)) ≤ enum k (enum j n) := by
  filter_upwards [enum_growth hj ha ha₁,
    (enum_strictMono hj).tendsto_atTop.eventually (enum_growth hk ha ha₁), eventually_ge_atTop 2]
    with n hjn hkn hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hle : (n : ℝ) ≤ enum j n := by exact_mod_cast (enum_strictMono hj).id_le n
  calc
    _ = ((n : ℝ) * Real.log n ^ (1 - a)) * Real.log n ^ (1 - a) := by
      rw [mul_assoc, ← Real.rpow_add (Real.log_pos hn')]
    _ ≤ (enum j n : ℝ) * Real.log (enum j n) ^ (1 - a) := by
      have hexp := sub_nonneg.mpr ha₁
      gcongr
    _ ≤ _ := hkn

/-- The two outer enumerations give a summable reciprocal sequence, by condensation. -/
private lemma summable_pair {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    Summable fun n : ℕ ↦ (1 : ℝ) / enum k (enum j n) := by
  have hm := (enum_strictMono hk).comp (enum_strictMono hj)
  apply (summable_condensed_iff_of_nonneg (fun _ ↦ by positivity) ?_).mp
  · have h := pair_growth hk hj (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    have hgrowth : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) * Real.log n ^ (3 / 2 : ℝ) ≤ enum k (enum j n) := by
      convert h using 2
      norm_num
    have hp := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_right
      ((Real.log 2 ^ (3 / 2 : ℝ))⁻¹)
    apply hp.of_norm_bounded_eventually_nat
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).eventually
      hgrowth, eventually_gt_atTop 0] with m h hmpos
    push_cast at h
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hmpos
    rw [Real.log_pow, Real.mul_rpow hm'.le hlog.le] at h
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (2 : ℝ) ^ m * (1 / ((2 : ℝ) ^ m *
          ((m : ℝ) ^ (3 / 2 : ℝ) * Real.log 2 ^ (3 / 2 : ℝ)))) := by
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) h) (by positivity)
      _ = _ := by field_simp
  · intro m n hmpos hmn
    apply one_div_le_one_div_of_le
    · exact_mod_cast hmpos.trans_le (hm.id_le m)
    · exact_mod_cast hm.monotone hmn

/-- Compose the one-based enumerations from the inside out. -/
private noncomputable def enumerate : List ℕ → ℕ → ℕ
  | [] => id
  | k :: ks => enum k ∘ enumerate ks

private lemma enumerate_strictMono {ks : List ℕ} (h : ∀ i ∈ ks, 1 ≤ i) :
    StrictMono (enumerate ks) := by
  induction ks with
  | nil => exact strictMono_id
  | cons k ks ih =>
    simp only [List.forall_mem_cons] at h
    exact (enum_strictMono h.1).comp (ih h.2)

private lemma cons_image {k j : ℕ} {L : List ℕ}
    (h : ∀ i ∈ almostPrimeIndexSet j L, 0 < i) :
    almostPrimeIndexSet k (j :: L) = enum k '' almostPrimeIndexSet j L := by
  ext n
  constructor
  · rintro ⟨_ | i, hi, hpos, heq⟩
    · omega
    · exact ⟨i + 1, hi, heq.symm⟩
  · rintro ⟨_ | i, hi, rfl⟩
    · exact (lt_irrefl _ (h 0 hi)).elim
    · exact ⟨i + 1, hi, Nat.succ_pos _, rfl⟩

private lemma append_eq_image (k r : ℕ) (ks : List ℕ) (h : ∀ i ∈ ks, 1 ≤ i) :
    almostPrimeIndexSet k (ks ++ [r]) = enumerate (k :: ks) '' {n | Nat.IsAlmostPrime r n} := by
  induction ks generalizing k with
  | nil =>
    exact cons_image fun _ hi ↦ Nat.pos_of_ne_zero hi.1
  | cons j ks ih =>
    obtain ⟨hj, hks⟩ := List.forall_mem_cons.mp h
    rw [List.cons_append, cons_image, ih j hks, Set.image_image]
    · rfl
    · intro i hi
      rw [ih j hks] at hi
      obtain ⟨n, hn, rfl⟩ := hi
      exact (Nat.pos_of_ne_zero hn.1).trans_le ((enumerate_strictMono h).id_le _)

/-- Every member of an almost prime index set with outer factor count `j` is a value of the
one-based enumeration of the `j`-almost primes. -/
private lemma subset_range_enum (j : ℕ) (js : List ℕ) :
    almostPrimeIndexSet j js ⊆ Set.range (enum j) := by
  cases js with
  | nil =>
    intro i hi
    exact ⟨Nat.count (Nat.IsAlmostPrime j) i + 1, Nat.nth_count hi⟩
  | cons j' js' =>
    rintro i ⟨i', -, hi', rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi'
    exact ⟨m + 1, rfl⟩

/-- Absorb the polynomial loss in the uniform counting bound before interpolating. -/
private lemma eventually_scale_le_exp (C : ℝ) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop,
      C * (k : ℝ) ^ 4 / 2 ^ k ≤ Real.exp (-(5 / 8 : ℝ) * (k + 1)) := by
  have hgap : 0 < Real.log 2 - 5 / 8 := by linarith [Real.log_two_gt_d9]
  have h := (isLittleO_rpow_exp_pos_mul_atTop 4 hgap).comp_tendsto tendsto_natCast_atTop_atTop
  filter_upwards [h.bound (div_pos (Real.exp_pos (-(5/8 : ℝ))) hC)] with k hk
  simp only [Function.comp_apply, Real.rpow_ofNat, Real.norm_of_nonneg (by positivity :
    0 ≤ (k : ℝ) ^ 4), Real.norm_of_nonneg (Real.exp_pos _).le] at hk
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ C * (Real.exp (-(5/8 : ℝ)) / C * Real.exp ((Real.log 2 - 5/8) * k)) := by gcongr
    _ = Real.exp (-(5 / 8 : ℝ) * (k + 1)) * 2 ^ k := by
      rw [show (2 : ℝ) ^ k = Real.exp (k * Real.log 2) by
        rw [← Real.log_pow, Real.exp_log (by positivity)]]
      rw [← Real.exp_add, ← mul_assoc, show C * (Real.exp (-(5 / 8 : ℝ)) / C) = _ by
        exact mul_div_cancel₀ _ hC.ne', ← Real.exp_add]
      congr 1
      ring

private lemma two_pow_le_of_almostPrime {n k : ℕ} (hn : Nat.IsAlmostPrime k n) : 2 ^ k ≤ n := by
  rw [← hn.2, ArithmeticFunction.cardFactors_apply]
  calc
    _ ≤ n.primeFactorsList.prod := List.pow_length_le_prod _ _ fun p hp ↦
      (Nat.prime_of_mem_primeFactorsList hp).two_le
    _ = n := Nat.prod_primeFactorsList hn.1

/-- Interpolate the density of a shell between its trivial and counting bounds. -/
private lemma density_le_rpow {d t : ℝ} (hd : d ≤ 1) (ht : d ≤ t) (ht₀ : 0 ≤ t) :
    d ≤ t ^ (4 / 5 : ℝ) := by
  rcases le_total t 1 with h | h
  · exact ht.trans (Real.self_le_rpow_of_le_one ht₀ h (by norm_num))
  · exact hd.trans (Real.one_le_rpow h (by norm_num))

private lemma shell_card_le {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {s : Finset ℕ}
    (hs : ∀ i ∈ s, Nat.IsAlmostPrime (k + 1) i ∧ Nat.log 2 i = m)
    {C : ℝ} (hC : 0 < C)
    (hcount : ∀ t : ℝ, 1 ≤ t → (almostPrimeCounting (k + 1) ⌊t⌋₊ : ℝ) ≤
      C * ((k : ℝ) ^ 4 / 2 ^ k) * t * Real.log t) :
    (s.card : ℝ) / 2 ^ m ≤ ((4 * Real.log 2 * C * (k : ℝ) ^ 4 / 2 ^ k) * m) ^ (4 / 5 : ℝ) := by
  have hsub : s ⊆ Finset.Ico (2 ^ m) (2 ^ (m + 1)) := by
    intro i hi
    obtain ⟨hp, rfl⟩ := hs i hi
    exact Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self _ hp.1, Nat.lt_pow_succ_log_self (by decide) _⟩
  apply density_le_rpow _ _ (by positivity)
  · rw [div_le_one₀ (by positivity)]
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (by simp [pow_succ]; omega)
  · have hb : s.card ≤ almostPrimeCounting (k + 1) (2 ^ (m + 1)) := by
      rw [almostPrimeCounting_eq_card_filter]
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero (hs i hi).1.1,
        (Finset.mem_Ico.mp (hsub hi)).2.le⟩, (hs i hi).1⟩
    have hx := hcount (((2 ^ (m + 1) : ℕ) : ℝ))
      (by exact_mod_cast Nat.one_le_pow (m + 1) 2 (by decide))
    rw [Nat.floor_natCast] at hx
    push_cast at hx
    rw [Real.log_pow] at hx
    rw [div_le_iff₀ (by positivity)]
    calc
      (s.card : ℝ) ≤ _ := (Nat.cast_le.mpr hb).trans hx
      _ = (2 * Real.log 2 * C * (k : ℝ) ^ 4 / 2 ^ k) * (m + 1) * 2 ^ m := by
        push_cast; rw [pow_succ]; ring
      _ ≤ (2 * Real.log 2 * C * (k : ℝ) ^ 4 / 2 ^ k) * (2 * m) * 2 ^ m := by
        gcongr; exact_mod_cast (by omega : m + 1 ≤ 2 * m)
      _ = _ := by ring

private lemma shell_sum_bound {f : ℕ → ℕ} (hf : Monotone f) {m : ℕ} (hm : 1 ≤ m)
    (hg : ((2 : ℕ) ^ m : ℝ) * Real.log ((2 : ℕ) ^ m) ^ (15 / 8 : ℝ) ≤ f (2 ^ m))
    {s : Finset ℕ} (hs : ∀ i ∈ s, 2 ^ m ≤ i) {D : ℝ} (hD : 0 ≤ D)
    (hc : (s.card : ℝ) / 2 ^ m ≤ (D * m) ^ (4 / 5 : ℝ)) :
    ∑ i ∈ s, (1 : ℝ) / f i ≤ D ^ (4 / 5 : ℝ) * (Real.log 2 ^ (15 / 8 : ℝ))⁻¹ *
      (1 / (m : ℝ) ^ (43 / 40 : ℝ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  push_cast at hg
  rw [Real.log_pow, Real.mul_rpow hm'.le hl.le] at hg
  calc
    _ ≤ ∑ _i ∈ s, (1 : ℝ) / ((2 : ℝ) ^ m * ((m : ℝ) ^ (15 / 8 : ℝ) *
        Real.log 2 ^ (15 / 8 : ℝ))) := by
      apply Finset.sum_le_sum
      intro i hi
      exact one_div_le_one_div_of_le (by positivity) (hg.trans (Nat.cast_le.mpr (hf (hs i hi))))
    _ = ((s.card : ℝ) / 2 ^ m) / ((m : ℝ) ^ (15 / 8 : ℝ) * Real.log 2 ^ (15 / 8 : ℝ)) := by
      simp [div_eq_mul_inv, mul_assoc, mul_comm]
    _ ≤ (D * m) ^ (4 / 5 : ℝ) / ((m : ℝ) ^ (15 / 8 : ℝ) * Real.log 2 ^ (15 / 8 : ℝ)) := by
      gcongr
    _ = _ := by
      rw [Real.mul_rpow hD hm'.le, show (15 / 8 : ℝ) = 4 / 5 + 43 / 40 by norm_num,
        Real.rpow_add hm']
      field_simp

/-- Sum a finite selection of innermost indices by its dyadic shells. The counting estimate
is uniform in the varying factor count; the growth threshold belongs to the two fixed indices. -/
private lemma finite_sum_le {k m₀ : ℕ} (hk : 1 ≤ k) (hm₀ : m₀ ≤ k + 1)
    {f : ℕ → ℕ} (hf : Monotone f)
    (hg : ∀ m ≥ m₀, ((2 : ℕ) ^ m : ℝ) * Real.log ((2 : ℕ) ^ m) ^ (15 / 8 : ℝ) ≤ f (2 ^ m))
    {C : ℝ} (hC : 0 < C)
    (hcount : ∀ t : ℝ, 1 ≤ t → (almostPrimeCounting (k + 1) ⌊t⌋₊ : ℝ) ≤
      C * ((k : ℝ) ^ 4 / 2 ^ k) * t * Real.log t)
    (s : Finset ℕ) (hs : ∀ n ∈ s, Nat.IsAlmostPrime (k + 1) n) :
    ∑ n ∈ s, (1 : ℝ) / f n ≤
      (4 * Real.log 2 * C * (k : ℝ) ^ 4 / 2 ^ k) ^ (4 / 5 : ℝ) *
        (Real.log 2 ^ (15 / 8 : ℝ))⁻¹ * (∑' m : ℕ, 1 / (m : ℝ) ^ (43 / 40 : ℝ)) := by
  classical
  let D := 4 * Real.log 2 * C * (k : ℝ) ^ 4 / 2 ^ k
  let shells := s.image (Nat.log 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hpart := Finset.sum_fiberwise_of_maps_to (s := s) (t := shells)
    (fun n hn ↦ Finset.mem_image_of_mem (Nat.log 2) hn) (fun n ↦ (1 : ℝ) / f n)
  rw [← hpart]
  calc
    _ ≤ ∑ m ∈ shells, D ^ (4 / 5 : ℝ) * (Real.log 2 ^ (15 / 8 : ℝ))⁻¹ *
        (1 / (m : ℝ) ^ (43 / 40 : ℝ)) := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      have hmi : k + 1 ≤ Nat.log 2 i :=
        Nat.le_log_of_pow_le (by decide) (two_pow_le_of_almostPrime (hs i hi))
      have hshell : ∀ n ∈ s.filter (fun n ↦ Nat.log 2 n = Nat.log 2 i),
          Nat.IsAlmostPrime (k + 1) n ∧ Nat.log 2 n = Nat.log 2 i := by
        intro n hn
        exact ⟨hs n (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩
      apply shell_sum_bound hf (by omega) (hg _ (hm₀.trans hmi)) _ hD
        (shell_card_le hk (by omega) hshell hC hcount)
      intro n hn
      rw [← (hshell n hn).2]
      exact Nat.pow_log_le_self _ (hshell n hn).1.1
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 43 / 40)).sum_le_tsum
        shells (fun _ _ ↦ by positivity)

end AlmostPrimeIndex

open AlmostPrimeIndex

/-- **Convergence of reciprocal sums over almost primes of almost prime index.** A $k$-almost
prime is a positive integer with exactly $k$ prime factors counted with multiplicity. For positive
integers $k_1, \dots, k_m$ let $N_{k_1}$ be the set of $k_1$-almost primes and, for $m \ge 2$, let
$N_{k_1 k_2 \cdots k_m}$ be the set of $k_1$-almost primes whose index in the increasing
enumeration of the $k_1$-almost primes (starting at $1$) lies in $N_{k_2 \cdots k_m}$. Then for
every $m \ge 2$ and all positive integers $k_1, \dots, k_m$ the series
$\sum_{n \in N_{k_1 k_2 \cdots k_m}} 1/n$ converges.

In particular (the case $m = 2$), for all positive integers $j$ and $k$ the sum of the reciprocals
of the $j$-almost primes of $k$-almost prime index converges.

Source: Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*,
INTEGERS 24 (2024), Article A99, Theorem 5 (`integers-2024-A99-thm-5`). -/
public theorem summable_inv_almostPrimeIndexSet {k : ℕ} {L : List ℕ} (hk : 1 ≤ k)
    (hL : L ≠ []) (hpos : ∀ j ∈ L, 1 ≤ j) :
    Summable fun n : almostPrimeIndexSet k L => (1 : ℝ) / n := by
  obtain ⟨j, js, rfl⟩ := List.exists_cons_of_ne_nil hL
  have hj : 1 ≤ j := hpos j List.mem_cons_self
  -- Only the two outer enumerations matter: `N_{k j ⋯}` lies in the range of `enum k ∘ enum j`.
  have hsub : almostPrimeIndexSet k (j :: js) ⊆ Set.range (enum k ∘ enum j) := by
    rintro n ⟨i, hi, hi1, rfl⟩
    obtain ⟨m, rfl⟩ := subset_range_enum j js hi
    obtain ⟨i', hi'⟩ := Nat.exists_eq_add_of_le' hi1
    refine ⟨m, ?_⟩
    simp only [Function.comp_apply, hi', Nat.add_sub_cancel]
    rfl
  have hrange : Summable fun n : Set.range (enum k ∘ enum j) => (1 : ℝ) / n :=
    (Equiv.ofInjective _ ((enum_strictMono hk).comp (enum_strictMono hj)).injective).summable_iff.mp
      (summable_pair hk hj)
  -- Elaborating without the expected type first keeps unification cheap.
  exact (hrange.comp_injective (Set.inclusion_injective hsub) :)

/-- **Reciprocal sums over iterated almost prime index sets tend to zero.** A $k$-almost prime is
a positive integer with exactly $k$ prime factors counted with multiplicity. For positive integers
$k_1, \dots, k_m$ let $N_{k_1}$ be the set of $k_1$-almost primes and, for $m \ge 2$, let
$N_{k_1 k_2 \cdots k_m}$ be the set of $k_1$-almost primes whose index in the increasing
enumeration of the $k_1$-almost primes (starting at $1$) lies in $N_{k_2 \cdots k_m}$. Fix
$m \ge 2$ and positive integers $k_1, \dots, k_m$. Then
$$
\lim_{k \to \infty} \sum_{n \in N_{k_1 \cdots k_m k}} \frac{1}{n} = 0.
$$

Source: Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*,
INTEGERS 24 (2024), Article A99, Theorem 9, "in particular" clause (`integers-2024-A99-thm-9`). -/
public theorem tendsto_tsum_inv_almostPrimeIndexSet_append_zero {k : ℕ} {ks : List ℕ}
    (hks : ks ≠ []) (hpos : ∀ i ∈ k :: ks, 1 ≤ i) :
    Tendsto (fun k' : ℕ => ∑' n : almostPrimeIndexSet k (ks ++ [k']), (1 : ℝ) / n) atTop (𝓝 0) := by
  obtain ⟨j, js, rfl⟩ := List.exists_cons_of_ne_nil hks
  obtain ⟨hk, hj, hjs⟩ := by simpa only [List.forall_mem_cons] using hpos
  let f (n : ℕ) : ℝ := 1 / enumerate (k :: j :: js) n
  have hf : Summable f :=
    (summable_pair hk hj).comp_injective (enumerate_strictMono hjs).injective
  -- Group the convergent series by the factor count of the innermost index.
  let S (r : ℕ) := {n : ℕ | ArithmeticFunction.cardFactors n = r}
  have hpart (n : ℕ) : ∃! r, n ∈ S r := ⟨_, rfl, fun _ he ↦ he.symm⟩
  have hlim := ((summable_partition (f := f) (fun n ↦ by dsimp [f]; positivity) hpart).mp
    hf).2.tendsto_atTop_zero
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hS : {n | Nat.IsAlmostPrime r n} = S r := by
    ext n
    change (n ≠ 0 ∧ ArithmeticFunction.cardFactors n = r) ↔ _
    exact ⟨And.right, fun hn ↦ ⟨fun heq ↦ hr.ne' (by simpa [heq, S] using hn.symm), hn⟩⟩
  rw [append_eq_image k r _ (List.forall_mem_cons.mpr ⟨hj, hjs⟩), hS,
    tsum_image (fun n : ℕ ↦ (1 : ℝ) / n) (enumerate_strictMono hpos).injective.injOn]

open Asymptotics in
/-- **Exponential decay of reciprocal sums over triple almost prime index sets.** A $k$-almost
prime is a positive integer with exactly $k$ prime factors counted with multiplicity. For positive
integers $a$ and $b$ let $N_{ab}$ be the set of $a$-almost primes whose index in the increasing
enumeration of the $a$-almost primes (starting at $1$) is a $b$-almost prime, and for positive
integers $k_1, k_2, k$ let $N_{k_1 k_2 k}$ be the set of $k_1$-almost primes whose index in the
increasing enumeration of the $k_1$-almost primes lies in $N_{k_2 k}$. Fix positive integers $k_1$
and $k_2$. Then, as $k \to \infty$,
$$
\sum_{n \in N_{k_1 k_2 k}} \frac{1}{n} = O\left( e^{-k/2} \right).
$$

This is the case $m = 2$ of the paper's bound $\ll (e^{k/2})^{-(m-1)}$ for the reciprocal sum of
$N_{k_1 \cdots k_m k}$, the only case its proof supports. For $m = 3$ and $k_1 = k_2 = k_3 = 1$,
with $p_n$ the $n$th prime, the single term $1/p_{p_{p_{2^k}}}$ is $\gg 2^{-k} k^{-3}$ because
$p_n < n (\log n + \log \log n)$ for $n \ge 6$, and $e^{k} 2^{-k} k^{-3} \to \infty$, so the
printed bound fails for $m = 3$.

Source: Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*,
INTEGERS 24 (2024), Article A99, Theorem 9, case `m = 2` (`integers-2024-A99-thm-9`). -/
public theorem tsum_inv_almostPrimeIndexSet_triple_isBigO {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) :
    (fun k : ℕ => ∑' n : almostPrimeIndexSet k₁ [k₂, k], (1 : ℝ) / n)
      =O[atTop] fun k : ℕ => Real.exp (-(k : ℝ) / 2) := by
  let F := enumerate [k₁, k₂]
  have hpos : ∀ i ∈ [k₁, k₂], 1 ≤ i := by simpa using And.intro hk₁ hk₂
  have hmono : StrictMono F := enumerate_strictMono hpos
  have hpair := pair_growth hk₁ hk₂ (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num)
  have hg : ∀ᶠ m : ℕ in atTop, ((2 : ℕ) ^ m : ℝ) *
      Real.log ((2 : ℕ) ^ m) ^ (15 / 8 : ℝ) ≤ F (2 ^ m) := by
    have h := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).eventually hpair
    norm_num only [show (1 - 1 / 16 : ℝ) + (1 - 1 / 16) = 15 / 8 by norm_num] at h
    simpa [F, enumerate] using h
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hg
  obtain ⟨C₀, hcount⟩ := almostPrime_count_le_erdos_sarkozy
  let C := |C₀| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hscale := eventually_scale_le_exp (4 * Real.log 2 * C) (by positivity)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hscale
  let A := (Real.log 2 ^ (15 / 8 : ℝ))⁻¹ * (∑' m : ℕ, 1 / (m : ℝ) ^ (43 / 40 : ℝ))
  refine Asymptotics.IsBigO.of_bound A (eventually_atTop.2 ⟨max K m₀ + 2, ?_⟩)
  intro r hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hs : (4 * Real.log 2 * C * (k : ℝ) ^ 4 / 2 ^ k) ^ (4 / 5 : ℝ) ≤
      Real.exp (-((k + 1 : ℕ) : ℝ) / 2) := by
    calc
      _ ≤ (Real.exp (-(5 / 8 : ℝ) * (k + 1))) ^ (4 / 5 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (hK k (by omega)) (by norm_num)
      _ = _ := by rw [← Real.exp_mul]; congr 1; push_cast; ring
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity),
    Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [show [k₂, k + 1] = [k₂] ++ [k + 1] by rfl, append_eq_image k₁ (k + 1) [k₂] (by simpa),
    tsum_image (fun n : ℕ ↦ (1 : ℝ) / n) hmono.injective.injOn]
  apply Real.tsum_le_of_sum_le (fun _ ↦ by positivity)
  intro u
  let e := Function.Embedding.subtype (Nat.IsAlmostPrime (k + 1))
  have hcnt (t : ℝ) (ht : 1 ≤ t) := hcount k (by omega : 1 ≤ k) t ht
  have hsum := finite_sum_le (by omega : 1 ≤ k) (by omega : m₀ ≤ k + 1) hmono.monotone hm₀ hC
    (fun t ht ↦ (hcnt t ht).trans (by
      have hle : C₀ ≤ C := (le_abs_self _).trans (by dsimp [C]; linarith)
      have hl := Real.log_nonneg ht
      gcongr)) (u.map e) (by
        intro n hn
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hn
        exact i.property)
  rw [Finset.sum_map] at hsum
  have hbound : (∑ i ∈ u, (1 : ℝ) / F i) ≤
      (4 * Real.log 2 * C * (k : ℝ) ^ 4 / 2 ^ k) ^ (4 / 5 : ℝ) * A := by
    dsimp only [A]
    rw [← mul_assoc]
    exact hsum
  exact hbound.trans (by
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_right hs (by dsimp [A]; positivity))

end MetaMathlibExt
