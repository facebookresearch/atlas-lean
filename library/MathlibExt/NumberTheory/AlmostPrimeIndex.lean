/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.AlmostPrime
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.NumberTheory.PrimeCounting.LandauAlmostPrimeAsymptotic
public import MathlibExt.NumberTheory.PrimeCounting.AlmostPrimeUniformUpperBound
import MathlibExt.NumberTheory.PrimeCounting.MertensSecondTheorem
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import MathlibExt.NumberTheory.RobinKanekoLagariasExistsBoundMulProdSqLtExpEulerMascheroniMulLogLog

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

With only one fixed count `j`, the sum is instead bounded below by a positive constant times
`k^(j-1)` (`tsum_inv_almostPrimeIndexSet_pair_lower_bound`). Group the indices by their
largest prime `q`. Write `x(q)` for the reciprocal mass of the primes in `(N,q]`, for a fixed
large `N`. Each of the other `k-1` prime factors contributes at least `x(q)` to the weighted
sum before correcting for multiplicity. Landau's estimate supplies another `j-1` powers of
`x(q)`. Summing over `q` gives a factorial moment of order `(k-1)+(j-1)`, while multiplicity
costs at most `(k-1)!` because the largest prime was fixed first.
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

/-- **Reciprocal sum bound for a finite set of almost prime indices.**
Let $k,m_0\in\mathbb N$ with $k\ge 1$ and $m_0\le k+1$. Let $f:\mathbb N\to\mathbb N$ be
nondecreasing with $f(2^m)\ge 2^m(\log(2^m))^{15/8}$ for every integer $m\ge m_0$.
Let $C>0$. Suppose that for every real $t\ge 1$, the number of positive integers at most
$t$ with exactly $k+1$ prime factors counted with multiplicity is at most
$C(k^4/2^k)t\log t$. For any finite set $S$ of positive integers with this factor count,

$$
\sum_{n\in S}\frac{1}{f(n)}\le
\left(\frac{4(\log 2)Ck^4}{2^k}\right)^{4/5}
(\log 2)^{-15/8}\sum_{m=1}^\infty m^{-43/40}.
$$

The term at $m=0$ in the formal series is zero by the division-by-zero convention. -/
public lemma finite_sum_le {k m₀ : ℕ} (hk : 1 ≤ k) (hm₀ : m₀ ≤ k + 1)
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

namespace AlmostPrimeIndex

open Asymptotics Real

private noncomputable abbrev L (x : ℝ) := log (log x)
private noncomputable abbrev N (k : ℕ) (x : ℝ) : ℝ := almostPrimeCounting k ⌊x⌋₊
private noncomputable abbrev weight (k : ℕ) (x : ℝ) := L x ^ (k - 1) / (k - 1).factorial
private noncomputable abbrev mainTerm (ks : List ℕ) (x : ℝ) :=
  x / log x ^ ks.length * (ks.map fun k => weight k x).prod

private lemma member_pos {k : ℕ} {ks : List ℕ} (hk : 1 ≤ k) :
    ∀ i ∈ almostPrimeIndexSet k ks, 0 < i := by
  cases ks with
  | nil => exact fun i hi => Nat.pos_of_ne_zero hi.1
  | cons j js =>
    rintro _ ⟨i, _, _, rfl⟩
    exact Nat.pos_of_ne_zero (Nat.nth_mem_of_infinite (infinite_almostPrimes hk) _).1

private lemma count_nil (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet k [] ∧ (n : ℝ) ≤ x} : ℝ) = N k x := by
  have he : {n : ℕ | n ∈ almostPrimeIndexSet k [] ∧ (n : ℝ) ≤ x} =
      ↑((Finset.Icc 1 ⌊x⌋₊).filter (Nat.IsAlmostPrime k)) := by
    ext n
    simp only [almostPrimeIndexSet_nil, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Icc, Nat.le_floor_iff hx]
    exact ⟨fun h => ⟨⟨Nat.pos_of_ne_zero h.1.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  rw [he, Set.ncard_coe_finset]
  rfl

/-- Counting a one-based image amounts to counting the indices up to the outer count. -/
private lemma count_cons {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (js : List ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet k (j :: js) ∧ (n : ℝ) ≤ x} =
      Set.ncard {i : ℕ | i ∈ almostPrimeIndexSet j js ∧ (i : ℝ) ≤ N k x} := by
  rw [cons_image (member_pos hj)]
  conv_rhs => rw [← Set.ncard_image_of_injective _ (enum_strictMono hk).injective]
  congr 1
  ext n
  have hiff (i : ℕ) (hi : i ∈ almostPrimeIndexSet j js) :
      (enum k i : ℝ) ≤ x ↔ (i : ℝ) ≤ N k x := by
    have hp := member_pos hj i hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [← Nat.le_floor_iff hx, N, Nat.cast_le, almostPrimeCounting_eq_count, enum]
    rw [← not_iff_not, not_le, not_le, ← Nat.succ_le_iff, Nat.lt_succ_iff,
      Nat.count_le_iff_le_nth (infinite_almostPrimes hk)]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hn⟩
    exact ⟨i, ⟨hi, (hiff i hi).mp hn⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hn⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, (hiff i hi).mpr hn⟩

/-- Relative error of order `1 / log log x`, including the scale in the error term. -/
private def Approx (f g : ℝ → ℝ) : Prop :=
  (fun x => f x - g x) =O[atTop] fun x => g x / L x

private lemma limitL : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop

namespace Approx

variable {f g u v : ℝ → ℝ}

private lemma equiv (h : Approx f g) : f ~[atTop] g := by
  have hsmall : (fun x => (L x)⁻¹) =o[atTop] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr limitL.inv_tendsto_atTop
  unfold Approx at h
  exact h.trans_isLittleO (by
    simpa [div_eq_mul_inv] using (isBigO_refl g atTop).mul_isLittleO hsmall)

private lemma refl (f : ℝ → ℝ) : Approx f f :=
  isBigO_of_le _ (fun x => by simp only [sub_self, norm_zero]; exact norm_nonneg _)

private lemma trans (h : Approx f g) (h' : Approx g v) : Approx f v := by
  have hg : (fun x => g x / L x) =O[atTop] fun x => v x / L x := by
    simp only [div_eq_mul_inv]
    exact h'.equiv.isBigO.mul (isBigO_refl _ _)
  unfold Approx at *
  exact ((h.trans hg).add h').congr_left (fun _ => by ring)

private lemma mul (h : Approx f g) (h' : Approx u v) :
    Approx (fun x => f x * u x) (fun x => g x * v x) := by
  have hu := h'.equiv.isBigO
  unfold Approx at *
  have a := (h.mul hu).congr_right (g₂ := fun x => g x * v x / L x) (fun x => by ring)
  have b := ((isBigO_refl g atTop).mul h').congr_right
    (g₂ := fun x => g x * v x / L x) (fun x => by ring)
  exact (a.add b).congr_left (fun x => by ring)

private lemma inv (h : Approx f g) (hg : ∀ᶠ x in atTop, 0 < g x) :
    Approx (fun x => (f x)⁻¹) (fun x => (g x)⁻¹) := by
  have hf := h.equiv.eventually_pos hg
  have hi := h.equiv.inv.isBigO
  unfold Approx at *
  apply ((h.neg_left.mul hi).mul (isBigO_refl (fun x => (g x)⁻¹) atTop)).congr'
  · filter_upwards [hg, hf] with x hx hy
    simp only [Pi.inv_apply]; field_simp; ring
  · filter_upwards [hg] with x hx
    simp only [Pi.inv_apply]; field_simp

private lemma pow (h : Approx f g) (n : ℕ) :
    Approx (fun x => f x ^ n) (fun x => g x ^ n) := by
  induction n with
  | zero => simpa using refl (fun _ => 1)
  | succ n ih => simpa only [pow_succ] using ih.mul h

end Approx

private lemma logs_small : ∀ᶠ x : ℝ in atTop, L x ^ 2 ≤ log x := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1)).comp_tendsto
    tendsto_log_atTop
  filter_upwards [h.bound zero_lt_one, tendsto_log_atTop.eventually_ge_atTop 0] with x hx hl
  simpa [Function.comp_def, L, Real.rpow_ofNat, abs_of_nonneg hl] using hx

/-- Arguments between `x / log² x` and `x` may replace `x` in either logarithm. -/
private lemma logs {y : ℝ → ℝ}
    (hy : ∀ᶠ x in atTop, x / log x ^ 2 ≤ y x ∧ y x ≤ x) :
    Approx (fun x => log (y x)) log ∧ Approx (fun x => L (y x)) L ∧
      ∀ᶠ x in atTop, 0 < L (y x) ∧ L x ≤ 2 * L (y x) := by
  have h : ∀ᶠ x in atTop, 0 < L (y x) ∧ L x ≤ 2 * L (y x) ∧
      |log (y x) - log x| ≤ 2 * (log x / L x) ∧ |L (y x) - L x| ≤ log 2 := by
    filter_upwards [hy, logs_small, limitL.eventually_ge_atTop 4,
      tendsto_log_atTop.eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx h1 h2 h3 h4
    have hp : 0 < y x := lt_of_lt_of_le (by positivity) hx.1
    have hu := log_le_log hp hx.2
    have hl := log_le_log (by positivity : 0 < x / log x ^ 2) hx.1
    rw [log_div h4.ne' (by positivity), log_pow, Nat.cast_ofNat] at hl
    change log x - 2 * L x ≤ log (y x) at hl
    have hhalf : log x / 2 ≤ log (y x) := by nlinarith
    have hpos : 0 < log (y x) := by linarith
    have hll := log_le_log (by positivity : 0 < log x / 2) hhalf
    rw [log_div h3.ne' (by norm_num)] at hll
    have hlog2 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hll' := log_le_log hpos hu
    change L x - log 2 ≤ L (y x) at hll
    change L (y x) ≤ L x at hll'
    refine ⟨by linarith, by linarith, ?_, by rw [abs_of_nonpos (by linarith)]; linarith⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hu)]
    have : L x ≤ log x / L x := by rw [le_div_iff₀ (by linarith : 0 < L x)]; nlinarith
    linarith
  refine ⟨IsBigO.of_bound 2 ?_, IsBigO.of_bound (log 2) ?_, h.mono fun x hx => ⟨hx.1, hx.2.1⟩⟩
  · filter_upwards [h] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hx.2.2.1.trans (by gcongr; exact le_abs_self _)
  · filter_upwards [h, limitL.eventually_gt_atTop 0] with x hx hp
    simpa [div_self hp.ne'] using hx.2.2.2

private lemma change_scale {α : Type*} [Preorder α] {f g l : α → ℝ} {y : ℝ → α}
    (h : (fun n => f n - g n) =O[atTop] fun n => g n / l n) (hy : Tendsto y atTop atTop)
    (hl : ∀ᶠ x in atTop, 0 < l (y x) ∧ L x ≤ 2 * l (y x)) :
    Approx (fun x => f (y x)) (fun x => g (y x)) := by
  apply (h.comp_tendsto hy).trans
  apply IsBigO.of_bound 2
  filter_upwards [hl, limitL.eventually_gt_atTop 0] with x hx hp
  simp only [Function.comp_apply, norm_div, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hx.1.le]
  rw [← mul_div_assoc, div_le_div_iff₀ hx.1 hp]
  linarith [mul_le_mul_of_nonneg_left hx.2 (norm_nonneg (g (y x)))]

private lemma product_approx {y : ℝ → ℝ} (h : Approx (fun x => L (y x)) L) (ks : List ℕ) :
    Approx (fun x => (ks.map fun i => weight i (y x)).prod)
      (fun x => (ks.map fun i => weight i x).prod) := by
  induction ks with
  | nil => exact Approx.refl (fun _ => 1)
  | cons i ks ih =>
    have hw := (h.pow (i - 1)).mul (Approx.refl (fun _ => ((i - 1).factorial : ℝ)⁻¹))
    simpa only [List.map_cons, List.prod_cons, weight, div_eq_mul_inv] using hw.mul ih

private lemma single {k : ℕ} (hk : 1 ≤ k) : Approx (N k) (mainTerm [k]) := by
  have hf : ∀ᶠ x : ℝ in atTop, x / log x ^ 2 ≤ (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x := by
    filter_upwards [eventually_ge_atTop 2, tendsto_log_atTop.eventually_ge_atTop 2] with x hx hl
    refine ⟨?_, Nat.floor_le (by linarith)⟩
    calc
      _ ≤ x / 2 := by gcongr; nlinarith
      _ ≤ _ := by linarith [Nat.lt_floor_add_one x]
  obtain ⟨hlog, hL, hl⟩ := logs hf
  have he : Approx (fun x : ℝ => (⌊x⌋₊ : ℝ)) id := by
    apply IsBigO.of_bound 1
    filter_upwards [hf, limitL.eventually_gt_atTop 0, tendsto_log_atTop.eventually_gt_atTop 0,
      eventually_gt_atTop 0] with x hx hp hq hx'
    rw [id, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx.2),
      Real.norm_of_nonneg (by positivity : 0 ≤ x / L x), one_mul]
    have : 1 ≤ x / L x := (one_le_div hp).mpr ((log_le_self hq.le).trans (log_le_self hx'.le))
    linarith [Nat.lt_floor_add_one x]
  have hmain := (he.mul (hlog.inv (tendsto_log_atTop.eventually_gt_atTop 0))).mul
    (product_approx hL [k])
  have hcount := change_scale (f := fun n : ℕ => (almostPrimeCounting k n : ℝ))
    (g := fun n => n / log n * weight k n) (l := fun n => L n)
    (almostPrimeCounting_sub_isBigO k hk) tendsto_nat_floor_atTop hl
  apply hcount.trans
  unfold mainTerm
  simpa only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, zero_add, pow_one, div_eq_mul_inv, id] using hmain

private lemma count_bounds {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ x in atTop, x / log x ^ 2 ≤ N k x ∧ N k x ≤ x := by
  have h := (single hk).equiv.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [h, limitL.eventually_ge_atTop 1, eventually_gt_atTop 0,
    tendsto_log_atTop.eventually_ge_atTop (2 * ((k - 1).factorial : ℝ))] with x hx hl hp hq
  have hf : 0 < ((k - 1).factorial : ℝ) := by positivity
  have hr : 0 < log x := by linarith
  simp only [Pi.sub_apply, mainTerm, List.length_cons, List.length_nil, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, zero_add, pow_one, weight] at hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hx
  constructor
  · calc
      _ ≤ 1 / 2 * (x / log x * (L x ^ (k - 1) / (k - 1).factorial)) := by
        have he : 2 * ((k - 1).factorial : ℝ) ≤ log x * L x ^ (k - 1) :=
          hq.trans (le_mul_of_one_le_right hr.le (one_le_pow₀ hl))
        field_simp
        linarith
      _ ≤ _ := by linarith [(abs_le.mp hx).1]
  · apply le_trans _ (Nat.floor_le hp.le)
    rw [N, Nat.cast_le, almostPrimeCounting_eq_card_filter]
    exact (Finset.card_filter_le _ _).trans (by simp)

private lemma count_tendsto {k : ℕ} (hk : 1 ≤ k) : Tendsto (N k) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨m, hm⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop (enum k m : ℝ), eventually_ge_atTop 0] with x hx hx'
  have hle := (Nat.le_floor_iff hx').mpr hx
  have hmono : almostPrimeCounting k (enum k m) ≤ almostPrimeCounting k ⌊x⌋₊ := by
    rw [almostPrimeCounting_eq_card_filter, almostPrimeCounting_eq_card_filter]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hle))
  rw [count_enum hk] at hmono
  exact hm.le.trans (Nat.cast_le.mpr hmono)

private lemma iterate {k : ℕ} {ks : List ℕ} (hpos : ∀ i ∈ k :: ks, 1 ≤ i) :
    Approx (fun x => (Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet k ks ∧ (n : ℝ) ≤ x} : ℝ))
      (mainTerm (k :: ks)) := by
  induction ks generalizing k with
  | nil =>
    have h := single (hpos k List.mem_cons_self)
    unfold Approx at *
    exact h.congr' ((eventually_ge_atTop 0).mono fun _ hx => by simp only [count_nil k hx]) .rfl
  | cons j js ih =>
    obtain ⟨hk, hj⟩ := List.forall_mem_cons.mp hpos
    have hj' := hj j List.mem_cons_self
    obtain ⟨hlog, hL, hl⟩ := logs (count_bounds hk)
    have htail := ih hj
    have hcomp := change_scale (α := ℝ) (l := L) (g := mainTerm (j :: js))
      (f := fun x => (Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet j js ∧ (n : ℝ) ≤ x} : ℝ))
      htail (count_tendsto hk) hl
    have hmain := ((single hk).mul ((hlog.inv (tendsto_log_atTop.eventually_gt_atTop 0)).pow
      (j :: js).length)).mul (product_approx hL (j :: js))
    have hm : Approx (fun x => mainTerm (j :: js) (N k x)) (mainTerm (k :: j :: js)) := by
      have e : mainTerm (k :: j :: js) = fun x => mainTerm [k] x * (log x)⁻¹ ^ (j :: js).length *
          ((j :: js).map fun i => weight i x).prod := by
        funext x
        simp only [mainTerm, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, pow_succ, div_eq_mul_inv, mul_inv, inv_pow]
        ring
      rw [e]
      simpa only [mainTerm, div_eq_mul_inv, inv_pow] using hmain
    have h := hcomp.trans hm
    unfold Approx at *
    exact h.congr' ((eventually_ge_atTop 0).mono fun _ hx => by
      simp only [count_cons hk hj' js hx]) .rfl

end AlmostPrimeIndex

open Asymptotics in
/-- **Counting almost primes of iterated almost prime index.** Let $m \ge 1$, let
$k_1, \dots, k_m$ be positive integers, let $N_{k_1 \cdots k_m}$ be the almost prime index set
(for $m = 1$ the $k_1$-almost primes, and for $m \ge 2$ the $k_1$-almost primes whose index in
increasing order, counted from $1$, lies in $N_{k_2 \cdots k_m}$), and for real $x$ let
$N_{k_1 \cdots k_m}(x)$ be the number of its elements $n \le x$. Writing
$M(x) = \frac{x}{(\log x)^m} \prod_{i=1}^m \frac{(\log \log x)^{k_i - 1}}{(k_i - 1)!}$, we have
$N_{k_1 \cdots k_m}(x) - M(x) = O(M(x) / \log \log x)$ as $x \to \infty$.

The paper's displayed exponent $k_1 + \cdots + k_{m-1} k_m - m$ is a typo for
$k_1 + \cdots + k_{m-1} + k_m - m$, as its equivalent product form shows.

Source: Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*,
INTEGERS 24 (2024), Article A99, Theorem 4 (`integers-2024-A99-thm-4`). -/
public theorem almostPrimeIndexSet_count_asymptotic {k : ℕ} {ks : List ℕ}
    (hpos : ∀ i ∈ k :: ks, 1 ≤ i) :
    (fun x : ℝ => (Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet k ks ∧ (n : ℝ) ≤ x} : ℝ) -
        x / Real.log x ^ (ks.length + 1) *
          ((k :: ks).map fun i => Real.log (Real.log x) ^ (i - 1) / (i - 1).factorial).prod)
      =O[atTop] fun x => x / Real.log x ^ (ks.length + 1) *
          ((k :: ks).map fun i => Real.log (Real.log x) ^ (i - 1) / (i - 1).factorial).prod /
          Real.log (Real.log x) :=
  AlmostPrimeIndex.iterate hpos

open Asymptotics in
/-- **Counting almost primes of almost prime index.** Let $j, k \ge 1$ be integers and, for real
$x$, let $N_{jk}(x)$ be the number of $j$-almost primes $n \le x$ whose index in the increasing
enumeration of the $j$-almost primes, counted from $1$, is a $k$-almost prime. Writing
$M(x) = \frac{x \, (\log \log x)^{j+k-2}}{(\log x)^2 \, (j-1)! \, (k-1)!}$, we have
$N_{jk}(x) - M(x) = O(M(x) / \log \log x)$ as $x \to \infty$.

Source: Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*,
INTEGERS 24 (2024), Article A99, Theorem 3 (`integers-2024-A99-thm-3`). -/
public theorem almostPrimeIndexSet_pair_count_asymptotic {j k : ℕ} (hj : 1 ≤ j)
    (hk : 1 ≤ k) :
    (fun x : ℝ => (Set.ncard {n : ℕ | n ∈ almostPrimeIndexSet j [k] ∧ (n : ℝ) ≤ x} : ℝ) -
        x / Real.log x ^ 2 * Real.log (Real.log x) ^ (j + k - 2) /
          ((j - 1).factorial * (k - 1).factorial))
      =O[atTop] fun x => x / Real.log x ^ 2 * Real.log (Real.log x) ^ (j + k - 2) /
          ((j - 1).factorial * (k - 1).factorial) / Real.log (Real.log x) := by
  have h := almostPrimeIndexSet_count_asymptotic (k := j) (ks := [k])
    (by simpa using And.intro hj hk)
  have he : j - 1 + (k - 1) = j + k - 2 := by omega
  simp only [List.length_cons, List.length_nil, zero_add, one_add_one_eq_two, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  have weights (u : ℝ) : u ^ (j - 1) / (j - 1).factorial * (u ^ (k - 1) / (k - 1).factorial) =
      u ^ (j + k - 2) / ((j - 1).factorial * (k - 1).factorial) := by
    rw [div_mul_div_comm, ← pow_add, he]
  simp only [weights] at h
  simpa only [mul_div_assoc] using h

namespace AlmostPrimeIndex

open Filter Topology Finset Real

/-! ### Moments of the prime reciprocal sum -/

private noncomputable def primeMass (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, 1 / (p : ℝ)

private lemma primeMass_mono : Monotone primeMass := fun _ _ h ↦
  sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono h) (fun _ _ _ ↦ by positivity)

private lemma primeMass_bounds : ∃ D : ℝ, ∀ᶠ n : ℕ in atTop,
    |primeMass n - log (log n)| ≤ D := by
  exact ⟨|meisselMertensConstant| + 1, (tendsto_sum_primesLE_one_div_sub_log_log.abs.eventually
    (ge_mem_nhds (by linarith)))⟩

private lemma primeMass_atTop : Tendsto primeMass atTop atTop := by
  obtain ⟨D, hD⟩ := primeMass_bounds
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [hD, (tendsto_log_atTop.comp (tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop)).eventually_ge_atTop (b + D)] with n hn h
  change b + D ≤ log (log n) at h
  linarith [(abs_le.mp hn).1]

/-- Tail integral of `x ^ m * exp (-x)`, given recursively by integration by parts. -/
private noncomputable def gammaTail : ℕ → ℝ → ℝ
  | 0, x => exp (-x)
  | m + 1, x => x ^ (m + 1) * exp (-x) + (m + 1 : ℝ) * gammaTail m x

private lemma gammaTail_zero (m : ℕ) : gammaTail m 0 = m.factorial := by
  induction m with
  | zero => simp [gammaTail]
  | succ m ih => simp [gammaTail, ih, Nat.factorial_succ]

private lemma gammaTail_atTop (m : ℕ) : Tendsto (gammaTail m) atTop (𝓝 0) := by
  induction m with
  | zero => exact tendsto_exp_neg_atTop_nhds_zero
  | succ m ih =>
    simpa [gammaTail] using
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)).add (ih.const_mul (m + 1 : ℝ))

private lemma gammaTail_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (gammaTail m) (-(x ^ m * exp (-x))) x := by
  have he := (hasDerivAt_id' x).neg.exp
  induction m with
  | zero => simpa [gammaTail] using he
  | succ m ih =>
    have h := (((hasDerivAt_id' x).pow (m + 1)).mul he).add (ih.const_mul (m + 1 : ℝ))
    convert h using 1
    · ext y; simp [gammaTail]
    · simp; ring

private lemma gammaTail_step (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ a + 1) :
    gammaTail m a - gammaTail m b ≤ b ^ m * exp (1 - b) * (b - a) := by
  obtain ⟨x, hx, h⟩ := exists_hasDerivAt_eq_slope (gammaTail m) (fun t ↦ -(t ^ m * exp (-t)))
    hab (fun y _ ↦ (gammaTail_deriv m y).continuousAt.continuousWithinAt)
    (fun y _ ↦ gammaTail_deriv m y)
  rw [eq_div_iff (sub_pos.mpr hab).ne'] at h
  calc
    _ = x ^ m * exp (-x) * (b - a) := by linarith
    _ ≤ _ := by
      have hx₀ := ha.trans hx.1.le
      have h₁ : -x ≤ 1 - b := by linarith [hx.1]
      have h₂ := hx.2.le
      have hb₀ := ha.trans hab.le
      gcongr

/-- The increments of `primeMass` are `1 / p` at primes and zero elsewhere. Summing the
mean value bound over these increments produces a factorial, uniformly in the moment. -/
private lemma prime_moment {N : ℕ} {D : ℝ}
    (hD : ∀ n ≥ N, |primeMass n - log (log n)| ≤ D) (m : ℕ) :
    ∃ T ≥ N, (m.factorial : ℝ) / 2 ≤ exp (1 + D + primeMass N) *
      ∑ q ∈ T.primesLE \ N.primesLE, (primeMass q - primeMass N) ^ m * (1 / (q * log q)) := by
  let x (n : ℕ) := primeMass n - primeMass N
  let C := exp (1 + D + primeMass N)
  let f (q : ℕ) := x q ^ m * (1 / (q * log q))
  have hx : Tendsto x atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [primeMass_atTop.eventually_ge_atTop (b + primeMass N)] with n hn
    exact le_sub_iff_add_le.mpr hn
  have hm : (0 : ℝ) < m.factorial := by positivity
  obtain ⟨T, hT, hsmall⟩ := ((eventually_ge_atTop N).and (((gammaTail_atTop m).comp hx).eventually
    (gt_mem_nhds (show 0 < (m.factorial : ℝ) / 2 by positivity)))).exists
  have hsum (t : ℕ) (ht : N ≤ t) : gammaTail m 0 - gammaTail m (x t) ≤
      C * ((∑ q ∈ t.primesLE, f q) - ∑ q ∈ N.primesLE, f q) := by
    induction t, ht using Nat.le_induction with
    | base => simp [x]
    | succ n hn ih =>
      have hnot : n + 1 ∉ n.primesLE := by simp [Nat.mem_primesLE]
      rw [Nat.primesLE_succ]
      split_ifs with hp
      · rw [sum_insert hnot]
        have hq : (1 : ℝ) < ↑(n + 1) := by exact_mod_cast hp.one_lt
        have hlog := log_pos hq
        have hstep : x (n + 1) = 1 / ((n + 1 : ℕ) : ℝ) + x n := by
          simp only [x, primeMass, Nat.primesLE_succ, ite_eq_left hp, sum_insert hnot]
          ring
        have hinc : x (n + 1) - x n = 1 / ((n + 1 : ℕ) : ℝ) := by rw [hstep]; ring
        have h := gammaTail_step m (sub_nonneg.mpr (primeMass_mono hn) : 0 ≤ x n)
          (show x n < x (n + 1) by rw [hstep, lt_add_iff_pos_left]; positivity)
          (by linarith [one_div_le_one_div_of_le zero_lt_one hq.le])
        have hexp : exp (1 - x (n + 1)) ≤ C / log (n + 1 : ℕ) := by
          rw [le_div_iff₀ hlog, ← exp_log hlog, ← exp_add]
          apply exp_le_exp.mpr
          dsimp only [x]
          linarith [(abs_le.mp (hD (n + 1) (by omega))).1]
        have hb : gammaTail m (x n) - gammaTail m (x (n + 1)) ≤ C * f (n + 1) := by
          rw [hinc] at h
          have hx₀ := sub_nonneg.mpr (primeMass_mono (show N ≤ n + 1 by omega))
          change 0 ≤ x (n + 1) at hx₀
          refine h.trans ?_
          calc
            _ ≤ x (n + 1) ^ m * (C / log (n + 1 : ℕ)) * (1 / ((n + 1 : ℕ) : ℝ)) := by gcongr
            _ = _ := by dsimp only [f]; rw [div_mul_eq_div_div]; ring
        linarith
      · have heq : x (n + 1) = x n := by
          simp only [x, primeMass, Nat.primesLE_succ, ite_eq_right hp]
        rwa [heq]
  refine ⟨T, hT, ?_⟩
  rw [sum_sdiff_eq_sub (Nat.primesLE_mono hT)]
  change _ ≤ C * ((∑ q ∈ T.primesLE, f q) - ∑ q ∈ N.primesLE, f q)
  refine le_trans ?_ (hsum T hT)
  rw [gammaTail_zero]
  change gammaTail m (x T) < _ at hsmall
  linarith

/-! ### Products with a prescribed largest prime factor -/

/-- Products of exactly `k` primes at most `q`, allowing repetitions. -/
private def smoothProducts (q : ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | k + 1 => (smoothProducts q k ×ˢ q.primesLE).image fun z ↦ z.1 * z.2

private lemma smooth_spec {q k a : ℕ} (ha : a ∈ smoothProducts q k) :
    Nat.IsAlmostPrime k a ∧ ∀ p : ℕ, p.Prime → p ∣ a → p ≤ q := by
  induction k generalizing a with
  | zero =>
    simp only [smoothProducts, mem_singleton] at ha
    subst a
    exact ⟨Nat.isAlmostPrime_zero_iff.mpr rfl, fun p hp h ↦ (hp.not_dvd_one h).elim⟩
  | succ k ih =>
    obtain ⟨⟨b, r⟩, h, rfl⟩ := mem_image.mp ha
    obtain ⟨hb, hr⟩ := mem_product.mp h
    obtain ⟨hrq, hrp⟩ := Nat.mem_primesLE.mp hr
    refine ⟨(ih hb).1.mul hrp.isAlmostPrime_one, fun p hp hd ↦ ?_⟩
    rcases hp.dvd_mul.mp hd with h | h
    · exact (ih hb).2 p hp h
    · exact (Nat.le_of_dvd hrp.pos h).trans hrq

/-- Inserting one prime counts a product at most once per distinct prime factor. -/
private lemma smooth_step (q k : ℕ) (w : ℕ → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∑ a ∈ smoothProducts q k, ∑ p ∈ q.primesLE, w (a * p) ≤
      (k + 1 : ℝ) * ∑ a ∈ smoothProducts q (k + 1), w a := by
  let s := smoothProducts q k ×ˢ q.primesLE
  let g (z : ℕ × ℕ) := z.1 * z.2
  have hmap : ∀ z ∈ s, g z ∈ smoothProducts q (k + 1) := fun z hz ↦ mem_image_of_mem g hz
  rw [← sum_product' (f := fun a p ↦ w (a * p)),
    ← sum_fiberwise_of_maps_to hmap (fun z ↦ w (g z)), mul_sum]
  refine sum_le_sum fun a ha ↦ ?_
  let t := s.filter (fun z ↦ g z = a)
  have hinj : Set.InjOn Prod.snd (↑t : Set (ℕ × ℕ)) := by
    rintro ⟨b, p⟩ h ⟨c, r⟩ h' (he : p = r)
    subst r
    obtain ⟨hb, hba⟩ := mem_filter.mp h
    have hp := Nat.prime_of_mem_primesLE (mem_product.mp hb).2
    exact Prod.ext (Nat.mul_right_cancel hp.pos (hba.trans (mem_filter.mp h').2.symm)) rfl
  have hsub : t.image Prod.snd ⊆ a.primeFactors := by
    intro p hp
    obtain ⟨⟨b, r⟩, h, rfl⟩ := mem_image.mp hp
    obtain ⟨hb, he⟩ := mem_filter.mp h
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE (mem_product.mp hb).2,
      ?_, (smooth_spec ha).1.1⟩
    rw [← he]
    exact dvd_mul_left _ _
  have hcard : t.card ≤ k + 1 := by
    rw [← card_image_iff.mpr hinj, ← (smooth_spec ha).1.2, ArithmeticFunction.cardFactors_apply]
    exact (card_le_card hsub).trans (List.toFinset_card_le _)
  calc
    _ = ∑ _z ∈ t, w a := sum_congr rfl fun z hz ↦ congrArg w (mem_filter.mp hz).2
    _ = (t.card : ℝ) * w a := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hw a)

private noncomputable def logWeight (n : ℕ) : ℝ := 1 / (n * log n)

private lemma logWeight_nonneg (n : ℕ) : 0 ≤ logWeight n :=
  div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))

/-- The loss from replacing `log n` by `log (n * p)` costs at most eight units of
prime reciprocal mass, independently of the number of factors of `n`. -/
private lemma insert_prime {q n : ℕ} (hq : 1 < q) (hn : q ≤ n) :
    (primeMass q - 8) * logWeight n ≤ ∑ p ∈ q.primesLE, logWeight (n * p) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hq.trans_le hn
  have hl := log_pos hn'
  have hn₀ : (0 : ℝ) < n := by linarith
  have hs : (∑ p ∈ q.primesLE, log p / p) / log n ≤ 8 := by
    rw [div_le_iff₀ hl]
    exact (Nat.sum_primesLE_log_div_le q).trans (by gcongr)
  calc
    _ ≤ (primeMass q - (∑ p ∈ q.primesLE, log p / p) / log n) * logWeight n :=
      mul_le_mul_of_nonneg_right (by linarith) (logWeight_nonneg _)
    _ = ∑ p ∈ q.primesLE, (1 / (p : ℝ) - log p / p / log n) * logWeight n := by
      rw [← sum_mul, sum_sub_distrib, div_eq_mul_inv _ (log n), sum_mul]
      simp only [primeMass, div_eq_mul_inv]
    _ ≤ _ := by
      refine sum_le_sum fun p hp ↦ ?_
      have hp₀ : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
      have hp₁ := log_natCast_nonneg p
      simp only [logWeight, Nat.cast_mul, log_mul hn₀.ne' hp₀.ne']
      field_simp
      nlinarith [sq_nonneg (log p)]

private lemma smooth_weight {q : ℕ} (hq : q.Prime) {x : ℝ}
    (hx : 0 ≤ x) (hbound : x ≤ primeMass q - 8) (k : ℕ) :
    x ^ k * logWeight q ≤ k.factorial * ∑ a ∈ smoothProducts q k, logWeight (a * q) := by
  induction k with
  | zero => simp [smoothProducts]
  | succ k ih =>
    rw [pow_succ', mul_assoc, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    calc
      _ ≤ x * (k.factorial * ∑ a ∈ smoothProducts q k, logWeight (a * q)) := by gcongr
      _ = k.factorial * ∑ a ∈ smoothProducts q k, x * logWeight (a * q) := by
        rw [← mul_sum, mul_left_comm]
      _ ≤ k.factorial * ∑ a ∈ smoothProducts q k, ∑ p ∈ q.primesLE,
          logWeight (a * p * q) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun a ha ↦ ?_) (by positivity)
        have ha₁ := Nat.pos_of_ne_zero (smooth_spec ha).1.1
        refine (mul_le_mul_of_nonneg_right hbound (logWeight_nonneg _)).trans
          ((insert_prime hq.one_lt (Nat.le_mul_of_pos_left q ha₁)).trans ?_)
        exact le_of_eq (sum_congr rfl fun p _ ↦ by rw [mul_right_comm])
      _ ≤ _ := by
        rw [mul_comm (k + 1 : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left (smooth_step q k (fun a ↦ logWeight (a * q))
          (fun _ ↦ logWeight_nonneg _)) (by positivity)

/-! ### Passage to the enumerated sequence -/

/-- Landau's lower bound at the enumerated value. First get `enum j i ≤ i ^ 2` to
compare the two logarithms without losing a power of the iterated logarithm. -/
private lemma enum_estimate {j : ℕ} (hj : 1 ≤ j) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i : ℕ in atTop,
      log (log i) ^ (j - 1) * logWeight i ≤ B * (1 / (enum j i : ℝ)) := by
  obtain ⟨C, hC, h⟩ := (landau_almostPrimeCounting_isEquivalent j hj).symm.isBigO.exists_pos
  let A : ℝ := C * (j - 1).factorial
  have hA : 0 < A := by dsimp [A]; positivity
  have he := enum_strictMono hj
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have ho := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨2 * A, by positivity, ?_⟩
  filter_upwards [he.tendsto_atTop.eventually h.bound,
    (ht.comp he.tendsto_atTop).eventually (ho.bound (inv_pos.mpr hA)),
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp ht)).eventually_ge_atTop 1,
    eventually_ge_atTop 2] with i hi hsmall hi₁ hi₂
  let n : ℝ := enum j i
  have hni : (i : ℝ) ≤ n := Nat.cast_le.mpr (he.id_le i)
  have hi' : (1 : ℝ) < i := by exact_mod_cast (by omega : 1 < i)
  have hli := log_pos hi'
  have hn : 0 < n := by linarith
  have hln := log_pos (hi'.trans_le hni)
  change 1 ≤ log (log i) at hi₁
  have hll : log (log i) ≤ log (log n) := by gcongr
  have hll' := hi₁.trans hll
  have hmain : n * log (log n) ^ (j - 1) ≤ i * (A * log n) := by
    rw [count_enum hj, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hi
    have hden : 0 < ((j - 1).factorial : ℝ) * log n := by positivity
    rw [show (i : ℝ) * (A * log n) = C * i * ((j - 1).factorial * log n) by dsimp [A]; ring,
      ← div_le_iff₀ hden]
    exact (le_abs_self _).trans hi
  have hs : A * log n ≤ √n := by
    change ‖log n‖ ≤ A⁻¹ * ‖n ^ (1 / 2 : ℝ)‖ at hsmall
    rw [← sqrt_eq_rpow, Real.norm_of_nonneg hln.le, Real.norm_of_nonneg (sqrt_nonneg _),
      ← div_eq_inv_mul, le_div_iff₀ hA, mul_comm] at hsmall
    exact hsmall
  have hsqrt : √n ≤ i := by
    apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hn)
    rw [mul_self_sqrt hn.le]
    exact (le_mul_of_one_le_right hn.le (one_le_pow₀ hll')).trans
      (hmain.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)))
  have hlog : log n ≤ 2 * log i := by
    have hl := log_le_log (sqrt_pos.mpr hn) hsqrt
    rw [log_sqrt hn.le] at hl
    linarith
  change _ ≤ 2 * A * (1 / n)
  rw [logWeight]
  have hi₀ : (0 : ℝ) < i := by linarith
  field_simp
  calc
    _ ≤ n * log (log n) ^ (j - 1) := by
      rw [mul_comm n]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hi₁) hll _) hn.le
    _ ≤ i * (A * log n) := hmain
    _ ≤ i * (A * (2 * log i)) := by gcongr
    _ = _ := by ring

private lemma largest_prime_le {q k a p : ℕ} (ha : a ∈ smoothProducts q k)
    (hq : q.Prime) (hp : p.Prime) (hd : p ∣ a * q) : p ≤ q := by
  rcases hp.dvd_mul.mp hd with h | h
  · exact (smooth_spec ha).2 p hp h
  · exact Nat.le_of_dvd hq.pos h

/-- Products belonging to different largest primes are disjoint. Within each block,
the strict monotonicity of the one-based enumeration preserves distinct indices. -/
private lemma blocks_le_tsum {j : ℕ} (hj : 1 ≤ j) (k : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) :
    ∑ q ∈ Q, ∑ a ∈ smoothProducts q k, (1 : ℝ) / enum j (a * q) ≤
      ∑' n : almostPrimeIndexSet j [k + 1], (1 : ℝ) / n := by
  let S := Q.sigma fun q ↦ smoothProducts q k
  let g (z : Σ _q : ℕ, ℕ) := z.2 * z.1
  have hg : ∀ z ∈ S, Nat.IsAlmostPrime (k + 1) (g z) := by
    intro z hz
    obtain ⟨hq, ha⟩ := mem_sigma.mp hz
    exact (smooth_spec ha).1.mul (hQ _ hq).isAlmostPrime_one
  have hinj : Set.InjOn g (↑S : Set (Σ _q : ℕ, ℕ)) := by
    rintro ⟨q, a⟩ hz ⟨p, b⟩ hw (he : a * q = b * p)
    obtain ⟨hq, ha⟩ := mem_sigma.mp hz
    obtain ⟨hp, hb⟩ := mem_sigma.mp hw
    have hq' := hQ _ hq
    have hp' := hQ _ hp
    have heq : q = p := le_antisymm
      (largest_prime_le hb hp' hq' (he ▸ dvd_mul_left q a))
      (largest_prime_le ha hq' hp' (he.symm ▸ dvd_mul_left p b))
    subst p
    rw [Nat.mul_right_cancel hq'.pos he]
  let e : S → almostPrimeIndexSet j [k + 1] := fun z ↦ ⟨enum j (g z), by
    rw [cons_image (j := k + 1) (L := []) (fun _ hi ↦ Nat.pos_of_ne_zero hi.1)]
    exact ⟨g z, hg z z.property, rfl⟩⟩
  have hei : Function.Injective e := fun z w h ↦ Subtype.ext (hinj z.property w.property
    ((enum_strictMono hj).injective (congrArg Subtype.val h)))
  have hs := summable_inv_almostPrimeIndexSet (k := j) (L := [k + 1]) hj (by simp) (by simp)
  refine le_trans ?_ (hs.sum_le_tsum (S.attach.image e) (fun _ _ ↦ by positivity))
  rw [sum_image hei.injOn]
  change _ ≤ ∑ z ∈ S.attach, (1 : ℝ) / enum j (g z.val)
  rw [sum_attach S (fun z ↦ (1 : ℝ) / enum j (g z)), sum_sigma]

private lemma pair_bound {j : ℕ} (hj : 1 ≤ j) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * ((k + 1 : ℕ) : ℝ) ^ (j - 1) ≤
      ∑' n : almostPrimeIndexSet j [k + 1], (1 : ℝ) / n := by
  obtain ⟨B, hB, henum⟩ := enum_estimate hj
  obtain ⟨D, hD⟩ := primeMass_bounds
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hD.and (henum.and
    (primeMass_atTop.eventually_ge_atTop (max D 8))))
  obtain ⟨hND, hN₈⟩ := max_le_iff.mp (hN N le_rfl).2.2
  let C := exp (1 + D + primeMass N)
  have hC : 0 < C := exp_pos _
  refine ⟨1 / (2 * C * B), by positivity, fun k ↦ ?_⟩
  obtain ⟨T, -, hT⟩ := prime_moment (N := N) (D := D) (fun n hn ↦ (hN n hn).1) (k + (j - 1))
  let Q := T.primesLE \ N.primesLE
  have hQ (q : ℕ) (hq : q ∈ Q) := Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1
  let F (q : ℕ) := (primeMass q - primeMass N) ^ (k + (j - 1)) * logWeight q
  have hblock (q : ℕ) (hq : q ∈ Q) : F q ≤
      k.factorial * B * ∑ a ∈ smoothProducts q k, (1 : ℝ) / enum j (a * q) := by
    have hqN : N ≤ q := le_of_not_gt fun h ↦ (mem_sdiff.mp hq).2
      (Nat.mem_primesLE.mpr ⟨h.le, hQ q hq⟩)
    let x := primeMass q - primeMass N
    have hx : 0 ≤ x := sub_nonneg.mpr (primeMass_mono hqN)
    have hx' : x ≤ log (log q) := by
      dsimp only [x]; linarith [(abs_le.mp (hN q hqN).1).2]
    calc
      F q = x ^ (j - 1) * (x ^ k * logWeight q) := by dsimp only [F, x]; rw [pow_add]; ring
      _ ≤ x ^ (j - 1) * (k.factorial * ∑ a ∈ smoothProducts q k, logWeight (a * q)) :=
        mul_le_mul_of_nonneg_left (smooth_weight (hQ q hq) hx (by dsimp [x]; linarith) k)
          (by positivity)
      _ = k.factorial * ∑ a ∈ smoothProducts q k, x ^ (j - 1) * logWeight (a * q) := by
        rw [← mul_sum, mul_left_comm]
      _ ≤ _ := by
        rw [mul_assoc, mul_sum _ _ B]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun a ha ↦ ?_) (by positivity)
        have hqa := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero (smooth_spec ha).1.1)
        have hq₀ : (0 : ℝ) < q := by exact_mod_cast (hQ q hq).pos
        have hl := log_pos (show (1 : ℝ) < q by exact_mod_cast (hQ q hq).one_lt)
        have hx'' : x ≤ log (log (a * q : ℕ)) := hx'.trans (by gcongr)
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hx'' _) (logWeight_nonneg _)).trans
          ((hN _ (hqN.trans hqa)).2.1)
  have hfac : (k.factorial : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (j - 1) ≤
      (k + (j - 1)).factorial := by exact_mod_cast Nat.factorial_mul_pow_le_factorial
  have hsum := sum_le_sum hblock
  rw [← mul_sum] at hsum
  have htotal := hsum.trans (mul_le_mul_of_nonneg_left (blocks_le_tsum hj k Q hQ)
    (by positivity))
  have h := (div_le_div_of_nonneg_right hfac (by norm_num : (0 : ℝ) ≤ 2)).trans
    (hT.trans (mul_le_mul_of_nonneg_left htotal hC.le))
  have hf : (0 : ℝ) < k.factorial := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < C * (k.factorial * B) by positivity)
  rw [← mul_assoc C] at h
  refine le_trans (le_of_eq ?_) h
  field_simp

end AlmostPrimeIndex

/-- **Lower bound for reciprocal sums over almost primes of almost prime index.** A $k$-almost
prime is a positive integer with exactly $k$ prime factors counted with multiplicity. For positive
integers $j$ and $k$ let $N_{jk}$ be the set of $j$-almost primes whose index in the increasing
enumeration of the $j$-almost primes (starting at $1$) is a $k$-almost prime. Fix an integer
$j \ge 1$. There is a real constant $c > 0$ such that
$$
\sum_{n \in N_{jk}} \frac{1}{n} \ge c \, k^{j-1}
$$
for all sufficiently large $k$. Moreover, if $j \ge 2$, then $\sum_{n \in N_{jk}} 1/n \to \infty$
as $k \to \infty$.

Source: Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*,
INTEGERS 24 (2024), Article A99, Theorem 8 (`integers-2024-A99-thm-8`). -/
public theorem tsum_inv_almostPrimeIndexSet_pair_lower_bound {j : ℕ} (hj : 1 ≤ j) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      c * (k : ℝ) ^ (j - 1) ≤ ∑' n : almostPrimeIndexSet j [k], (1 : ℝ) / n) ∧
    (2 ≤ j → Tendsto (fun k : ℕ => ∑' n : almostPrimeIndexSet j [k], (1 : ℝ) / n) atTop atTop) := by
  obtain ⟨c, hc, h⟩ := pair_bound hj
  have hev : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ (j - 1) ≤
      ∑' n : almostPrimeIndexSet j [k], (1 : ℝ) / n := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact h k
  refine ⟨⟨c, hc, hev⟩, fun hj₂ ↦ tendsto_atTop_mono' atTop hev ?_⟩
  exact Tendsto.const_mul_atTop hc ((tendsto_pow_atTop (by omega : j - 1 ≠ 0)).comp
    tendsto_natCast_atTop_atTop)

end MetaMathlibExt
