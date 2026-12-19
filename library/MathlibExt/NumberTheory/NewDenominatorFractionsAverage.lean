/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Denumerable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Averages of new-denominator fraction counts

We use Cassels' representability condition: a reduced denominator must **divide** an earlier
denominator for the fraction to have occurred before. Requiring equality instead can count more
fractions. The proof uses sorted blocks of scaled divisors of squarefree integers.

## References

* P. Erdős, [*Problems and results on diophantine approximations*](https://www.numdam.org/item/CM_1964__16__52_0/),
  Compositio Mathematica **16** (1964), 52–65, definition before (20) and question (21) (not read;
  unverified).
* T. F. Bloom, [*Erdős Problems*, Problem 1000](https://www.erdosproblems.com/1000), attributing
  the affirmative resolution to J. A. Haight, *Metric Diophantine approximation and related
  topics*, PhD thesis. Haight's thesis was not consulted.

Statement provenance: UnsolvedMath Contributors, record UM-30007118 (`EP-1000`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.NumberTheory.NewDenominatorFractionsAverageErdosProblem1000Wanted

/-- `φ_A(k)` for a sequence `n₀ < n₁ < ⋯` of positive integers: the number of `1 ≤ m ≤ n_k` such
that `m / n_k` cannot be written as a fraction with denominator `n_j` for any `j < k`, that is, its
reduced denominator `n_k / gcd(m, n_k)` divides no earlier `n_j`. -/
@[expose] public def newFractionCount (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((Finset.Icc 1 (n k)).filter fun m => ∀ j < k, ¬ (n k / Nat.gcd m (n k)) ∣ n j).card

/-- The average `(1 / N) ∑_{k < N} φ_A(k) / n_k` of the first `N` terms. -/
@[expose] public noncomputable def newFractionAverage (n : ℕ → ℕ) (N : ℕ) : ℝ :=
  (∑ k ∈ Finset.range N, (newFractionCount n k : ℝ) / n k) / N

/-- Erdős Problem 1000: some strictly increasing sequence of positive integers `n₀ < n₁ < ⋯` has
`(1 / N) ∑_{k < N} φ_A(k) / n_k → 0`. -/
@[expose] public def newFractionAverageTendsToZero : Prop :=
  ∃ n : ℕ → ℕ, StrictMono n ∧ 0 < n 0 ∧
    Filter.Tendsto (newFractionAverage n) Filter.atTop (nhds 0)

open Finset Filter
open scoped Topology

noncomputable section

-- Enumerating primes only serves to make block r have exactly 2^r members.
private def primes : ℕ ≃ Nat.Primes := by
  letI := (nonempty_denumerable Nat.Primes).some
  exact (Denumerable.eqv Nat.Primes).symm

private def primeSet (r : ℕ) : Finset ℕ :=
  (range r).map (primes.toEmbedding.trans (Function.Embedding.subtype _))

private theorem prime_of_mem {r p : ℕ} (hp : p ∈ primeSet r) : p.Prime := by
  obtain ⟨i, _, rfl⟩ := mem_map.mp hp
  exact (primes i).property

private def value (t : Finset ℕ) := ∏ p ∈ t, p

private theorem value_pos {r : ℕ} {t : Finset ℕ} (ht : t ⊆ primeSet r) : 0 < value t :=
  prod_pos fun _ hp => (prime_of_mem (ht hp)).pos

private def block (r : ℕ) := (primeSet r).powerset.image value

private theorem value_inj (r : ℕ) : Set.InjOn value ↑(primeSet r).powerset := by
  intro s hs t ht he
  have h (u : Finset ℕ) (hu : u ∈ (primeSet r).powerset) : (value u).primeFactors = u :=
    Nat.primeFactors_prod fun _ hp => prime_of_mem (mem_powerset.mp hu hp)
  rw [← h s hs, he, h t ht]

private theorem card_block (r : ℕ) : (block r).card = 2 ^ r := by
  rw [block, card_image_of_injOn (value_inj r), card_powerset]
  simp [primeSet]

private theorem block_pos {r d : ℕ} (hd : d ∈ block r) : 0 < d := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
  exact value_pos (mem_powerset.mp ht)

private theorem block_le {r d : ℕ} (hd : d ∈ block r) : d ≤ value (primeSet r) := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
  exact Nat.le_of_dvd (value_pos (Subset.rfl : primeSet r ⊆ _))
    (prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp ht))

private theorem div_mem_block {r d p : ℕ} (hd : d ∈ block r) (hp : p.Prime) (hpd : p ∣ d) :
    d / p ∈ block r := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
  have hf := Nat.primeFactors_prod (s := t) fun _ h => prime_of_mem (mem_powerset.mp ht h)
  have hsub := mem_powerset.mp ht
  have hpt : p ∈ t := hf ▸ Nat.mem_primeFactors.mpr ⟨hp, hpd, (value_pos hsub).ne'⟩
  refine mem_image.mpr ⟨t.erase p, mem_powerset.mpr ((erase_subset _ _).trans hsub), ?_⟩
  exact (Nat.div_eq_of_eq_mul_left hp.pos (t.prod_erase_mul id hpt).symm).symm

private def weight (d : ℕ) : ℝ := (d.totient : ℝ) / d

private theorem weight_value {r : ℕ} {t : Finset ℕ} (ht : t ⊆ primeSet r) :
    weight (value t) = ∏ p ∈ t, (1 - (p : ℝ)⁻¹) := by
  have hp := Nat.primeFactors_prod (s := t) fun _ h => prime_of_mem (ht h)
  have h := Nat.totient_eq_mul_prod_factors (value t)
  rw [show (value t).primeFactors = t from hp] at h
  have h' : ((value t).totient : ℝ) = (value t : ℝ) * ∏ p ∈ t, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg (fun q : ℚ => (q : ℝ)) h
  rw [weight, h', mul_div_cancel_left₀ _ (by exact_mod_cast (value_pos ht).ne')]

private def score (r : ℕ) : ℝ := ∏ p ∈ primeSet r, (1 - (2 : ℝ)⁻¹ / p)

private theorem sum_weight (r : ℕ) : ∑ d ∈ block r, weight d = (2 : ℝ) ^ r * score r := by
  rw [block, sum_image (value_inj r)]
  calc
    _ = ∑ t ∈ (primeSet r).powerset, ∏ p ∈ t, (1 - (p : ℝ)⁻¹) :=
      sum_congr rfl fun _ ht => weight_value (mem_powerset.mp ht)
    _ = ∏ p ∈ primeSet r, ((1 - (p : ℝ)⁻¹) + 1) := (prod_add_one _).symm
    _ = ∏ p ∈ primeSet r, (2 * (1 - (2 : ℝ)⁻¹ / p)) := by
      apply prod_congr rfl; intro p _; ring
    _ = _ := by simp [prod_mul_distrib, score, primeSet]

private theorem score_tendsto : Tendsto score atTop (𝓝 0) := by
  have hd : Tendsto (fun r => ∑ i ∈ range r, (1 : ℝ) / (primes i : ℕ)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => by positivity)).mp
      (fun h => Nat.Primes.not_summable_one_div (primes.summable_iff.mp h))
  have hfactor {p : ℕ} (hp : p.Prime) : 0 ≤ 1 - (2 : ℝ)⁻¹ / p := by
    have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0 : ℝ) < p)).mpr (by linarith))
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (hd.const_mul_atTop (by norm_num : (0 : ℝ) < 2⁻¹)))
  apply squeeze_zero (g := fun r => Real.exp (-(2⁻¹ * ∑ i ∈ range r, (1 : ℝ) / (primes i : ℕ))))
  · exact fun r => prod_nonneg fun p hp => hfactor (prime_of_mem (r := r) hp)
  · intro r
    rw [score, primeSet, prod_map, mul_sum, ← sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · exact fun i _ => hfactor (primes i).property
    · intro i _
      change 1 - (2 : ℝ)⁻¹ / (primes i : ℕ) ≤ Real.exp (-(2⁻¹ * (1 / (primes i : ℕ))))
      convert Real.add_one_le_exp (-(2⁻¹ * ((1 : ℝ) / (primes i : ℕ)))) using 1
      ring
  · exact he

-- Place each block strictly above its predecessor, with n(0)=1 before the first block.
private def scale : ℕ → ℕ
  | 0 => 2
  | r + 1 => scale r * value (primeSet r) + 1

private theorem scale_strictMono : StrictMono scale := by
  apply strictMono_nat_of_lt_succ
  intro r
  have hp := value_pos (Subset.rfl : primeSet r ⊆ _)
  change scale r < scale r * value (primeSet r) + 1
  exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ hp)

private theorem scale_ge (r : ℕ) : 2 ≤ scale r := scale_strictMono.monotone (Nat.zero_le r)

private def entry (r : ℕ) := (block r).orderEmbOfFin (card_block r)

private theorem pos_entry (r : ℕ) (i : Fin (2 ^ r)) : 0 < entry r i :=
  block_pos (orderEmbOfFin_mem ..)

private theorem within (k : ℕ) (hk : k ≠ 0) : k - 2 ^ Nat.log 2 k < 2 ^ Nat.log 2 k := by
  have hlo := Nat.pow_log_le_self 2 hk
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  rw [pow_succ] at hhi
  omega

private def atOffset (r j : ℕ) : ℕ :=
  if hj : j < 2 ^ r then scale r * entry r ⟨j, hj⟩ else 0

private def sequence (k : ℕ) : ℕ :=
  if k = 0 then 1 else atOffset (Nat.log 2 k) (k - 2 ^ Nat.log 2 k)

private theorem sequence_zero : sequence 0 = 1 := by simp [sequence]

private theorem sequence_at (r : ℕ) (i : Fin (2 ^ r)) :
    sequence (2 ^ r + i) = scale r * entry r i := by
  have hp : 0 < 2 ^ r := pow_pos (by decide) _
  have hi := i.isLt
  have hlog : Nat.log 2 (2 ^ r + i) = r :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  rw [sequence, ite_eq_right (show 2 ^ r + (i : ℕ) ≠ (0 : ℕ) by omega), hlog,
    Nat.add_sub_cancel_left]
  simp [atOffset]

private theorem exists_index {k : ℕ} (hk : k ≠ 0) : ∃ r, ∃ i : Fin (2 ^ r), k = 2 ^ r + i :=
  ⟨Nat.log 2 k, ⟨_, within k hk⟩, (Nat.add_sub_of_le (Nat.pow_log_le_self 2 hk)).symm⟩

private theorem increasing : StrictMono sequence := by
  intro k l hkl
  obtain ⟨s, j, rfl⟩ := exists_index (show l ≠ 0 by omega)
  rw [sequence_at]
  have hsj : scale s ≤ scale s * entry s j := Nat.le_mul_of_pos_right _ (pos_entry s j)
  by_cases hk : k = 0
  · subst k; rw [sequence_zero]; exact lt_of_lt_of_le (scale_ge s) hsj
  obtain ⟨r, i, rfl⟩ := exists_index hk
  rw [sequence_at]
  rcases lt_trichotomy r s with h | rfl | h
  · calc
      _ ≤ scale r * value (primeSet r) := Nat.mul_le_mul_left _ (block_le (orderEmbOfFin_mem ..))
      _ < scale (r + 1) := Nat.lt_succ_self _
      _ ≤ scale s := scale_strictMono.monotone h
      _ ≤ _ := hsj
  · exact Nat.mul_lt_mul_of_pos_left ((entry r).strictMono (show i < j by omega))
      (by have := scale_ge r; omega)
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show s + 1 ≤ r from h)
    rw [pow_succ] at hpow
    have := j.isLt
    omega

-- A common prime of m and d yields the earlier denominator c * (d / p) in the same block.
private theorem count_bound (r : ℕ) (i : Fin (2 ^ r)) :
    newFractionCount sequence (2 ^ r + i) ≤ (entry r i).totient * (scale r + 1) := by
  let d := entry r i
  let c := scale r
  have hd := pos_entry r i
  have hmem : d ∈ block r := orderEmbOfFin_mem ..
  calc
    _ ≤ ((Ico 1 (1 + c * d)).filter (fun m => d.Coprime m)).card := by
      apply card_le_card
      intro m hm
      obtain ⟨hm, hnew⟩ := mem_filter.mp hm
      rw [sequence_at] at hm hnew
      apply mem_filter.mpr
      refine ⟨by simpa [mem_Icc, mem_Ico, d, c, Nat.add_comm 1] using hm, ?_⟩
      by_contra h
      obtain ⟨p, hp, hpd, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      obtain ⟨j, hj⟩ : ∃ j, entry r j = d / p := by
        have hh := div_mem_block hmem hp hpd
        rw [← Finset.mem_coe, ← (block r).range_orderEmbOfFin (card_block r)] at hh
        exact hh
      have hji : j < i := (entry r).lt_iff_lt.mp (hj ▸ Nat.div_lt_self hd hp.one_lt)
      apply hnew (2 ^ r + j) (by omega)
      rw [sequence_at, hj]
      change c * d / m.gcd (c * d) ∣ c * (d / p)
      rw [← Nat.mul_div_assoc c hpd]
      exact Nat.div_dvd_div_left (Nat.gcd_dvd_right ..)
        (Nat.dvd_gcd hpm (dvd_mul_of_dvd_right hpd _))
    _ ≤ _ := by
      simpa [c, d, Nat.mul_div_cancel _ hd] using Nat.Ico_filter_coprime_le 1 (c * d) hd.ne'

private def term (k : ℕ) : ℝ := newFractionCount sequence k / (sequence k : ℝ)

private theorem term_nonneg (k : ℕ) : 0 ≤ term k := by unfold term; positivity

private theorem term_bound (r : ℕ) (i : Fin (2 ^ r)) :
    term (2 ^ r + i) ≤ 2 * weight (entry r i) := by
  have hd : (0 : ℝ) < entry r i := by exact_mod_cast pos_entry r i
  have hc : (2 : ℝ) ≤ scale r := by exact_mod_cast scale_ge r
  have hn : (newFractionCount sequence (2 ^ r + i) : ℝ) ≤
      (entry r i).totient * ((scale r : ℝ) + 1) := by exact_mod_cast count_bound r i
  rw [term, sequence_at, Nat.cast_mul, weight, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hd]
  have hφ : 0 ≤ ((entry r i).totient : ℝ) := by positivity
  calc
    _ ≤ ((entry r i).totient * ((scale r : ℝ) + 1)) * (entry r i : ℝ) :=
      mul_le_mul_of_nonneg_right hn hd.le
    _ ≤ _ := by
      nlinarith [mul_nonneg (mul_nonneg hφ hd.le) (show 0 ≤ (scale r : ℝ) - 1 by linarith)]

private theorem sum_term_block (r : ℕ) :
    ∑ i ∈ range (2 ^ r), term (2 ^ r + i) ≤ 2 * ((2 : ℝ) ^ r * score r) := by
  rw [← Fin.sum_univ_eq_sum_range, ← sum_weight, mul_sum]
  calc
    _ ≤ ∑ i : Fin (2 ^ r), 2 * weight (entry r i) := sum_le_sum fun i _ => term_bound r i
    _ = _ := by
      rw [← (block r).image_orderEmbOfFin_univ (card_block r),
        sum_image ((block r).orderEmbOfFin (card_block r)).injective.injOn]
      rfl

private def prefixSum (N : ℕ) : ℝ := ∑ k ∈ range N, term k

private theorem prefixMono : Monotone prefixSum :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) (fun k _ _ => term_nonneg k)

-- After level R the cost of a complete block is at most η times its length. Bounding a partial
-- block by its full cost loses at most a factor of two, since the endpoints are powers of two.
private theorem prefix_estimate {η : ℝ} (hη : 0 ≤ η) {R : ℕ}
    (hR : ∀ r ≥ R, 2 * score r ≤ η) (r : ℕ) (hr : R ≤ r) :
    prefixSum (2 ^ r) ≤ prefixSum (2 ^ R) + η * (2 : ℝ) ^ r := by
  induction r, hr using Nat.le_induction with
  | base => have := mul_nonneg hη (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) R); linarith
  | succ r hr ih =>
    have hh := sum_term_block r
    have hb := mul_le_mul_of_nonneg_right (hR r hr) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r)
    rw [show (2 : ℕ) ^ (r + 1) = 2 ^ r + 2 ^ r by rw [pow_succ]; omega, prefixSum, sum_range_add]
    change prefixSum (2 ^ r) + _ ≤ _
    rw [pow_succ]
    linarith

private theorem average_tendsto : Tendsto (newFractionAverage sequence) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (score_tendsto.eventually_lt_const (by linarith : 0 < ε / 8))
  have ht : Tendsto (fun N : ℕ => prefixSum (2 ^ R) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually_lt_const (by linarith : 0 < ε / 2))
  refine ⟨max K (2 ^ R), fun N hN => ?_⟩
  have hN₁ := le_trans (le_max_left K (2 ^ R)) hN
  have hN₂ := le_trans (le_max_right K (2 ^ R)) hN
  have hpos : 0 < N := lt_of_lt_of_le (pow_pos (by decide) _) hN₂
  have hpos' : (0 : ℝ) < N := by exact_mod_cast hpos
  let r := Nat.log 2 N
  have hr : R ≤ r := (Nat.le_log_iff_pow_le (by decide) hpos.ne').mpr hN₂
  have hsmall : (2 : ℝ) ^ r ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hpos.ne'
  have hend := prefix_estimate (by linarith : 0 ≤ ε / 4) (R := R)
    (fun s hs => by have := hR s hs; linarith) (r + 1) (by omega)
  have hprefix := prefixMono (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hfront := (div_lt_iff₀ hpos').mp (hK N hN₁)
  have havg : 0 ≤ newFractionAverage sequence N :=
    div_nonneg (sum_nonneg fun k _ => term_nonneg k) hpos'.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg havg]
  change prefixSum N / N < ε
  apply (div_lt_iff₀ hpos').mpr
  change prefixSum N ≤ prefixSum (2 ^ (r + 1)) at hprefix
  have hcombined := hprefix.trans hend
  rw [pow_succ] at hcombined
  nlinarith [mul_le_mul_of_nonneg_left hsmall hε.le]

/--
**New-denominator fractions become rare on average along some sequence (representability form).**
Some strictly increasing sequence $n_0 < n_1 < \cdots$ of positive integers has
$\frac1N \sum_{k < N} \varphi_A(k)/n_k \to 0$ as $N \to \infty$, where for a sequence
$n_0, n_1, \dots$ of positive integers and a natural number $k$, $\varphi_A(k)$ is the number
of $m \in \{1, \dots, n_k\}$ such that $m/n_k$ cannot be written with denominator $n_j$ for any
$j < k$: the reduced denominator $n_k/\gcd(m, n_k)$ divides no $n_j$ with $j < k$.

This proves [Erdős Problem 1000](new-fraction-average-tends-to-zero.md) in the original
representability formulation of Erdős's paper (the definition preceding (20)) (not read;
unverified).

Source: T. F. Bloom, Erdős Problems, Problem #1000, https://www.erdosproblems.com/1000 (page read 10
December 2026; states the problem with the reduced denominator required to differ from every earlier
$n_j$, not in the representability formulation used here; notes that Haight proved that such a
sequence exists, contrary to Erdős's expectation).

Source: P. Erdős, Problems and results on diophantine approximations, Compositio Math. 16 (1964),
52–65, definition preceding (20), https://www.numdam.org/item/CM_1964__16__52_0/.
-/
public theorem newFractionAverageTendsToZero_holds : newFractionAverageTendsToZero :=
  ⟨sequence, increasing, by simp [sequence_zero], average_tendsto⟩

end

end MathlibExt.NumberTheory.NewDenominatorFractionsAverageErdosProblem1000Wanted
