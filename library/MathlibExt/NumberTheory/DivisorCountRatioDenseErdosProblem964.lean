/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ratios of consecutive divisor counts are dense (Erdős Problem 964)

For `n ≥ 1`, write `τ(n)` for `n.divisors.card`. Every open interval with endpoints
`0 < a < b` contains a value of `τ(n + 1) / τ(n)`. This is a density statement only.

## References

* [T. F. Bloom, *Erdős Problems* (Problem #964, status PROVED (LEAN), accessed
  2026-11-29)][bloomErdos964] (not read; unverified).
* [S. Eberhard, *Ratios of consecutive values of the divisor function*, arXiv:2505.00727,
  2025 (abstract)][eberhard2025ratios] (not read; unverified).
* [S. Eberhard, *Ratios of consecutive values of the divisor function*, J. Number Theory
  281 (2026) (pp. 426–428)][eberhard2026ratios] (not read; unverified).
  [Open-access copy](https://wrap.warwick.ac.uk/id/eprint/194323/) (not read; unverified).
* UnsolvedMath record UM-30007101 (`EP-964`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0
  (not read; unverified).
* Original comparison with the formal-conjectures statement `ErdosProblems/964.lean`
  (`erdos_964`, equivalent; no code imported) (not read; unverified).
-/

/-!
## Two linear forms with similar divisor counts
-/

namespace Nat.DivisorRatios

open Finset Real Filter

private theorem small_divisors {m N : ℕ} (hm : 0 < m) (h : m ≤ N * N) :
    m.divisors.card ≤ 2 * ((Icc 1 N).filter (· ∣ m)).card := by
  let S := (Icc 1 N).filter (· ∣ m)
  have hsub : m.divisors ⊆ S ∪ S.image (m / ·) := by
    intro d hd
    have hdv := Nat.dvd_of_mem_divisors hd
    have hdpos := Nat.pos_of_mem_divisors hd
    by_cases hle : d ≤ N
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hdpos, hle⟩, hdv⟩)
    have hq : m / d ≤ N := by
      by_contra! hq
      exact h.not_gt (by simpa [Nat.div_mul_cancel hdv] using
        Nat.mul_lt_mul_of_lt_of_lt hq (lt_of_not_ge hle))
    have hp := Nat.div_pos (Nat.le_of_dvd hm hdv) hdpos
    exact mem_union_right _ (mem_image.mpr ⟨m / d,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, hq⟩, Nat.div_dvd_of_dvd hdv⟩,
      Nat.div_div_self hdv hm.ne'⟩)
  exact (card_le_card hsub).trans ((card_union_le ..).trans
    (by rw [two_mul]; exact Nat.add_le_add le_rfl Finset.card_image_le))

private theorem count_class {a b : ℕ} (hab : a.Coprime b) (N d : ℕ) :
    ((range N).filter (fun t => d ∣ a + b * t)).card ≤ N / d + 1 := by
  refine card_le_card_of_injOn (fun t => t / d) ?_ ?_ |>.trans_eq (card_range (N / d + 1))
  · intro t ht
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (mem_filter.mp ht).1).le))
  intro t ht s hs he
  obtain ⟨_, ht⟩ := mem_filter.mp ht
  obtain ⟨_, hs⟩ := mem_filter.mp hs
  have hdb : d.Coprime b := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpb
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt
      ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hpb t)).mpr (hpd.trans ht)) hpb) hab
  have hmod : t ≡ s [MOD d] := Nat.ModEq.cancel_left_of_coprime hdb <|
    Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) <|
      (Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hs).symm
  change t / d = s / d at he
  change t % d = s % d at hmod
  exact (Nat.mod_add_div t d).symm.trans (by rw [he, hmod, Nat.mod_add_div])

private theorem sum_tau_le {a b N : ℕ} (hab : a.Coprime b) (ha : 0 < a)
    (haN : a ≤ N) (hbN : b ≤ N) :
    (∑ t ∈ range N, ((a + b*t).divisors.card : ℝ)) ≤ 2 * N * (2 + Real.log N) := by
  have hpart (t : ℕ) (ht : t ∈ range N) :
      ((a + b*t).divisors.card : ℝ) ≤
        2 * ∑ d ∈ Icc 1 N, (if d ∣ a + b*t then (1 : ℝ) else 0) := by
    rw [← Nat.cast_one (R := ℝ)]
    simp only [← Nat.cast_zero (R := ℝ), ← Nat.cast_ite, ← Nat.cast_sum]
    rw [← card_filter]
    have h : a + b*t ≤ N*N := calc
      _ ≤ N + N*t := Nat.add_le_add haN (Nat.mul_le_mul_right t hbN)
      _ = N*(t+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (mem_range.mp ht)
    exact_mod_cast small_divisors (by omega) h
  have hclass (d : ℕ) (_hd : d ∈ Icc 1 N) :
      (∑ t ∈ range N, (if d ∣ a + b*t then (1 : ℝ) else 0)) ≤ N * (d : ℝ)⁻¹ + 1 := by
    simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [← div_eq_mul_inv]
    exact (Nat.cast_le.mpr (count_class hab N d)).trans (by
      rw [Nat.cast_add, Nat.cast_one]; exact add_le_add_left Nat.cast_div_le _)
  calc
    _ ≤ _ := sum_le_sum hpart
    _ = 2 * ∑ d ∈ Icc 1 N, ∑ t ∈ range N, (if d ∣ a + b*t then (1 : ℝ) else 0) := by
      rw [← mul_sum, sum_comm]
    _ ≤ 2 * ∑ d ∈ Icc 1 N, ((N : ℝ) * (d : ℝ)⁻¹ + 1) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hclass) (by norm_num)
    _ = 2 * (N * (harmonic N : ℝ) + N) := by
      rw [sum_add_distrib, ← mul_sum, harmonic_eq_sum_Icc]
      simp [Nat.card_Icc]
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (Nat.cast_nonneg (α := ℝ) N)
      linarith

private theorem close_pair {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε)
    (u : Fin k → ℝ) (hu : ∀ i, 0 ≤ u i) (hub : ∀ i, u i < k * (ε / 2)) :
    ∃ i j : Fin k, i < j ∧ |u j - u i| < ε := by
  let f (i : Fin k) := ⌊u i / ε⌋₊
  have hm : Set.MapsTo f ↑(univ : Finset (Fin k)) ↑(range (k - 1)) := by
    intro i _
    apply mem_range.mpr
    rw [show f i = ⌊u i / ε⌋₊ from rfl, Nat.floor_lt (div_nonneg (hu i) he.le),
      div_lt_iff₀ he, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [hub i]
  obtain ⟨i, _, j, _, hne, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp; omega : #(range (k-1)) < #(univ : Finset (Fin k))) hm
  have step (a b : Fin k) (heq : f a = f b) : u a - u b < ε := by
    have l : (f b : ℝ) * ε ≤ u b := (le_div_iff₀ he).mp (Nat.floor_le (div_nonneg (hu b) he.le))
    have r : u a < ((f a : ℝ) + 1) * ε := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one _)
    rw [heq] at r
    linarith
  have hij := step i j h
  have hji := step j i h.symm
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact ⟨i, j, hl, abs_lt.mpr ⟨by linarith, hji⟩⟩
  · exact ⟨j, i, hl, abs_lt.mpr ⟨by linarith, hij⟩⟩

/-- For fixed `d : ℕ` and `ε > 0`, take `k` sufficiently large and `k` forms `a i + b i * t`
with coprime natural coefficients at most `2^(k^d)` and `0 < a i`. At some natural `t`, two
distinct indices give divisor counts whose logarithms differ by less than `ε`. -/
private theorem eventually_close_pair (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ a b : Fin k → ℕ, (∀ i, (a i).Coprime (b i)) → (∀ i, 0 < a i) →
      (∀ i, a i ≤ 2^(k^d)) → (∀ i, b i ≤ 2^(k^d)) →
      ∃ (t : ℕ) (i j : Fin k), i < j ∧
        |Real.log ((a j + b j*t).divisors.card : ℝ) -
          Real.log ((a i + b i*t).divisors.card : ℝ)| < ε := by
  have H := tendsto_pow_const_div_const_pow_of_one_lt (d+1)
    (Real.one_lt_exp_iff.mpr (by positivity : 0 < ε/2))
  filter_upwards [eventually_ge_atTop 2, H.eventually_lt_const (by norm_num : (0 : ℝ) < 1/6)]
    with k hk h a b hc ha hA hB
  let N := 2^(k^d)
  have hn : 0 < N := by unfold N; positivity
  let T (t : ℕ) (i : Fin k) : ℝ := (a i + b i*t).divisors.card
  have Hsum : (∑ t ∈ range N, ∑ i, T t i) ≤
      ∑ _t ∈ range N, (k : ℝ) * (2 * (2 + Real.log N)) := by
    rw [sum_comm]
    refine (sum_le_sum (fun i _ => sum_tau_le (hc i) (ha i) (hA i) (hB i))).trans_eq ?_
    simp only [N, sum_const, card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  obtain ⟨t, _, ht⟩ := Finset.exists_le_of_sum_le (nonempty_range_iff.mpr hn.ne') Hsum
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hlog : Real.log N ≤ (k : ℝ)^d := by
    simp only [N, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    apply mul_le_of_le_one_right (by positivity)
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hb : (k : ℝ) * (2 * (2 + Real.log N)) < Real.exp (k * (ε / 2)) := by
    rw [Real.exp_nat_mul]
    change (k : ℝ) ^ (d + 1) / Real.exp (ε / 2) ^ k < 1/6 at h
    rw [div_lt_iff₀ (by positivity), pow_succ] at h
    have Hk : 1 ≤ (k : ℝ)^d := one_le_pow₀ hk'
    nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_left Hk (Nat.cast_nonneg k)]
  have ht' (i : Fin k) : 1 ≤ T t i := by
    have hp : 0 < a i + b i*t := Nat.add_pos_left (ha i) _
    unfold T
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hp.ne'⟩ :
      1 ≤ (a i + b i*t).divisors.card)
  refine ⟨t, close_pair hk he (fun i => Real.log (T t i))
    (fun i => Real.log_nonneg (ht' i)) ?_⟩
  intro i
  apply (Real.log_lt_iff_lt_exp (zero_lt_one.trans_le (ht' i))).mpr
  exact lt_of_le_of_lt (single_le_sum (f := T t) (fun j _ => zero_le_one.trans (ht' j))
    (mem_univ i)) (lt_of_le_of_lt ht hb)

end Nat.DivisorRatios

/-!
## Separating prime factors of differences

In `separate`, the modulus `T` must be divisible by every prime at most `k`, the number of shifts.
-/

open Finset

namespace Nat.DivisorRatios

variable {k d e x y : ℕ}

/-- A bound of `k ^ d` bits, allowing the upper endpoint. -/
private abbrev Fits (k d x : ℕ) : Prop := x ≤ 2^(k ^ d)

private theorem Fits.down (h : Fits k d x) (h' : y ≤ x) : Fits k d y := le_trans h' h

private theorem Fits.up (h : Fits k d x) (hk : 2 ≤ k) (h' : d ≤ e) : Fits k e x :=
  le_trans h (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) h'))

private theorem Fits.small (h : x ≤ k ^ d) : Fits k d x :=
  le_trans h (Nat.lt_two_pow_self).le

private theorem Fits.mul (hx : Fits k d x) (hy : Fits k d y) (hk : 2 ≤ k) :
    Fits k (d+1) (x*y) := by
  unfold Fits at *
  refine (Nat.mul_le_mul hx hy).trans ?_
  rw [← pow_add, pow_succ k, ← mul_two]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hk)

private theorem Fits.add (hx : Fits k d x) (hy : Fits k d y) (hk : 2 ≤ k) :
    Fits k (d+1) (x+y) := by
  have h : 2 ≤ 2^(k ^ d) := Nat.one_lt_two_pow (pow_ne_zero _ (by omega))
  apply Fits.down (Fits.mul (x := 2) h (y := 2^(k ^ d)) le_rfl hk)
  rw [two_mul]
  exact Nat.add_le_add hx hy

private theorem Fits.pow (hx : Fits k d x) (hy : y ≤ k ^ e) : Fits k (d+e) (x^y) := by
  unfold Fits at *
  refine (Nat.pow_le_pow_left hx y).trans ?_
  rw [← pow_mul, pow_add k]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hy)

private theorem Fits.prod {ι : Type} [Fintype ι] {f : ι → ℕ} (hf : ∀ i, Fits k d (f i))
    (hc : Fintype.card ι ≤ k ^ e) : Fits k (d+e) (∏ i, f i) := by
  apply Fits.down (Fits.pow (x := 2^(k ^ d)) (d := d) le_rfl hc)
  simpa using (Finset.prod_le_prod (s := univ) (f := f) (g := fun _ => 2^(k ^ d))
    (fun i _ => show f i ≤ 2^(k ^ d) from hf i))

private theorem Fits.factors (h : Fits k d x) (hp : 0 < x) : x.primeFactors.card ≤ k ^ d := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  have hl : 2^x.primeFactors.card ≤ ∏ p ∈ x.primeFactors, p := by
    simpa using (Finset.prod_le_prod (s := x.primeFactors) (f := fun _ => 2) (g := id)
      (fun _ hi => (Nat.prime_of_mem_primeFactors hi).two_le))
  exact hl.trans ((Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd x)).trans h)

/-- An ordered pair of distinct positions, smaller first. -/
private abbrev Edge (k : ℕ) := {ij : Fin k × Fin k // ij.1 < ij.2}

private theorem card_edge_le (k : ℕ) : Fintype.card (Edge k) ≤ k^2 := by
  simpa [sq] using Fintype.card_subtype_le (fun ij : Fin k × Fin k => ij.1 < ij.2)

/-- For `L > 0` and a finite type `ι`, there are distinct primes `p i` indexed by `ι` with
`L < p i ≤ L * 2 ^ Fintype.card ι` for every `i`. -/
private theorem fresh_primes {ι : Type} [Fintype ι] (L : ℕ) (hl : L ≠ 0) :
    ∃ p : ι → ℕ, Function.Injective p ∧ ∀ i, (p i).Prime ∧ L < p i ∧
      p i ≤ L * 2^Fintype.card ι := by
  let f := Fintype.equivFin ι
  choose p hp hlo hhi using fun i : ι =>
    Nat.exists_prime_lt_and_le_two_mul (L * 2^(f i).val) (by positivity)
  have step (i : ι) : p i ≤ L * 2^((f i).val + 1) := by
    rw [pow_succ]; exact (hhi i).trans_eq (by ring)
  have hlt (i j : ι) (h : f i < f j) : p i < p j := by
    exact lt_of_le_of_lt ((step i).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) h))) (hlo j)
  refine ⟨p, fun i j h => f.injective (le_antisymm ?_ ?_), fun i => ⟨hp i, ?_, ?_⟩⟩
  · exact le_of_not_gt fun H => (hlt j i H).ne h.symm
  · exact le_of_not_gt fun H => (hlt i j H).ne h
  · exact lt_of_le_of_lt (Nat.le_mul_of_pos_right L (by positivity)) (hlo i)
  · exact (step i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (f i).isLt))

/-- Simultaneous congruences to prime power moduli. -/
private theorem residues {ι : Type} [Fintype ι] {p : ι → ℕ} (hi : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (l : ℕ) (r : ι → ℕ) :
    ∃ b : ℕ, b < (∏ i, p i ^ l) ∧ ∀ i, b ≡ r i [MOD p i ^ l] := by
  have hn : ∀ i ∈ (univ : Finset ι), p i ^ l ≠ 0 := fun i _ => pow_ne_zero _ (hp i).ne_zero
  have hc : (↑(univ : Finset ι) : Set ι).Pairwise (fun i j => Nat.Coprime (p i^l) (p j^l)) :=
    fun i _ j _ hne => Nat.coprime_pow_primes _ _ (hp i) (hp j) (hi.ne hne)
  exact ⟨(Nat.chineseRemainderOfFinset r _ _ hn hc).val,
    Nat.chineseRemainderOfFinset_lt_prod r _ hn hc,
    fun i => (Nat.chineseRemainderOfFinset r _ _ hn hc).prop i (mem_univ i)⟩

/-- Any prime divisor of a product of prime powers is one of the bases. -/
private theorem prime_of_prod {ι : Type} [Fintype ι] {p : ι → ℕ} (hp : ∀ i, (p i).Prime)
    {q l : ℕ} (hq : q.Prime) (hd : q ∣ ∏ i, p i ^ l) : ∃ i, q = p i := by
  by_contra! h
  exact (hq.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
    ((Nat.coprime_primes hq (hp i)).mpr (h i)).pow_right l)) hd

/-- The difference associated with an edge in a list of increasing shifts. -/
private abbrev gap (b : Fin k → ℕ) (u : Edge k) : ℕ := b u.val.2 - b u.val.1

private theorem gap_pos {b : Fin k → ℕ} (hb : StrictMono b) (u : Edge k) : 0 < gap b u :=
  Nat.sub_pos_of_lt (hb u.property)

private theorem gap_mod {b : Fin k → ℕ} (hb : StrictMono b) (u : Edge k) (m : ℕ) :
    m ∣ gap b u ↔ b u.val.1 ≡ b u.val.2 [MOD m] := (Nat.modEq_iff_dvd' (hb u.property).le).symm

private theorem avoid {T D : ℕ} (hT : 0 < T) (hD : 0 < D) :
    ∃ C : ℕ, C < T * D ∧ C ≡ 1 [MOD T] ∧ ∀ p : ℕ, p.Prime → ¬p ∣ T → p ∣ D → p ∣ C := by
  let s := D.primeFactors.filter (fun p => ¬p ∣ T)
  let A := ∏ p ∈ s, p
  have ha : A ∣ D := (Finset.prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd D)
  have hc : T.Coprime A := Nat.Coprime.prod_right fun p hp =>
    ((Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).coprime_iff_not_dvd.mpr
      (mem_filter.mp hp).2).symm
  let c := Nat.chineseRemainder hc 1 0
  exact ⟨c, (Nat.chineseRemainder_lt_mul hc 1 0 hT.ne' (ne_zero_of_dvd_ne_zero hD.ne' ha))
    |>.trans_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd hD ha)), c.prop.1, fun p hp hpt hpd =>
      (Finset.dvd_prod_of_mem id (show p ∈ s from mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, hD.ne'⟩, hpt⟩)).trans
        (Nat.modEq_zero_iff_dvd.mp c.prop.2)⟩

private def width (u : Edge k) : ℕ := u.val.2.val - u.val.1.val

private theorem width_pos (u : Edge k) : 0 < width u := Nat.sub_pos_of_lt u.property

private theorem width_le (u : Edge k) : width u ≤ k := (Nat.sub_le ..).trans u.val.2.isLt.le

private theorem resolve {T C : ℕ} {g : Edge k → ℕ} {p : ℕ} (hp : p.Prime)
    (hnt : ¬p ∣ T) (hk : k < p) (u v : Edge k)
    (hu : p ∣ C * g u + T * width u) (hv : p ∣ C * g v + T * width v) :
    ¬p ∣ C ∧ g u * width v ≡ g v * width u [MOD p] := by
  have hnc : ¬p ∣ C := by
    intro h
    have hd := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left h (g u))).mpr hu
    exact hk.not_ge ((Nat.le_of_dvd (width_pos u) ((hp.dvd_mul.mp hd).resolve_left hnt)).trans
      (width_le u))
  refine ⟨hnc, Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hnc) ?_⟩
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (T * width u * width v))
  apply Nat.ModEq.trans (b := 0)
  · rw [← mul_assoc, ← add_mul]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hu _)
  · rw [mul_right_comm T, ← mul_assoc, ← add_mul]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hv _)).symm

/-- Let `k ≥ 2` and `1 < T ≤ 2^(k^10)`, with every prime at most `k` dividing `T`.
For `k` residues below `T`, suppose that for every two distinct edges `u, v` some prime
`p > k` dividing `T` makes the endpoints of `u` congruent but not those of `v`.
There are strictly increasing positive representatives at most `2^(k^22)` such that no prime
not dividing `T` divides the differences of two distinct edges. -/
private theorem separate (hk : 2 ≤ k) {T : ℕ} (hT : 1 < T) (ht : Fits k 10 T)
    (hs : ∀ p : ℕ, p.Prime → ¬p ∣ T → k < p)
    (b : Fin k → ℕ) (hb : ∀ i, b i < T)
    (dist : ∀ u v : Edge k, u ≠ v → ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ T ∧
      b u.val.1 ≡ b u.val.2 [MOD p] ∧ ¬ b v.val.1 ≡ b v.val.2 [MOD p]) :
    ∃ a : Fin k → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧ (∀ i, Fits k 22 (a i)) ∧
      (∀ i, a i ≡ b i [MOD T]) ∧ ∀ p : ℕ, p.Prime → ¬p ∣ T →
        ∀ u v, p ∣ gap a u → p ∣ gap a v → u = v := by
  let r (i : Fin k) := T * (i.val + 1) + b i
  have hr : StrictMono r := by
    intro i j hij
    have h : i.val + 1 ≤ j.val := hij
    have H := Nat.mul_le_mul_left T h
    unfold r
    have := hb i
    nlinarith
  have hrm (i : Fin k) : r i ≡ b i [MOD T] := Nat.ModEq.modulus_mul_add
  let g := gap r
  let cross (u v : Edge k) := g u * width v
  have hne (u v : Edge k) (huv : u ≠ v) : cross u v ≠ cross v u := by
    obtain ⟨p, hp, hkp, hpt, he, hn⟩ := dist u v huv
    have hdiv (w : Edge k) : p ∣ g w ↔ b w.val.1 ≡ b w.val.2 [MOD p] := by
      rw [show g w = gap r w from rfl, gap_mod hr]
      have hl := (hrm w.val.1).of_dvd hpt
      have hh := (hrm w.val.2).of_dvd hpt
      exact ⟨fun h => hl.symm.trans (h.trans hh), fun h => hl.trans (h.trans hh.symm)⟩
    intro h
    have hd : p ∣ cross v u := h ▸ dvd_mul_of_dvd_left ((hdiv u).mpr he) (width v)
    exact hkp.not_ge ((Nat.le_of_dvd (width_pos u)
      ((hp.dvd_mul.mp hd).resolve_left (mt (hdiv v).mp hn))).trans (width_le u))
  let part (w : Edge k × Edge k) := max 1 (cross w.1 w.2 - cross w.2 w.1)
  let D := ∏ w, part w
  have hD : 0 < D := Finset.prod_pos fun w _ => lt_of_lt_of_le zero_lt_one (le_max_left ..)
  obtain ⟨C, hc, hc1, havoid⟩ := avoid (by omega : 0 < T) hD
  let a (i : Fin k) := C * r i + T * (i.val + 1)
  have ha : StrictMono a := fun _ _ hij => Nat.add_lt_add_of_le_of_lt
    (Nat.mul_le_mul_left _ (hr hij).le) (Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hij)
      (by omega))
  refine ⟨a, ha, fun i => by unfold a; positivity, ?_, ?_, ?_⟩
  · have hsmall : Fits k 10 k := (Fits.small (le_of_eq (pow_one k).symm)).up hk (by decide)
    have hrb (i : Fin k) : Fits k 12 (r i) :=
      (ht.mul (hsmall.down i.isLt) hk).add ((ht.down (hb i).le).up hk (by decide)) hk
    have hcr (u v : Edge k) : Fits k 13 (cross u v) :=
      ((hrb u.val.2).down (Nat.sub_le _ (r u.val.1))).mul
        ((hsmall.down (width_le v)).up hk (by decide)) hk
    have hd : Fits k 17 D := by
      refine Fits.prod (d := 13) (e := 4) (fun w => ?_) ?_
      · exact max_le (Nat.one_le_pow _ _ (by decide))
          ((hcr w.1 w.2).down (Nat.sub_le ..))
      · rw [Fintype.card_prod, show k^4 = k^2 * k^2 by ring]
        exact Nat.mul_le_mul (card_edge_le k) (card_edge_le k)
    have hC : Fits k 18 C := (((ht.up hk (by decide)).mul hd hk).down hc.le)
    intro i
    exact ((hC.mul ((hrb i).up hk (by decide)) hk).add
      ((ht.mul (hsmall.down i.isLt) hk).up hk (by decide)) hk).up hk (by decide)
  · intro i
    unfold a
    rw [add_comm]
    exact Nat.ModEq.modulus_mul_add.trans (by simpa using hc1.mul (hrm i))
  intro p hp hnt u v hu hv
  have formula (w : Edge k) : gap a w = C * g w + T * width w := by
    have h := hr w.property
    have h' : w.val.1.val < w.val.2.val := w.property
    simp only [gap, a, g, width, Nat.mul_sub]
    have h₁ := Nat.mul_le_mul_left C h.le
    have h₂ := Nat.mul_le_mul_left T h'.le
    rw [mul_add T, mul_add T, mul_one]
    omega
  rw [formula] at hu hv
  obtain ⟨hnc, he⟩ := resolve hp hnt (hs p hp hnt) u v hu hv
  have aux (s t : Edge k) (hl : cross s t < cross t s)
      (hm : cross s t ≡ cross t s [MOD p]) : False := by
    apply hnc (havoid p hp hnt _)
    have H : part (t, s) = cross t s - cross s t := max_eq_right (Nat.sub_pos_of_lt hl)
    exact ((Nat.modEq_iff_dvd' hl.le).mp hm).trans (H ▸ Finset.dvd_prod_of_mem part
      (mem_univ (t, s)))
  by_contra h
  exact (lt_or_gt_of_ne (hne u v h)).elim (fun hl => aux u v hl he) (fun hl => aux v u hl he.symm)

end Nat.DivisorRatios

/-!
## Local conditions for ratios of divisor counts
-/

open Finset

namespace Nat.DivisorRatios

variable {k p l : ℕ} {ι : Type} [Fintype ι]

/-- Logarithmic contribution of an exponent to the divisor count. -/
private noncomputable def weight (s : ℕ) := Real.log ((s : ℝ) + 1)

/-- Change in the log ratio at a prime when cancelling the common prime power. -/
private noncomputable def gain (s t : ℕ) :=
  weight (t - s) - weight (s - t) - (weight t - weight s)

@[simp] private theorem gain_self (s : ℕ) : gain s s = 0 := by simp [gain]
@[simp] private theorem gain_zero (s : ℕ) : gain s 0 = 0 := by simp [gain]
@[simp] private theorem zero_gain (s : ℕ) : gain 0 s = 0 := by simp [gain]

/-- The local data for a translated list. At this prime the gcd of every pair has exactly
the valuation of its difference. -/
private structure Local (a : Fin k → ℕ) (p l r : ℕ) (v : Fin k → ℕ) : Prop where
  bound : ∀ i, v i < l
  value : ∀ i y, y ≡ r [MOD p ^ l] → (a i + y).factorization p = v i
  diff : ∀ u : Edge k, (gap a u).factorization p = min (v u.val.1) (v u.val.2)

/-- A system of local data covering all prime factors of every difference. -/
private structure System (a : Fin k → ℕ) (P : ι → ℕ) (l : ℕ) (r : ι → ℕ)
    (v : ι → Fin k → ℕ) : Prop where
  prime : ∀ z, (P z).Prime
  inj : Function.Injective P
  cover : ∀ u : Edge k, ∀ p ∈ (gap a u).primeFactors, ∃ z, p = P z
  cond : ∀ z, Local a (P z) l (r z) (v z)

/-- A translation can take one specified entry to any residue modulo a positive modulus. -/
private theorem translate_to (n m c : ℕ) (hm : 0 < m) : ∃ r : ℕ, n + r ≡ c [MOD m] := by
  refine ⟨m - n % m + c, ?_⟩
  rw [← add_assoc]
  have h : n ≡ n % m [MOD m] := (Nat.mod_mod _ _).symm
  have h' := h.add_right (m - n % m)
  rw [Nat.add_sub_of_le (Nat.mod_lt _ hm).le] at h'
  simpa using (h'.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl m))).add_right c

private theorem val_congr {a b : ℕ} (hp : p.Prime) (hb : b ≠ 0) (h : a ≡ b [MOD p ^ l])
    (hl : b.factorization p < l) : a.factorization p = b.factorization p := by
  have H : ¬ p ^ (b.factorization p + 1) ∣ a := by
    rw [h.dvd_iff (pow_dvd_pow _ hl), hp.pow_dvd_iff_le_factorization hb]
    omega
  have ha : a ≠ 0 := fun he => H (by rw [he]; exact dvd_zero _)
  rw [hp.pow_dvd_iff_le_factorization ha] at H
  have hle := (hp.pow_dvd_iff_le_factorization ha).mp
    ((h.dvd_iff (pow_dvd_pow _ hl.le)).mpr (Nat.ordProj_dvd _ _))
  omega

private theorem val_pow {a v : ℕ} (hp : p.Prime) (h : a ≡ p ^ v [MOD p ^ l]) (hl : v < l) :
    a.factorization p = v := by
  have H : (p ^ v).factorization p = v := by simp [Nat.factorization_pow, hp.factorization]
  exact (val_congr hp (pow_ne_zero v hp.ne_zero) h (H.trans_lt hl)).trans H

private theorem exists_edge_of_congruent {a : Fin k → ℕ} (ha : StrictMono a) {i j : Fin k}
    (hij : i ≠ j) (he : a i ≡ a j [MOD p]) : ∃ u : Edge k, p ∣ gap a u ∧
      ((u.val.1 = i ∧ u.val.2 = j) ∨ (u.val.1 = j ∧ u.val.2 = i)) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨⟨(i, j), h⟩, (gap_mod ha _ p).mpr he, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨(j, i), h⟩, (gap_mod ha _ p).mpr he.symm, Or.inr ⟨rfl, rfl⟩⟩

private theorem other_prime {a : Fin k → ℕ} (ha : StrictMono a) (hp : p.Prime)
    (h2 : 2 < p) (u : Edge k) (hd : p ∣ gap a u) (hl : (gap a u).factorization p < l)
    (hu : ∀ w, p ∣ gap a w → w = u) :
    ∃ r v, Local a p l r v ∧ ∀ w : Edge k, gain (v w.val.1) (v w.val.2) = 0 := by
  let i := u.val.1
  let j := u.val.2
  let d := gap a u
  let v (b : Fin k) := if b = i ∨ b = j then d.factorization p else 0
  have dpos : d ≠ 0 := (gap_pos ha u).ne'
  obtain ⟨r, hr⟩ := translate_to (a i) (p ^ l) d (by have := hp.pos; positivity)
  have val (b : Fin k) (y : ℕ) (hy : y ≡ r [MOD p ^ l]) :
      (a b + y).factorization p = v b := by
    have hi := (hy.add_left (a i)).trans hr
    by_cases hbi : b = i
    · rw [hbi, show v i = d.factorization p by simp [v]]
      exact val_congr hp dpos hi hl
    by_cases hbj : b = j
    · rw [hbj, show v j = d.factorization p by simp [v]]
      have hj : a j + y ≡ 2*d [MOD p ^ l] := by
        have hj : a j = d + a i := (Nat.sub_add_cancel (ha u.property).le).symm
        rw [hj, add_assoc, two_mul]
        exact hi.add_left _
      have H : (2*d).factorization p = d.factorization p := by
        rw [Nat.factorization_mul (by decide) dpos, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_lt h2, zero_add]
      exact (val_congr hp (by positivity) hj (H.trans_lt hl)).trans H
    simp only [v, hbi, hbj, or_self, ↓reduceIte]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have h1 := (hi.dvd_iff (dvd_pow_self p (by omega : l ≠ 0))).mpr hd
    have he := Nat.ModEq.add_right_cancel (Nat.ModEq.refl y)
      ((Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr h1).symm)
    obtain ⟨w, hw, hw'⟩ := exists_edge_of_congruent ha hbi he
    rw [hu w hw] at hw'
    exact hw'.elim (fun H => hbi H.1.symm) (fun H => hbj H.2.symm)
  have split (w : Edge k) : w = u ∨ v w.val.1 = 0 ∨ v w.val.2 = 0 := by
    by_contra! h
    have hij : i < j := u.property
    have hw := w.property
    unfold v at h
    split_ifs at h with h₁ h₂ <;> try omega
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> try omega
    exact h.1 (Subtype.ext (Prod.ext h₁ h₂))
  refine ⟨r, v, ⟨fun b => ?_, val, fun w => ?_⟩, fun w => ?_⟩
  · unfold v; split <;> exact (by change d.factorization p < l at hl; omega)
  · by_cases h : w = u
    · subst w; simp [v, i, j, d]
    rw [Nat.factorization_eq_zero_of_not_dvd (mt (hu w) h)]
    rcases (split w).resolve_left h with H|H <;> simp [H]
  · rcases split w with rfl|H|H
    · simp [v, i, j]
    · simp [H]
    · simp [H]

private theorem different_values {a : Fin k → ℕ} (ha : StrictMono a) (hp : p.Prime)
    (hpos : ∀ i, 0 < a i) (u : Edge k)
    (hne : (a u.val.1).factorization p ≠ (a u.val.2).factorization p) :
    (gap a u).factorization p =
      min ((a u.val.1).factorization p) ((a u.val.2).factorization p) := by
  let i := u.val.1
  let j := u.val.2
  let m := min ((a i).factorization p) ((a j).factorization p)
  have hd := hp.pow_dvd_iff_le_factorization (k := m) (gap_pos ha u).ne'
  have H (b : Fin k) (n : ℕ) := hp.pow_dvd_iff_le_factorization (k := n) (hpos b).ne'
  apply le_antisymm _ (hd.mp (Nat.dvd_sub ((H j m).mpr (min_le_right ..))
    ((H i m).mpr (min_le_left ..))))
  by_contra! h
  have hdiv := (hp.pow_dvd_iff_le_factorization (gap_pos ha u).ne').mpr
    (show m+1 ≤ (gap a u).factorization p from h)
  have he : m+1 ≤ (a i).factorization p ↔ m+1 ≤ (a j).factorization p := by
    rw [← H, ← H]
    exact ((gap_mod ha u _).mp hdiv).dvd_iff dvd_rfl
  change (a i).factorization p ≠ (a j).factorization p at hne
  unfold m at he
  omega

private def residue (p : ℕ) (v : Fin k → ℕ) (i : Fin k) :=
  if v i = 0 then i.val + 1 else p ^ v i

private theorem collision {v : Fin k → ℕ} (h : ∀ i, v i = 0 → k < p) {i j : Fin k}
    (hij : i ≠ j) : residue p v i ≡ residue p v j [MOD p] ↔ v i ≠ 0 ∧ v j ≠ 0 := by
  have H (b : Fin k) (hb : v b ≠ 0) : p ^ v b ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ hb)
  have H' (b : Fin k) (hb : v b = 0) : b.val + 1 < p := lt_of_le_of_lt b.isLt (h b hb)
  unfold residue
  split_ifs with hi hj hj
  · exact iff_of_false (fun he => hij (Fin.ext (Nat.succ.inj
      (he.eq_of_lt_of_lt (H' _ hi) (H' _ hj))))) (fun hh => hh.1 hi)
  · exact iff_of_false (fun he => (Nat.succ_ne_zero _)
      ((he.trans (H _ hj)).eq_of_lt_of_lt (H' _ hi) (by have := h i hi; omega)))
      (fun hh => hh.1 hi)
  · exact iff_of_false (fun he => (Nat.succ_ne_zero _)
      ((he.symm.trans (H _ hi)).eq_of_lt_of_lt (H' _ hj) (by have := h j hj; omega)))
      (fun hh => hh.2 hj)
  · exact iff_of_true ((H _ hi).trans (H _ hj).symm) ⟨hi, hj⟩

private theorem preset_local {a : Fin k → ℕ} (ha : StrictMono a) (hpos : ∀ i, 0 < a i)
    (hp : p.Prime) {v : Fin k → ℕ} (h : ∀ i, v i = 0 → k < p) (hv : ∀ i, v i < l)
    (hd : ∀ i j, i < j → v i = v j → v i = 0)
    (hm : ∀ i, a i ≡ residue p v i [MOD p ^ l]) {L : ℕ} (hl : l ≤ L) :
    Local a p L 0 v := by
  have val (i : Fin k) (x : ℕ) (he : x ≡ a i [MOD p ^ l]) : x.factorization p = v i := by
    have hx := he.trans (hm i)
    unfold residue at hx
    split_ifs at hx with hi
    · rw [hi]
      apply Nat.factorization_eq_zero_of_not_dvd
      have h' := hv i
      rw [hx.dvd_iff (dvd_pow_self _ (by omega : l ≠ 0))]
      exact fun hdiv => (h i hi).not_ge ((Nat.le_of_dvd (Nat.succ_pos _) hdiv).trans i.isLt)
    · exact val_pow hp hx (hv i)
  refine ⟨fun i => (hv i).trans_le hl, fun i y hy => val i _ ?_, fun u => ?_⟩
  · simpa using (hy.of_dvd (pow_dvd_pow p hl)).add_left (a i)
  have hv' (i : Fin k) := val i (a i) (Nat.ModEq.refl _)
  by_cases he : v u.val.1 = v u.val.2
  · have hi := hd _ _ u.property he
    rw [hi, zero_min]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hg
    have hdvd : p ∣ p^l := dvd_pow_self _ (Nat.ne_of_gt (by have := hv u.val.1; omega))
    have H := ((hm _).of_dvd hdvd).symm.trans (((gap_mod ha u p).mp hg).trans
      ((hm _).of_dvd hdvd))
    exact ((collision h u.property.ne).mp H).1 hi
  · rw [← hv', ← hv']
    exact different_values ha hp hpos u (by rwa [hv', hv'])

/-- Target exponents at the designated primes. At a given prime the positive exponents must
be distinct; zero exponents are allowed only at the large primes. Any two edges can be distinguished
by a large prime supported on both ends of the first, but not both ends of the second. -/
private structure Pattern (k : ℕ) (P : ι → ℕ) (v : ι → Fin k → ℕ) : Prop where
  prime : ∀ z, (P z).Prime
  inj : Function.Injective P
  small : ∀ p : ℕ, p.Prime → p ≤ k → ∃ z, p = P z
  bound : ∀ z i, v z i < k+1
  large : ∀ z i, v z i = 0 → k < P z
  distinct : ∀ z i j, i < j → v z i = v z j → v z i = 0
  privatePair : ∀ u w : Edge k, u ≠ w → ∃ z, k < P z ∧ v z u.val.1 ≠ 0 ∧
    v z u.val.2 ≠ 0 ∧ ¬(v z w.val.1 ≠ 0 ∧ v z w.val.2 ≠ 0)

private theorem shifts (hk : 2 ≤ k) {P : ι → ℕ} {v : ι → Fin k → ℕ} (pat : Pattern k P v)
    {T : ℕ} (hT : T = ∏ z, P z ^ (k + 1)) (ht : Fits k 10 T) :
    ∃ a : Fin k → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧ (∀ i, Fits k 22 (a i)) ∧
      (∀ z, Local a (P z) (k^26) 0 (v z)) ∧ ∀ p : ℕ, p.Prime → ¬p ∣ T →
        ∀ u w, p ∣ gap a u → p ∣ gap a w → u = w := by
  have hdiv (z : ι) : P z ^ (k + 1) ∣ T := hT.symm ▸ dvd_prod_of_mem _ (mem_univ z)
  have hdiv' (z : ι) : P z ∣ T := (dvd_pow_self _ (Nat.succ_ne_zero _)).trans (hdiv z)
  have hs (p : ℕ) (hp : p.Prime) (hn : ¬p ∣ T) : k < p := by
    by_contra! h
    obtain ⟨z, rfl⟩ := pat.small p hp h
    exact hn (hdiv' z)
  have hpos : 0 < T := by
    rw [hT]; exact prod_pos fun i _ => pow_pos (pat.prime i).pos _
  have h1 : 1 < T := by
    obtain ⟨z, hz⟩ := pat.small 2 Nat.prime_two hk
    have H := Nat.le_of_dvd hpos (hdiv' z)
    omega
  choose b hb hres using fun i =>
    residues pat.inj pat.prime (k + 1) (fun z => residue (P z) (v z) i)
  have hm (z : ι) (u : Edge k) : b u.val.1 ≡ b u.val.2 [MOD P z] ↔
      v z u.val.1 ≠ 0 ∧ v z u.val.2 ≠ 0 := by
    have H (i : Fin k) := (hres i z).of_dvd (dvd_pow_self (P z) (Nat.succ_ne_zero k))
    rw [← collision (pat.large z) u.property.ne]
    exact ⟨fun h => (H _).symm.trans (h.trans (H _)), fun h => (H _).trans (h.trans (H _).symm)⟩
  obtain ⟨a, ha, ha', hsize, hmod, hsep⟩ := separate hk h1 ht hs b
    (fun i => (hb i).trans_eq hT.symm) (fun u w hn => by
      obtain ⟨z, hz, hi, hj, hn⟩ := pat.privatePair u w hn
      exact ⟨P z, pat.prime z, hz, hdiv' z, (hm z u).mpr ⟨hi, hj⟩, mt (hm z w).mp hn⟩)
  refine ⟨a, ha, ha', hsize, fun z => preset_local ha ha' (pat.prime z) (pat.large z)
    (pat.bound z) (pat.distinct z) (fun i => ((hmod i).of_dvd (hdiv z)).trans (hres i z)) ?_, hsep⟩
  exact le_trans (show k+1 ≤ k^2 by nlinarith) (Nat.pow_le_pow_right (by omega) (by decide))

/-- Complete a pattern to a system, without changing the total gain on any edge. -/
private theorem complete_pattern (hk : 2 ≤ k) {P : ι → ℕ} {v : ι → Fin k → ℕ}
    (pat : Pattern k P v) (hc : Fintype.card ι ≤ k ^ 4) (hP : ∀ z, Fits k 4 (P z)) :
    ∃ (κ : Type) (_ : Fintype κ) (a : Fin k → ℕ) (Q r : κ → ℕ) (w : κ → Fin k → ℕ),
      StrictMono a ∧ (∀ i, 0 < a i) ∧ (∀ i, Fits k 22 (a i)) ∧
      Fintype.card κ ≤ k ^ 25 ∧ (∀ z, Fits k 24 (Q z)) ∧ System a Q (k ^ 26) r w ∧
      ∀ i j, (∑ z, gain (w z i) (w z j)) = ∑ z, gain (v z i) (v z j) := by
  classical
  let T := ∏ z, P z ^ (k + 1)
  have ht : Fits k 10 T := Fits.prod (d := 6) (e := 4) (fun z =>
    (hP z).pow (e := 2) (by nlinarith)) hc
  obtain ⟨a, ha, ha', hsize, hl, hsep⟩ := shifts hk pat (T := T) rfl ht
  let D := ∏ u, gap a u
  have hd : Fits k 24 D := Fits.prod (d := 22) (e := 2)
    (fun u => (hsize u.val.2).down (Nat.sub_le ..)) (card_edge_le k)
  have hdpos : 0 < D := prod_pos fun u _ => gap_pos ha u
  let S := D.primeFactors.filter (fun p => ¬p ∣ T)
  have hdiv (z : ι) : P z ∣ T := (dvd_pow_self _ (Nat.succ_ne_zero k)).trans
    (dvd_prod_of_mem _ (mem_univ z))
  have prime (s : S) : Nat.Prime s.val := Nat.prime_of_mem_primeFactors (mem_filter.mp s.prop).1
  have hnt (s : S) : ¬s.val ∣ T := (mem_filter.mp s.prop).2
  have hrest (s : S) : ∃ r w, Local a s.val (k ^ 26) r w ∧
      ∀ i j, gain (w i) (w j) = 0 := by
    have hg : ∃ u, s.val ∣ gap a u := by
      by_contra! h
      exact ((prime s).coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun u _ =>
        (prime s).coprime_iff_not_dvd.mpr (h u))) (Nat.dvd_of_mem_primeFactors
          (mem_filter.mp s.prop).1)
    obtain ⟨u, hu⟩ := hg
    have h2 : 2 < s.val := by
      by_contra! h
      obtain ⟨z, hz⟩ := pat.small _ (prime s) (h.trans hk)
      exact hnt s (hz.symm ▸ hdiv z)
    have hbound : (gap a u).factorization s.val < k ^ 26 := by
      have H := Nat.factorization_le_of_le_pow (show gap a u ≤ s.val ^ (k ^ 22) from
        le_trans ((hsize u.val.2).down (Nat.sub_le ..)) (Nat.pow_le_pow_left h2.le _))
      exact lt_of_le_of_lt H ((Nat.pow_lt_pow_iff_right hk).mpr (by decide))
    obtain ⟨r, w, H, h⟩ := other_prime ha (prime s) h2 u hu hbound
      (fun t ht => hsep _ (prime s) (hnt s) t u ht hu)
    refine ⟨r, w, H, fun i j => ?_⟩
    rcases lt_trichotomy i j with hlt|rfl|hgt
    · exact h ⟨(i, j), hlt⟩
    · exact gain_self _
    · have hh : gain (w j) (w i) = 0 := h ⟨(j, i), hgt⟩
      unfold gain at *; linarith
  choose R W hloc hzero using hrest
  let Q : ι ⊕ S → ℕ := Sum.elim P Subtype.val
  let w := Sum.elim v W
  refine ⟨ι ⊕ S, inferInstance, a, Q, Sum.elim (fun _ => 0) R, w, ha, ha', hsize, ?_, ?_,
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_coe]
    have hs : S.card ≤ k ^ 24 := (card_filter_le ..).trans (hd.factors hdpos)
    have hi := hc.trans (Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 4 ≤ 24))
    rw [show k^25 = k^24*k by ring]
    nlinarith
  · rintro (z|s)
    · exact (hP z).up hk (by decide)
    · exact hd.down (Nat.le_of_mem_primeFactors (mem_filter.mp s.prop).1)
  · rintro (z|s)
    · exact pat.prime z
    · exact prime s
  · have hn (z : ι) (s : S) : P z ≠ s.val := fun he => hnt s (he ▸ hdiv z)
    rintro (z|s) (z'|s') H
    · exact congrArg Sum.inl (pat.inj H)
    · exact (hn z s' H).elim
    · exact (hn z' s H.symm).elim
    · exact congrArg Sum.inr (Subtype.ext H)
  · intro u p hp
    by_cases h : p ∣ T
    · obtain ⟨z, hz⟩ := prime_of_prod pat.prime (Nat.prime_of_mem_primeFactors hp) h
      exact ⟨Sum.inl z, hz⟩
    · have h' : p ∈ D.primeFactors := Nat.primeFactors_mono
        (dvd_prod_of_mem _ (mem_univ u)) hdpos.ne' hp
      exact ⟨Sum.inr ⟨p, mem_filter.mpr ⟨h', h⟩⟩, rfl⟩
  · rintro (z|s)
    · exact hl z
    · exact hloc s
  · intro i j
    simp [Fintype.sum_sum_type, w, hzero]

end Nat.DivisorRatios

/-!
## Balancing the fixed factors
-/

open Finset

namespace Nat.DivisorRatios

variable {k : ℕ} {ι : Type} [Fintype ι] {a : Fin k → ℕ} {P r : ι → ℕ}
  {v : ι → Fin k → ℕ}

private def copyAt (i : Fin k) (b : ℕ) (t : Fin k) := if t = i then b else 0

private theorem copy_local {p l b : ℕ} (ha : StrictMono a) (ha' : ∀ i, 0 < a i)
    (hp : p.Prime) (hbig : ∀ i, a i < p) (i : Fin k) (hb : b < l) :
    ∃ r, Local a p l r (copyAt i b) := by
  have hpos := hp.pos
  by_cases h : b = 0
  · subst b
    refine ⟨0, fun j => ?_, fun j y hy => ?_, fun u => ?_⟩
    · simpa [copyAt] using hb
    · simp only [copyAt, ite_self]
      apply Nat.factorization_eq_zero_of_not_dvd
      have he : a j + y ≡ a j [MOD p] := by
        simpa using (hy.of_dvd (dvd_pow_self _ hb.ne')).add_left (a j)
      rw [he.dvd_iff dvd_rfl]
      exact fun hd => (hbig j).not_ge (Nat.le_of_dvd (ha' j) hd)
    · rw [Nat.factorization_eq_zero_of_lt ((Nat.sub_le ..).trans_lt (hbig u.val.2))]
      simp [copyAt]
  obtain ⟨R, hR⟩ := translate_to (a i) (p ^ l) (p ^ b) (by positivity)
  refine ⟨R, fun t => ?_, fun t y hy => ?_, fun u => ?_⟩
  · unfold copyAt; split <;> omega
  · have hi := (hy.add_left (a i)).trans hR
    by_cases ht : t = i
    · subst t; simpa [copyAt] using val_pow hp hi hb
    rw [show copyAt i b t = 0 by simp [copyAt, ht]]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hd' := (hi.dvd_iff (dvd_pow_self p (by omega : l ≠ 0))).mpr (dvd_pow_self _ h)
    have hm := Nat.ModEq.add_right_cancel (Nat.ModEq.refl y)
      ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hd').symm)
    exact ht (ha.injective (hm.eq_of_lt_of_lt (hbig _) (hbig _)))
  · rw [Nat.factorization_eq_zero_of_lt ((Nat.sub_le ..).trans_lt (hbig u.val.2))]
    have hn := u.property.ne
    unfold copyAt
    split_ifs <;> simp_all

private abbrev Copies (k : ℕ) (ι : Type) := Fin k × Fin k × ι

private def extra (v : ι → Fin k → ℕ) (s : Copies k ι) :=
  copyAt s.1 (if s.2.1 = s.1 then 0 else v s.2.2 s.2.1)

omit [Fintype ι] in
private theorem extra_gain (s : Copies k ι) (u : Edge k) :
    gain (extra v s u.val.1) (extra v s u.val.2) = 0 := by
  have h := u.property.ne
  unfold extra copyAt
  split_ifs <;> simp_all

private theorem extra_weight (v : ι → Fin k → ℕ) (i : Fin k) :
    (∑ z : ι ⊕ Copies k ι, weight (Sum.elim v (extra v) z i)) =
      ∑ j, ∑ z, weight (v z j) := by
  have hzero : weight 0 = 0 := by simp [weight]
  have H (s t : Fin k) (z : ι) : weight (extra v (s, t, z) i) =
      if i = s then (if t = s then 0 else weight (v z t)) else 0 := by
    simp only [extra, copyAt]; split_ifs <;> simp [hzero]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, H]
  rw [sum_eq_single i]
  · rw [← sum_erase_add univ (fun j => ∑ z, weight (v z j)) (mem_univ i), add_comm]
    congr 1
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp only [ite_true, sum_const_zero, add_zero]
    exact sum_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
  · intro j _ hji; simp [Ne.symm hji]
  · simp

/-- Extend a system by disjoint prime powers so each entry has the same total fixed weight. -/
private theorem balance (hk : 2 ≤ k) (ha : StrictMono a) (ha' : ∀ i, 0 < a i)
    (hsize : ∀ i, Fits k 22 (a i)) (hc : Fintype.card ι ≤ k ^ 25)
    (hp : ∀ z, Fits k 24 (P z)) (sys : System a P (k ^ 26) r v) :
    ∃ (κ : Type) (_ : Fintype κ) (Q R : κ → ℕ) (w : κ → Fin k → ℕ),
      Fintype.card κ ≤ k ^ 28 ∧ (∀ z, Fits k 28 (Q z)) ∧ System a Q (k ^ 26) R w ∧
      (∀ i j, (∑ z, weight (w z i)) = ∑ z, weight (w z j)) ∧
      ∀ u : Edge k, (∑ z, gain (w z u.val.1) (w z u.val.2)) =
        ∑ z, gain (v z u.val.1) (v z u.val.2) := by
  classical
  let L := 2 ^ (k ^ 24)
  obtain ⟨q, hq, H⟩ := fresh_primes (ι := Copies k ι) L (by unfold L; positivity)
  have hbig (s : Copies k ι) (i : Fin k) : a i < q s :=
    lt_of_le_of_lt ((hsize i).up hk (by decide : 22 ≤ 24)) (H s).2.1
  have cond (s : Copies k ι) : ∃ b, Local a (q s) (k ^ 26) b (extra v s) := by
    apply copy_local ha ha' (H s).1 (hbig s)
    have := (sys.cond s.2.2).bound s.2.1
    split <;> omega
  choose b hb using cond
  have hcard : Fintype.card (Copies k ι) ≤ k ^ 27 := by
    simp only [Copies, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)).trans_eq (by ring)
  refine ⟨ι ⊕ Copies k ι, inferInstance, Sum.elim P q, Sum.elim r b, Sum.elim v (extra v),
    ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, fun i j => (extra_weight v i).trans (extra_weight v j).symm, ?_⟩
  · rw [Fintype.card_sum, show k^28 = k^27*k by ring]
    have Hc := hc.trans (Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 25 ≤ 27))
    nlinarith
  · rintro (z|s)
    · exact (hp z).up hk (by decide)
    · have hL : Fits k 24 L := le_rfl
      exact (((hL.up hk (by decide : 24 ≤ 27)).mul
        (Nat.pow_le_pow_right (by decide) hcard) hk).down (H s).2.2)
  · rintro (z|s)
    · exact sys.prime z
    · exact (H s).1
  · have hn (z : ι) (s : Copies k ι) : P z ≠ q s := (lt_of_le_of_lt (hp z) (H s).2.1).ne
    rintro (z|s) (z'|s') h
    · exact congrArg Sum.inl (sys.inj h)
    · exact (hn z s' h).elim
    · exact (hn z' s h.symm).elim
    · exact congrArg Sum.inr (hq h)
  · intro u p h
    obtain ⟨z, hz⟩ := sys.cover u p h
    exact ⟨Sum.inl z, hz⟩
  · rintro (z|s)
    · exact sys.cond z
    · exact hb s
  · intro u
    simp [Fintype.sum_sum_type, extra_gain]

end Nat.DivisorRatios

/-!
## Passing from exponent patterns to consecutive integers
-/

open Finset Filter

namespace Nat.DivisorRatios

variable {k l : ℕ} {ι : Type} [Fintype ι] {a : Fin k → ℕ} {P r : ι → ℕ}
  {v : ι → Fin k → ℕ}

private noncomputable def score (x : ℕ) := Real.log (x.divisors.card : ℝ)

private theorem score_sum {x : ℕ} (hx : 0 < x) {s : Finset ℕ} (hs : x.primeFactors ⊆ s) :
    score x = ∑ p ∈ s, weight (x.factorization p) := by
  unfold score weight
  rw [Nat.card_divisors hx.ne', Nat.cast_prod, Real.log_prod]
  · simp only [Nat.cast_add, Nat.cast_one]
    apply sum_subset hs
    intro p _ hn
    have h : x.factorization p = 0 := by
      by_contra! h
      exact hn (by simpa using (Finsupp.mem_support_iff.mpr h))
    simp [h]
  · intro p _; positivity

private theorem score_div {x d g : ℕ} (hx : 0 < x) (hd : d ∣ x) (hg : g ∣ x)
    (hi : Function.Injective P) (hd' : ∀ p ∈ d.primeFactors, ∃ z, p = P z)
    (hg' : ∀ p ∈ g.primeFactors, ∃ z, p = P z) (he : ∀ z, g.factorization (P z) =
      x.factorization (P z)) : score (x/d) - score (x/g) =
      ∑ z, weight (x.factorization (P z) - d.factorization (P z)) := by
  classical
  let s := x.primeFactors ∪ univ.image P
  have aux {m : ℕ} (hm : m ∣ x) : score (x/m) =
      ∑ p ∈ s, weight (x.factorization p - m.factorization p) := by
    have h := Nat.div_pos (Nat.le_of_dvd hx hm) (Nat.pos_of_dvd_of_pos hm hx)
    rw [score_sum h ((Nat.primeFactors_mono (Nat.div_dvd_of_dvd hm) hx.ne').trans
      (show x.primeFactors ⊆ s from subset_union_left))]
    simp only [Nat.factorization_div hm, Finsupp.tsub_apply]
  rw [aux hd, aux hg, ← sum_sub_distrib]
  let f (p : ℕ) := weight (x.factorization p - d.factorization p) -
    weight (x.factorization p - g.factorization p)
  have hsub : ∑ p ∈ univ.image P, f p = ∑ p ∈ s, f p := by
    apply sum_subset (show univ.image P ⊆ s from subset_union_right)
    intro p _ hn
    have H (m : ℕ) (h : ∀ p ∈ m.primeFactors, ∃ z, p = P z) : m.factorization p = 0 := by
      by_contra! he
      obtain ⟨z, rfl⟩ := h p (by simpa using (Finsupp.mem_support_iff.mpr he))
      exact hn (mem_image_of_mem _ (mem_univ _))
    simp [f, H d hd', H g hg']
  rw [← hsub, sum_image hi.injOn]
  exact sum_congr rfl fun z _ => by simp [f, he, weight]

private theorem edge_score {M y : ℕ} (sys : System a P l r v) (ha : StrictMono a)
    (hp : ∀ i, 0 < a i) (hm : M = ∏ z, P z ^ l) (hy : ∀ z, y ≡ r z [MOD P z ^ l])
    (hb : ∀ i j, (∑ z, weight (v z i)) = ∑ z, weight (v z j)) (u : Edge k) :
    ∃ n : ℕ, 1 ≤ n ∧ score (n+1) - score n =
      score ((a u.val.2 + y) / (a u.val.2 + y).gcd M) -
      score ((a u.val.1 + y) / (a u.val.1 + y).gcd M) +
      ∑ z, gain (v z u.val.1) (v z u.val.2) := by
  let x (i : Fin k) := a i + y
  let i := u.val.1
  let j := u.val.2
  let d := gap a u
  have hd : 0 < d := gap_pos ha u
  have hm' : 0 < M := hm.symm ▸ prod_pos fun z _ => pow_pos (sys.prime z).pos _
  have hx (t : Fin k) : 0 < x t := Nat.add_pos_left (hp t) _
  have hv (t : Fin k) (z : ι) : (x t).factorization (P z) = v z t :=
    (sys.cond z).value t y (hy z)
  have hdiff (z : ι) : d.factorization (P z) = min (v z i) (v z j) := (sys.cond z).diff u
  have hdvd (t : Fin k) (ht : t = i ∨ t = j) : d ∣ x t := by
    apply (Nat.factorization_le_iff_dvd hd.ne' (hx t).ne').mp
    intro p
    by_cases h : p ∈ d.primeFactors
    · obtain ⟨z, rfl⟩ := sys.cover u p h
      rw [hdiff, hv]
      rcases ht with rfl | rfl
      · exact min_le_left ..
      · exact min_le_right ..
    · have H : d.factorization p = 0 := by
        by_contra! he
        exact h (by simpa using (Finsupp.mem_support_iff.mpr he))
      rw [H]; exact Nat.zero_le _
  have H (t : Fin k) (ht : t = i ∨ t = j) :
      score (x t / d) - score (x t / (x t).gcd M) =
        ∑ z, weight (v z t - min (v z i) (v z j)) := by
    have hg (z : ι) : ((x t).gcd M).factorization (P z) = (x t).factorization (P z) := by
      rw [Nat.factorization_gcd (hx t).ne' hm'.ne', Finsupp.inf_apply, inf_eq_left]
      rw [hv]
      exact ((sys.cond z).bound t).le.trans
        (((sys.prime z).pow_dvd_iff_le_factorization hm'.ne').mp
          (hm.symm ▸ dvd_prod_of_mem _ (mem_univ z)))
    have cover (p : ℕ) (h : p ∈ ((x t).gcd M).primeFactors) : ∃ z, p = P z := by
      apply prime_of_prod (l := l) sys.prime (Nat.prime_of_mem_primeFactors h)
      rw [← hm]
      exact (Nat.dvd_of_mem_primeFactors h).trans (Nat.gcd_dvd_right _ _)
    rw [score_div (hx t) (hdvd t ht) (Nat.gcd_dvd_left _ _) sys.inj (sys.cover u) cover hg]
    simp only [hv, hdiff]
  have h1 := H i (Or.inl rfl)
  have h2 := H j (Or.inr rfl)
  have hs : x j = x i + d := by
    have H : a i < a j := ha u.property
    change a j + y = a i + y + (a j - a i)
    omega
  have dh := hdvd i (Or.inl rfl)
  have hstep : x i / d + 1 = x j / d := by
    rw [hs, Nat.add_div_of_dvd_left dvd_rfl, Nat.div_self hd]
  refine ⟨x i / d, Nat.div_pos (Nat.le_of_dvd (hx i) dh) hd, ?_⟩
  change score (x i / d + 1) - score (x i / d) =
    score (x j / (x j).gcd M) - score (x i / (x i).gcd M) + ∑ z, gain (v z i) (v z j)
  rw [hstep]
  have hi (m n : ℕ) : m - min m n = m - n := by omega
  have hj (m n : ℕ) : n - min m n = n - m := by omega
  simp only [hi] at h1
  simp only [hj] at h2
  simp only [gain, sum_sub_distrib, hb j i]
  linarith

private theorem realize_at {ε c : ℝ} (hk : 2 ≤ k) (ha : StrictMono a)
    (hp : ∀ i, 0 < a i) (hsize : ∀ i, Fits k 22 (a i))
    (hc : Fintype.card ι ≤ k ^ 28) (hP : ∀ z, Fits k 28 (P z)) (sys : System a P (k ^ 26) r v)
    (hb : ∀ i j, (∑ z, weight (v z i)) = ∑ z, weight (v z j))
    (hg : ∀ u : Edge k, (∑ z, gain (v z u.val.1) (v z u.val.2)) = c)
    (close : ∀ A B : Fin k → ℕ, (∀ i, (A i).Coprime (B i)) → (∀ i, 0 < A i) →
      (∀ i, Fits k 83 (A i)) → (∀ i, Fits k 83 (B i)) →
      ∃ (t : ℕ) (i j : Fin k), i < j ∧ |score (A j + B j*t) - score (A i + B i*t)| < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ |score (n+1) - score n - c| < ε := by
  let M := ∏ z, P z ^ (k ^ 26)
  have hM : Fits k 82 M := Fits.prod (d := 54) (e := 28)
    (fun z => (hP z).pow (e := 26) le_rfl) hc
  obtain ⟨b, hbM, hy⟩ := residues sys.inj sys.prime (k ^ 26) r
  let x (i : Fin k) := a i + b
  let A (i : Fin k) := x i / (x i).gcd M
  let B (i : Fin k) := M / (x i).gcd M
  have hx (i : Fin k) : 0 < x i := Nat.add_pos_left (hp i) _
  have hcop (i : Fin k) : (A i).Coprime (B i) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (hx i))
  have hpos (i : Fin k) : 0 < A i := Nat.div_pos (Nat.gcd_le_left _ (hx i))
    (Nat.gcd_pos_of_pos_left _ (hx i))
  have ha' (i : Fin k) : Fits k 83 (A i) := (((hsize i).up hk (by decide : 22 ≤ 82)).add
    (hM.down hbM.le) hk).down (Nat.div_le_self _ _)
  have hb' (i : Fin k) : Fits k 83 (B i) := (hM.up hk (by decide)).down (Nat.div_le_self _ _)
  obtain ⟨t, i, j, hij, H⟩ := close A B hcop hpos ha' hb'
  let y := b + M*t
  have hy' (z : ι) : y ≡ r z [MOD P z ^ (k ^ 26)] := by
    unfold y
    rw [add_comm]
    exact (Nat.ModEq.modulus_mul_add.of_dvd (dvd_prod_of_mem _ (mem_univ z))).trans (hy z)
  have formula (s : Fin k) : (a s + y) / (a s + y).gcd M = A s + B s*t := by
    unfold y A B x
    rw [← add_assoc, Nat.gcd_add_mul_left_left,
      Nat.add_div_of_dvd_right (Nat.gcd_dvd_left _ _), mul_comm M t,
      Nat.mul_div_assoc t (Nat.gcd_dvd_right _ _), mul_comm t]
  let u : Edge k := ⟨(i, j), hij⟩
  obtain ⟨n, hn, hs⟩ := edge_score (M := M) sys ha hp rfl hy' hb u
  refine ⟨n, hn, ?_⟩
  rwa [hs, hg, formula, formula, add_sub_cancel_right]

/-- A common gain realized by bounded exponent patterns of all large sizes is a limit of
logarithms of ratios of consecutive divisor counts. -/
private theorem approximate_gain {c ε : ℝ} (he : 0 < ε)
    (pat : ∀ᶠ k : ℕ in atTop, ∃ (ι : Type) (_ : Fintype ι) (P : ι → ℕ) (v : ι → Fin k → ℕ),
      Pattern k P v ∧ Fintype.card ι ≤ k ^ 4 ∧ (∀ z, Fits k 4 (P z)) ∧
      ∀ u : Edge k, (∑ z, gain (v z u.val.1) (v z u.val.2)) = c) :
    ∃ n : ℕ, 1 ≤ n ∧ |Real.log ((n+1).divisors.card : ℝ) -
      Real.log (n.divisors.card : ℝ) - c| < ε := by
  obtain ⟨k, hk, hclose, ι, inst, P, v, H, hc, hp, hg⟩ :=
    ((eventually_ge_atTop 2).and ((eventually_close_pair 83 he).and pat)).exists
  obtain ⟨κ, inst', a, Q, r, w, ha, ha', hsize, hc', hq, sys, h⟩ := complete_pattern hk H hc hp
  obtain ⟨μ, inst'', S, R, V, hc'', hs, sys', hbal, h'⟩ := balance hk ha ha' hsize hc' hq sys
  exact realize_at hk ha ha' hsize hc'' hs sys' hbal
    (fun u => (h' u).trans ((h _ _).trans (hg u))) hclose

end Nat.DivisorRatios

/-!
## A constant gain on all pairs
-/

open Finset Filter

namespace Nat.DivisorRatios

variable {k m n d : ℕ}

private abbrev Small (k : ℕ) := ↥(Nat.primesLE k)
private abbrev Slots (k : ℕ) := Edge k × (Small k ⊕ Bool)

private def leftExp (m n d : ℕ) (u : Edge k) : Small k ⊕ Bool → ℕ
  | .inl _ => u.val.2.val + 1
  | .inr false => m
  | .inr true => n + d

private def rightExp (m n d : ℕ) (u : Edge k) : Small k ⊕ Bool → ℕ
  | .inl _ => u.val.1.val + 1
  | .inr false => m + d
  | .inr true => n

private def pairExp (m n d : ℕ) (s : Slots k) (i : Fin k) :=
  if i = s.1.val.1 then leftExp m n d s.1 s.2
  else if i = s.1.val.2 then rightExp m n d s.1 s.2 else 0

private def table (k m n d : ℕ) : Small k ⊕ Slots k → Fin k → ℕ :=
  Sum.elim (fun _ i => i.val + 1) (pairExp m n d)

private theorem support (s : Slots k) (u : Edge k) (h : s.1 ≠ u) :
    pairExp m n d s u.val.1 = 0 ∨ pairExp m n d s u.val.2 = 0 := by
  have hu := u.property
  have hs := s.1.property
  unfold pairExp
  split_ifs <;> try omega
  exact (h (Subtype.ext (Prod.ext (by omega) (by omega)))).elim

private theorem card_small (k : ℕ) : Fintype.card (Small k) ≤ k := by
  have h : Nat.primesLE k ⊆ Icc 1 k := fun _ hp => mem_Icc.mpr
    ⟨(Nat.mem_primesLE.mp hp).2.one_le, (Nat.mem_primesLE.mp hp).1⟩
  simpa [Small, Nat.card_Icc] using card_le_card h

private theorem slot_bound (hk : 4 ≤ k) : k + Fintype.card (Slots k) ≤ k ^ 4 := by
  have hs : Fintype.card (Slots k) ≤ k^2 * (k + 2) := by
    simp only [Slots, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool]
    exact Nat.mul_le_mul (card_edge_le k) (Nat.add_le_add (card_small k) le_rfl)
  refine (Nat.add_le_add (le_refl k) hs).trans ?_
  nlinarith [Nat.mul_le_mul_right (k^3) hk, Nat.mul_le_mul_right (k^2) hk]

private theorem pattern (hk : 4 ≤ k) (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (hm' : m + d ≤ k) (hn' : n + d ≤ k) :
    ∃ P : Small k ⊕ Slots k → ℕ, Pattern k P (table k m n d) ∧ ∀ z, Fits k 4 (P z) := by
  obtain ⟨p, hi, hp⟩ := fresh_primes (ι := Slots k) k (by omega)
  have hsmall (s : Small k) := (Nat.mem_primesLE.mp s.prop).1
  have hlarge (s : Slots k) := (hp s).2.1
  have hdiff (s : Small k) (t : Slots k) := (lt_of_le_of_lt (hsmall s) (hlarge t)).ne
  have H (s : Slots k) : 0 < leftExp m n d s.1 s.2 ∧ leftExp m n d s.1 s.2 ≤ k ∧
      0 < rightExp m n d s.1 s.2 ∧ rightExp m n d s.1 s.2 ≤ k ∧
        leftExp m n d s.1 s.2 ≠ rightExp m n d s.1 s.2 := by
    rcases s with ⟨u, t|(_|_)⟩ <;> have hu := u.property <;>
      simp only [leftExp, rightExp] <;> omega
  refine ⟨Sum.elim Subtype.val p, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro (s|t)
    · exact (Nat.mem_primesLE.mp s.prop).2
    · exact (hp t).1
  · rintro (s|t) (s'|t') h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hdiff s t' h).elim
    · exact (hdiff s' t h.symm).elim
    · exact congrArg Sum.inr (hi h)
  · intro q hq h
    exact ⟨.inl ⟨q, Nat.mem_primesLE.mpr ⟨h, hq⟩⟩, rfl⟩
  · rintro (s|t) i
    · exact Nat.succ_lt_succ i.isLt
    · have := H t
      change pairExp m n d t i < k+1
      unfold pairExp; split_ifs <;> omega
  · rintro (s|t) i h
    · exact (Nat.succ_ne_zero i.val h).elim
    · exact hlarge t
  · rintro (s|t) i j hij he
    · exact (hij.ne (Fin.ext (Nat.succ.inj he))).elim
    · have := H t
      change pairExp m n d t i = pairExp m n d t j at he
      change pairExp m n d t i = 0
      unfold pairExp at *
      split_ifs at * <;> omega
  · intro u w huw
    let s : Slots k := (u, Sum.inr false)
    refine ⟨.inr s, hlarge s, ?_, ?_, ?_⟩
    · simpa [table, s, pairExp, leftExp] using hm.ne'
    · simpa [table, s, pairExp, rightExp, u.property.ne.symm] using (by omega : m+d ≠ 0)
    · exact fun h => (support (m := m) (n := n) (d := d) s w huw).elim h.1 h.2
  · have hfit : Fits k 4 k := (Fits.small (pow_one k).symm.le).up (by omega) (by decide)
    rintro (s|t)
    · exact hfit.down (hsmall s)
    · have hslots := slot_bound hk
      exact (hp t).2.2.trans ((Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le).trans
        (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hslots))

private theorem gain_table (m n d : ℕ) (u : Edge k) :
    (∑ z, gain (table k m n d z u.val.1) (table k m n d z u.val.2)) =
      gain m (m+d) + gain (n+d) n := by
  let f (s : Slots k) := gain (pairExp m n d s u.val.1) (pairExp m n d s u.val.2)
  have h : (∑ s, f s) = ∑ t, f (u,t) := by
    rw [Fintype.sum_prod_type, sum_eq_single u]
    · intro w _ hw
      apply sum_eq_zero
      intro t _
      rcases support (m := m) (n := n) (d := d) (w,t) u hw with H|H <;> simp [f, H]
    · simp
  rw [Fintype.sum_sum_type]
  change (∑ _z : Small k, gain (u.val.1.val + 1) (u.val.2.val + 1)) + (∑ s, f s) = _
  rw [h, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [f, pairExp, u.property.ne.symm, ↓reduceIte, leftExp, rightExp,
    sum_const, nsmul_eq_mul, gain]
  ring

/-- Any fixed two positive exponents and any fixed positive increment yield a value
approximable by the logarithms of consecutive divisor-count ratios. -/
private theorem approximate_two_gains (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℕ, 1 ≤ t ∧ |Real.log ((t+1).divisors.card : ℝ) - Real.log (t.divisors.card : ℝ) -
      (gain m (m+d) + gain (n+d) n)| < ε := by
  apply approximate_gain he
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop (m+d), eventually_ge_atTop (n+d)]
    with k hk hm' hn'
  obtain ⟨P, H, hp⟩ := pattern hk hm hn hd hm' hn'
  have hcard : Fintype.card (Small k ⊕ Slots k) ≤ k ^ 4 := by
    rw [Fintype.card_sum]
    exact (Nat.add_le_add (card_small k) le_rfl).trans (slot_bound hk)
  exact ⟨_, inferInstance, P, table k m n d, H, hcard, hp, gain_table m n d⟩

end Nat.DivisorRatios

/-!
## Passage to arbitrary intervals
-/

public section

namespace MathlibExt.NumberTheory.DivisorCountRatioDenseErdosProblem964Wanted

open Nat.DivisorRatios Filter
open scoped Topology

/-- Erdős Problem 964: the values `τ(n + 1) / τ(n)` (`n ≥ 1`, `τ` the number of divisors) are dense
in `(0, ∞)`: every interval `(a, b)` with `0 < a < b` contains one of them. -/
@[expose] def divisorCountRatioDense : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∃ n : ℕ, 1 ≤ n ∧
    a < ((n + 1).divisors.card : ℝ) / n.divisors.card ∧
      ((n + 1).divisors.card : ℝ) / n.divisors.card < b

private theorem gain_limit (m : ℕ) :
    Tendsto (fun d : ℕ => gain m (m + d)) atTop (𝓝 (weight m)) := by
  have h := ((tendsto_natCast_div_add_atTop (m : ℝ)).comp
    (tendsto_add_atTop_nat 1)).log one_ne_zero
  rw [Real.log_one] at h
  have H := h.add_const (weight m)
  rw [zero_add] at H
  apply H.congr'
  filter_upwards with d
  simp only [Function.comp_apply, gain, Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le
    (Nat.le_add_right m d), weight, Nat.cast_zero, zero_add, Real.log_one,
    Nat.cast_add, Nat.cast_one]
  rw [Real.log_div (by positivity) (by positivity), show (d : ℝ) + 1 + m = m + d + 1 by ring]
  ring

private theorem gains_between {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ m n d : ℕ, 0 < m ∧ 0 < n ∧ 0 < d ∧
      Real.log a < gain m (m+d) + gain (n+d) n ∧ gain m (m+d) + gain (n+d) n < Real.log b := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (b-a))
  have hp : 0 < n := by
    exact_mod_cast lt_trans (div_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hab)) hn
  rw [div_lt_iff₀ (by linarith)] at hn
  let m := ⌊a * (n+1)⌋₊ + 1
  have hm : 0 < m := Nat.succ_pos _
  have h₁ : a < ((m : ℝ) + 1) / (n + 1) := by
    rw [lt_div_iff₀ (by positivity)]
    unfold m
    push_cast
    linarith [Nat.lt_floor_add_one (a * (n+1))]
  have h₂ : ((m : ℝ) + 1) / (n + 1) < b := by
    rw [div_lt_iff₀ (by positivity)]
    unfold m
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ a * (n+1))]
  have h₃ := Real.log_lt_log ha h₁
  have h₄ := Real.log_lt_log (ha.trans h₁) h₂
  rw [Real.log_div (by positivity) (by positivity)] at h₃ h₄
  have H := (gain_limit m).sub (gain_limit n)
  obtain ⟨d, hd, hl, hu⟩ := ((eventually_gt_atTop 0).and
    ((H.eventually_const_lt h₃).and (H.eventually_lt_const h₄))).exists
  refine ⟨m, n, d, hm, hp, hd, ?_⟩
  rw [show gain (n+d) n = -gain n (n+d) by unfold gain; ring, ← sub_eq_add_neg]
  exact ⟨hl, hu⟩

/--
Resolved true: Eberhard proved that `τ(n + 1)/τ(n)` attains every positive rational value infinitely
often, a stronger result that is not stated here, and the positive rationals are dense in `(0, ∞)`;
erdosproblems.com/964 lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem
#964, https://www.erdosproblems.com/964 (status PROVED (LEAN)); resolution: S. Eberhard, Ratios of
consecutive values of the divisor function, J. Number Theory 281 (2026), 426-428,
doi:10.1016/j.jnt.2025.10.002, arXiv:2505.00727, abstract: the sequence d(n + 1)/d(n) attains every
positive rational infinitely many times; erdosproblems.com/964, https://arxiv.org/abs/2505.00727.
-/
theorem divisorCountRatioDense_holds : divisorCountRatioDense := by
  intro a b ha hab
  obtain ⟨m, n, d, hm, hn, hd, h₁, h₂⟩ := gains_between ha hab
  let c := gain m (m+d) + gain (n+d) n
  let ε := min (c - Real.log a) (Real.log b - c)
  have he : 0 < ε := lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂)
  obtain ⟨t, ht, h⟩ := approximate_two_gains hm hn hd he
  have hpos (j : ℕ) (hj : 0 < j) : 0 < (j.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hj.ne'⟩
  have hl := hpos t ht
  have hu := hpos (t+1) (by omega)
  refine ⟨t, ht, ?_⟩
  rw [← Real.log_lt_log_iff ha (div_pos hu hl), ← Real.log_lt_log_iff (div_pos hu hl)
    (ha.trans hab), Real.log_div hu.ne' hl.ne']
  obtain ⟨hleft, hright⟩ := lt_min_iff.mp h
  exact ⟨by linarith [(abs_lt.mp hleft).1], by linarith [(abs_lt.mp hright).2]⟩

end MathlibExt.NumberTheory.DivisorCountRatioDenseErdosProblem964Wanted
