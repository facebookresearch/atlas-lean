/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ZetaValues
import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeCardHurwitzNormEq
import MathlibExt.NumberTheory.HurwitzQuaternionGreedy

/-!
# The summatory count of Hurwitz norms

Summing the exact norm fibers gives a divisor convolution. A finite sieve estimates its
inner sum of coprime integers and its outer sum of reciprocal squares. In both estimates,
removing the multiples of a prime amounts to rescaling the cutoff. The unrestricted reciprocal
square sum is evaluated by the Basel formula, with an elementary telescoping remainder.
-/

namespace MetaMathlibExt

open Finset Filter
open scoped Topology

private abbrev hurwitz := Set.ofPred fun q : Quaternion ℚ =>
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)) ∨
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
      q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2)

private abbrev normFiber (n : ℕ) := {q : Quaternion ℚ | q ∈ hurwitz ∧ Quaternion.normSq q = n}

private abbrev counted (M N : ℕ) := {q : Quaternion ℚ | q ∈ hurwitz ∧
  ∃ n : ℕ, Quaternion.normSq q = n ∧ 0 < n ∧ n ≤ N ∧ n.Coprime M}

private theorem normFiber_finite (n : ℕ) (hn : 0 < n) : (normFiber n).Finite := by
  have h₁ : 1 ∈ n.divisors.filter (fun d => Odd d) := by simp [hn.ne']
  have hpos : 1 ≤ ∑ d ∈ n.divisors with Odd d, d :=
    single_le_sum (f := id) (fun d _ => Nat.zero_le d) h₁
  by_contra hi
  have hz : (normFiber n).ncard = 0 := Set.Infinite.ncard hi
  have h := card_hurwitz_norm_eq n hn
  change (normFiber n).ncard = _ at h
  omega

private theorem count_fibers (M N : ℕ) :
    (counted M N).ncard = 24 * ∑ n ∈ (Ioc 0 N).filter (·.Coprime M),
      ∑ d ∈ n.divisors with Odd d, d := by
  classical
  let s := (Ioc 0 N).filter (·.Coprime M)
  have he : counted M N = ⋃ n : s, normFiber n := by
    ext q
    constructor
    · rintro ⟨hq, n, he, hp, hN, hc⟩
      exact Set.mem_iUnion.mpr ⟨⟨n, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp, hN⟩, hc⟩⟩, hq, he⟩
    · intro h
      obtain ⟨⟨n, hn⟩, hq, he⟩ := Set.mem_iUnion.mp h
      obtain ⟨hn, hc⟩ := mem_filter.mp hn
      exact ⟨hq, n, he, (mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2, hc⟩
  have hf (n : s) := normFiber_finite n (mem_Ioc.mp (mem_filter.mp n.property).1).1
  have hd : Pairwise fun i j : s => Disjoint (normFiber i) (normFiber j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro q h₁ h₂
    apply hij
    exact Subtype.ext (by exact_mod_cast h₁.2.symm.trans h₂.2)
  rw [he, Set.ncard_iUnion_of_finite hf hd, finsum_eq_sum_of_fintype]
  change ∑ n : s, (normFiber n).ncard = 24 * ∑ n ∈ s, _
  rw [mul_sum]
  trans ∑ n : s, 24 * ∑ d ∈ (n : ℕ).divisors with Odd d, d
  · exact sum_congr rfl fun n _ =>
      card_hurwitz_norm_eq n (mem_Ioc.mp (mem_filter.mp n.property).1).1
  · exact sum_attach s (fun n : ℕ => 24 * ∑ d ∈ n.divisors with Odd d, d)

private def coprimeOne (M : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n ≠ 0 ∧ n.Coprime M then 1 else 0
  map_zero' := by simp

private def coprimeId (K : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n.Coprime K then n else 0
  map_zero' := by simp

private theorem convolution_fiber (M n : ℕ) (hn : 0 < n) :
    (coprimeOne M * coprimeId (2 * M)) n =
      if n.Coprime M then ∑ d ∈ n.divisors with Odd d, (d : ℝ) else 0 := by
  rw [mul_comm, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun d m => coprimeId (2 * M) d * coprimeOne M m)]
  rw [sum_filter]
  split_ifs with h
  · apply sum_congr rfl
    intro d hd
    have hdm : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hm : n / d ≠ 0 := by intro hz; simp [hz] at hdm; omega
    rw [← hdm, Nat.coprime_mul_iff_left] at h
    change (if d.Coprime (2 * M) then (d : ℝ) else 0) *
      (if n / d ≠ 0 ∧ (n / d).Coprime M then 1 else 0) = _
    have hc : n / d ≠ 0 ∧ (n / d).Coprime M := ⟨hm, h.2⟩
    rw [ite_eq_left hc, mul_one]
    have he : d.Coprime (2 * M) ↔ Odd d := by
      rw [Nat.coprime_mul_iff_right, Nat.coprime_two_right]
      exact and_iff_left h.1
    by_cases ho : Odd d
    · rw [ite_eq_left (he.mpr ho), ite_eq_left ho]
    · rw [ite_eq_right (he.not.mpr ho), ite_eq_right ho]
  · apply sum_eq_zero
    intro d hd
    have hdm : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    rw [← hdm, Nat.coprime_mul_iff_left] at h
    change (if d.Coprime (2 * M) then (d : ℝ) else 0) *
      (if n / d ≠ 0 ∧ (n / d).Coprime M then 1 else 0) = 0
    by_cases hdM : d.Coprime M
    · simp [show ¬(n / d).Coprime M from fun hm => h ⟨hdM, hm⟩]
    · simp [Nat.coprime_mul_iff_right, hdM]

private theorem count_convolution (M N : ℕ) :
    ((counted M N).ncard : ℝ) = 24 * ∑ m ∈ (Ioc 0 N).filter (·.Coprime M),
      ∑ d ∈ (Ioc 0 (N / m)).filter (·.Coprime (2 * M)), (d : ℝ) := by
  rw [count_fibers]
  push_cast
  congr 1
  calc
    _ = ∑ n ∈ Ioc 0 N, (coprimeOne M * coprimeId (2 * M)) n := by
      rw [sum_filter]
      exact sum_congr rfl fun n hn => (convolution_fiber M n (mem_Ioc.mp hn).1).symm
    _ = _ := by
      rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, sum_filter]
      apply sum_congr rfl
      intro m hm
      have hpos := (mem_Ioc.mp hm).1.ne'
      by_cases hc : m.Coprime M <;> simp [coprimeOne, coprimeId, hpos, hc, sum_filter]

private def avoids (s : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ s, ¬p ∣ n

private noncomputable def sift (s : Finset ℕ) (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  letI := Classical.propDecidable
  ∑ n ∈ (Ioc 0 N).filter (avoids s), f n

private theorem sift_empty (f : ℕ → ℝ) (N : ℕ) :
    sift ∅ f N = ∑ k ∈ Ioc 0 N, f k := by
  classical
  unfold sift
  rw [filter_true_of_mem]
  intro k _
  simp [avoids]

private theorem avoids_primeFactors (M n : ℕ) (hM : M ≠ 0) :
    avoids M.primeFactors n ↔ n.Coprime M := by
  rw [Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro h
    by_contra hn
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨hpn, hpM⟩ := Nat.dvd_gcd_iff.mp hpd
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpM, hM⟩) hpn
  · intro h p hp hpn
    have hh := Nat.dvd_gcd hpn (Nat.dvd_of_mem_primeFactors hp)
    rw [h] at hh
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hh

private theorem sift_modulus (M N : ℕ) (hM : M ≠ 0) (f : ℕ → ℝ) :
    sift M.primeFactors f N = ∑ n ∈ (Ioc 0 N).filter (·.Coprime M), f n := by
  classical
  unfold sift
  congr 1
  apply filter_congr
  intro n _
  exact avoids_primeFactors M n hM

-- Remove the multiples of a new prime. The same identity serves for both weights.
private theorem sift_insert {p : ℕ} {s : Finset ℕ} (hp : p.Prime) (hps : p ∉ s)
    (hs : ∀ q ∈ s, q.Prime) (f : ℕ → ℝ) (a : ℝ) (hf : ∀ n, f (p * n) = a * f n) (N : ℕ) :
    sift (insert p s) f N = sift s f N - a * sift s f (N / p) := by
  classical
  let t := (Ioc 0 N).filter (avoids s)
  have hkeep : (Ioc 0 N).filter (avoids (insert p s)) = t.filter (fun n => ¬p ∣ n) := by
    ext n
    simp [t, avoids, and_assoc, and_left_comm, and_comm]
  let e : ℕ ↪ ℕ := ⟨(p * ·), fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h⟩
  have ha (k : ℕ) : avoids s (p * k) ↔ avoids s k := by
    apply forall_congr' fun q => forall_congr' fun hq => ?_
    have hnq : ¬q ∣ p := by
      intro hd
      obtain rfl := (Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp hd
      exact hps hq
    simp [(hs q hq).dvd_mul, hnq]
  have hmult : t.filter (p ∣ ·) = ((Ioc 0 (N / p)).filter (avoids s)).map e := by
    ext n
    simp only [t, mem_filter, mem_Ioc, Finset.mem_map]
    constructor
    · rintro ⟨⟨⟨hpos, hle⟩, hav⟩, k, rfl⟩
      exact ⟨k, ⟨⟨Nat.pos_of_ne_zero (fun hk => by simp [hk] at hpos),
        (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hle)⟩, (ha k).mp hav⟩, rfl⟩
    · rintro ⟨k, ⟨⟨hk, hle⟩, hav⟩, rfl⟩
      exact ⟨⟨⟨Nat.mul_pos hp.pos hk, by
        change p * k ≤ N
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hp.pos).mp hle⟩, (ha k).mpr hav⟩, dvd_mul_right p k⟩
  have hsplit := sum_filter_add_sum_filter_not t (fun n => p ∣ n) f
  rw [hmult, sum_map] at hsplit
  change (∑ k ∈ (Ioc 0 (N / p)).filter (avoids s), f (p * k)) + _ = _ at hsplit
  simp_rw [hf] at hsplit
  rw [← mul_sum] at hsplit
  unfold sift
  rw [hkeep]
  linarith only [hsplit]

private def firstWeight (n : ℕ) : ℝ := n
private noncomputable def secondWeight (n : ℕ) : ℝ := 1 / (n : ℝ) ^ 2

private theorem linear_unsifted (x : ℝ) (hx : 0 ≤ x) :
    |sift ∅ firstWeight ⌊x⌋₊ - x ^ 2 / 2| ≤ 2 * x := by
  classical
  have h (n : ℕ) : (∑ i ∈ Ioc 0 n, (i : ℝ)) = (n : ℝ) * (n + 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_Ioc_succ_top (Nat.zero_le _), ih]; push_cast; ring
  have he : sift ∅ firstWeight ⌊x⌋₊ = ∑ i ∈ Ioc 0 ⌊x⌋₊, (i : ℝ) := by
    exact sift_empty firstWeight _
  rw [he, h]
  have h₀ := Nat.floor_le hx
  have h₁ := Nat.lt_floor_add_one x
  have h₂ : 0 ≤ (⌊x⌋₊ : ℝ) := by positivity
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h₀) (add_nonneg hx h₂),
    mul_nonneg (sub_nonneg.mpr h₁.le) (add_nonneg hx h₂)]

private theorem linear_sieve (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
      |sift s firstWeight ⌊x⌋₊ - (∏ p ∈ s, (1 - 1 / (p : ℝ))) * x ^ 2 / 2| ≤ C * x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨2, by norm_num, by simpa using linear_unsifted⟩
  | @insert p s hp ih =>
    have hp' := hs p (mem_insert_self ..)
    have hs' (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    obtain ⟨C, hC, h⟩ := ih hs'
    refine ⟨2 * C, by positivity, fun x hx => ?_⟩
    have hpR : 0 < (p : ℝ) := by exact_mod_cast hp'.pos
    let A := ∏ q ∈ s, (1 - 1 / (q : ℝ))
    let E (x : ℝ) := sift s firstWeight ⌊x⌋₊ - A * x ^ 2 / 2
    rw [sift_insert hp' hp hs' firstWeight (p : ℝ) (fun k => by simp [firstWeight]),
      ← Nat.floor_div_natCast, prod_insert hp]
    have he : sift s firstWeight ⌊x⌋₊ - p * sift s firstWeight ⌊x / (p : ℝ)⌋₊ -
        (1 - 1 / (p : ℝ)) * A * x ^ 2 / 2 = E x - p * E (x / p) := by
      dsimp [E]; field_simp; ring
    rw [he]
    calc
      _ ≤ |E x| + |(p : ℝ) * E (x / p)| := abs_sub _ _
      _ ≤ C * x + p * (C * (x / p)) := by
        rw [abs_mul, abs_of_pos hpR]
        exact add_le_add (h x hx) (mul_le_mul_of_nonneg_left (h _ (by positivity)) hpR.le)
      _ = _ := by field_simp; ring

private theorem basel_tail (x : ℝ) (hx : 0 < x) :
    |sift ∅ secondWeight ⌊x⌋₊ - Real.pi ^ 2 / 6| ≤ 2 / x := by
  classical
  let S (n : ℕ) := ∑ m ∈ Ioc 0 n, secondWeight m
  have hs (n : ℕ) : S n = ∑ m ∈ range (n + 1), secondWeight m := by
    have he : insert 0 (Ioc 0 n) = range (n + 1) := by ext k; simp
    rw [← he, sum_insert (by simp)]
    simp [S, secondWeight]
  have hsum : HasSum secondWeight (Real.pi ^ 2 / 6) := by
    exact hasSum_zeta_two
  have ht : Tendsto S atTop (𝓝 (Real.pi ^ 2 / 6)) := by
    rw [funext hs]
    apply hsum.tendsto_sum_nat.comp
    exact tendsto_atTop_atTop.mpr fun k => ⟨k, fun n hn => by change k ≤ n + 1; omega⟩
  let n := ⌊x⌋₊
  have hbase (k : ℕ) : S (n + k) - S n ≤
      2 / ((n : ℝ) + 1) - 2 / (((n + k : ℕ) : ℝ) + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show n + (k + 1) = (n + k) + 1 by omega]
      rw [show S (n + k + 1) = S (n + k) + secondWeight (n + k + 1) from
        sum_Ioc_succ_top (Nat.zero_le _) secondWeight]
      have hu : 0 < ((n + k : ℕ) : ℝ) + 1 := by positivity
      have hv : 0 < ((n + k : ℕ) : ℝ) + 1 + 1 := by positivity
      have he : 1 / (((n + k : ℕ) : ℝ) + 1) ^ 2 ≤ 2 / (((n + k : ℕ) : ℝ) + 1) -
          2 / (((n + k : ℕ) : ℝ) + 1 + 1) := by
        field_simp
        nlinarith [Nat.cast_nonneg (α := ℝ) (n + k)]
      simp only [secondWeight, Nat.cast_add_one] at *
      linarith
  have hhi : Real.pi ^ 2 / 6 - S n ≤ 2 / ((n : ℝ) + 1) := by
    apply le_of_tendsto (ht.sub_const (S n))
    filter_upwards [eventually_ge_atTop n] with k hk
    have hh := hbase (k - n)
    rw [show n + (k - n) = k by omega] at hh
    exact hh.trans (sub_le_self _ (by positivity))
  have hlo : S n ≤ Real.pi ^ 2 / 6 := by
    exact (hsum.summable.sum_le_tsum (Ioc 0 n) (fun k _ => by
      dsimp [secondWeight]; positivity)).trans_eq hsum.tsum_eq
  have hn := Nat.lt_floor_add_one x
  have hsmall : 2 / ((n : ℝ) + 1) ≤ 2 / x := by gcongr
  have hz : sift ∅ secondWeight n = S n := sift_empty secondWeight n
  rw [show ⌊x⌋₊ = n from rfl, hz, abs_of_nonpos (sub_nonpos.mpr hlo)]
  linarith

private theorem quadratic_sieve (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
      |sift s secondWeight ⌊x⌋₊ - Real.pi ^ 2 / 6 *
        ∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2)| ≤ C / x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨2, by norm_num, by simpa using basel_tail⟩
  | @insert p s hp ih =>
    have hp' := hs p (mem_insert_self ..)
    have hs' (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    obtain ⟨C, hC, h⟩ := ih hs'
    refine ⟨2 * C, by positivity, fun x hx => ?_⟩
    have hpR : 0 < (p : ℝ) := by exact_mod_cast hp'.pos
    have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_le
    let a := 1 / (p : ℝ) ^ 2
    let A := Real.pi ^ 2 / 6 * ∏ q ∈ s, (1 - 1 / (q : ℝ) ^ 2)
    let E (x : ℝ) := sift s secondWeight ⌊x⌋₊ - A
    rw [sift_insert hp' hp hs' secondWeight a (fun k => by simp [secondWeight, a, mul_pow]; ring),
      ← Nat.floor_div_natCast, prod_insert hp]
    have he : sift s secondWeight ⌊x⌋₊ - a * sift s secondWeight ⌊x / (p : ℝ)⌋₊ -
        Real.pi ^ 2 / 6 * ((1 - a) * ∏ q ∈ s, (1 - 1 / (q : ℝ) ^ 2)) =
        E x - a * E (x / p) := by dsimp [E, A]; ring
    rw [he]
    calc
      _ ≤ |E x| + |a * E (x / p)| := abs_sub _ _
      _ ≤ C / x + a * (C / (x / p)) := by
        have ha : 0 ≤ a := by dsimp [a]; positivity
        rw [abs_mul, abs_of_nonneg ha]
        exact add_le_add (h x hx) (mul_le_mul_of_nonneg_left (h _ (by positivity)) ha)
      _ ≤ _ := by dsimp [a]; field_simp; nlinarith [mul_nonneg hC (sub_nonneg.mpr hp₁)]

private theorem totient_ratio (K : ℕ) (hK : 0 < K) :
    (∏ p ∈ K.primeFactors, (1 - 1 / (p : ℝ))) = (K.totient : ℝ) / K := by
  have hp (p : ℕ) (hp : p ∈ K.primeFactors) := (Nat.prime_of_mem_primeFactors hp).one_lt
  have h : (K.totient : ℝ) * (∏ p ∈ K.primeFactors, (p : ℝ)) =
      K * ∏ p ∈ K.primeFactors, ((p : ℝ) - 1) := by
    have hh := congrArg (fun k : ℕ => (k : ℝ)) (Nat.totient_mul_prod_primeFactors K)
    push_cast at hh
    rw [hh]
    congr 1
    exact prod_congr rfl fun p hm => by rw [Nat.cast_sub (hp p hm).le, Nat.cast_one]
  have hn : ∀ p ∈ K.primeFactors, (p : ℝ) ≠ 0 :=
    fun _ hm => by exact_mod_cast (Nat.prime_of_mem_primeFactors hm).ne_zero
  have he : (∏ p ∈ K.primeFactors, (1 - 1 / (p : ℝ))) =
      (∏ p ∈ K.primeFactors, ((p : ℝ) - 1)) / (∏ p ∈ K.primeFactors, (p : ℝ)) := by
    rw [← prod_div_distrib]
    exact prod_congr rfl fun p hm => by field_simp [hn p hm]
  rw [he, div_eq_div_iff (by exact (Finset.prod_ne_zero_iff.mpr hn)) (by exact_mod_cast hK.ne')]
  linarith only [h]

private theorem count_bound (M : ℕ) (hM : 0 < M) : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    |((counted M N).ncard : ℝ) - Real.pi ^ 2 * (N : ℝ) ^ 2 * ((Nat.totient (2 * M) : ℝ) / M) *
      ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ) ^ 2)| ≤ C * N * Real.log N := by
  classical
  let K := 2 * M
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨A, hA, ha⟩ := linear_sieve K.primeFactors (fun _ => Nat.prime_of_mem_primeFactors)
  obtain ⟨B, hB, hb⟩ := quadratic_sieve M.primeFactors (fun _ => Nat.prime_of_mem_primeFactors)
  let D := (K.totient : ℝ) / K / 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let Z := Real.pi ^ 2 / 6 * ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ) ^ 2)
  refine ⟨24 * (A + (A + D * B) / Real.log 2), fun N hN => ?_⟩
  have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let s := (Ioc 0 N).filter (·.Coprime M)
  let F (m : ℕ) := sift K.primeFactors firstWeight (N / m)
  have hc : ((counted M N).ncard : ℝ) = 24 * ∑ m ∈ s, F m := by
    simp only [count_convolution, F, sift_modulus K _ hK.ne', firstWeight, K, s]
  have hsum : |(∑ m ∈ s, F m) - D * N ^ 2 * ∑ m ∈ s, secondWeight m| ≤
      A * N * (1 + Real.log N) := by
    have heq : (∑ m ∈ s, F m) - D * N ^ 2 * ∑ m ∈ s, secondWeight m =
        ∑ m ∈ s, (F m - D * ((N : ℝ) / m) ^ 2) := by
      rw [sum_sub_distrib, mul_sum]
      congr 1
      apply sum_congr rfl
      intro m _
      simp only [secondWeight, div_pow]; ring
    have hi (m : ℕ) (_ : m ∈ s) : |F m - D * ((N : ℝ) / m) ^ 2| ≤ A * ((N : ℝ) / m) := by
      have hh := ha ((N : ℝ) / m) (by positivity)
      rw [Nat.floor_div_natCast, Nat.floor_natCast, totient_ratio K hK] at hh
      simpa only [F, D, div_mul_eq_mul_div] using hh
    have hhar : ∑ m ∈ Ioc 0 N, (1 / (m : ℝ)) ≤ 1 + Real.log N := by
      rw [← Icc_add_one_left_eq_Ioc, Nat.zero_add]
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
        using harmonic_le_one_add_log N
    rw [heq]
    calc
      _ ≤ ∑ m ∈ s, |F m - D * ((N : ℝ) / m) ^ 2| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ m ∈ s, A * ((N : ℝ) / m) := sum_le_sum hi
      _ = A * N * ∑ m ∈ s, (1 / (m : ℝ)) := by simp [mul_sum, div_eq_mul_inv, mul_assoc]
      _ ≤ A * N * (1 + Real.log N) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => by positivity)).trans hhar
  have ht := hb N hn
  rw [Nat.floor_natCast, sift_modulus M _ hM.ne'] at ht
  change |(∑ m ∈ s, secondWeight m) - Z| ≤ B / N at ht
  have htail := mul_le_mul_of_nonneg_left ht (mul_nonneg hD (sq_nonneg (N : ℝ)))
  have hmain : 24 * (D * (N : ℝ) ^ 2 * Z) = Real.pi ^ 2 * (N : ℝ) ^ 2 *
      ((Nat.totient (2 * M) : ℝ) / M) * ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
    dsimp [D, K, Z]; push_cast; field_simp; ring
  rw [hc, ← hmain, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  have hsplit : (∑ m ∈ s, F m) - D * N ^ 2 * Z =
      ((∑ m ∈ s, F m) - D * N ^ 2 * ∑ m ∈ s, secondWeight m) +
        D * N ^ 2 * ((∑ m ∈ s, secondWeight m) - Z) := by ring
  have hbound : |(∑ m ∈ s, F m) - D * N ^ 2 * Z| ≤ A * N * (1 + Real.log N) + D * B * N := by
    rw [hsplit]
    apply (abs_add_le ..).trans (add_le_add hsum ?_)
    rw [abs_mul, abs_of_nonneg (mul_nonneg hD (sq_nonneg (N : ℝ)))]
    convert htail using 1
    field_simp
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hmono : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hh := mul_le_mul_of_nonneg_left hmono
    (show 0 ≤ (A + D * B) / Real.log 2 * (N : ℝ) by positivity)
  have hcancel : (A + D * B) / Real.log 2 * (N : ℝ) * Real.log 2 = (A + D * B) * N := by
    field_simp
  nlinarith only [hh, hcancel, hbound]

/-- **Counting Hurwitz quaternions of bounded norm.** A Hurwitz quaternion is a quaternion whose
four rational coordinates are either all integers or all halves of odd integers; its norm is the
sum of the squares of its coordinates. For a natural number $N$ let $S(N)$ be the set of nonzero
Hurwitz quaternions of norm at most $N$.

(a) There is a real constant $C$ such that $\bigl| |S(N)| - \pi^2 N^2 \bigr| \le C N \log N$ for
every natural number $N \ge 2$.

(b) For every positive integer $M$ there is a real constant $C$ such that, for every natural
number $N \ge 2$, the number $c_M(N)$ of Hurwitz quaternions whose norm is a positive integer
$n \le N$ coprime to $M$ satisfies
$$\Bigl| c_M(N) - \pi^2 N^2 \cdot \frac{\varphi(2M)}{M}
\prod_{p \mid M} \Bigl(1 - \frac{1}{p^2}\Bigr) \Bigr| \le C N \log N,$$
where $\varphi$ is Euler's totient function and the product runs over the primes $p$ dividing $M$.

Source: Asada, Fang, Fourakis, Manski, McNew, Miller, Moreland, Yamin, and Zhang, *Avoiding
3-Term Geometric Progressions in Hurwitz Quaternions*, J. Integer Seq. 27 (2024), Article
24.7.7, Lemma 2. -/
public theorem card_hurwitz_norm_le_asymptotic :
    (∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      |((Set.ofPred fun q : Quaternion ℚ =>
          q ∈ (Set.ofPred fun q : Quaternion ℚ =>
              (∃ a b c d : ℤ,
                q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)) ∨
              (∃ a b c d : ℤ,
                q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
                  q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2)) ∧
          q ≠ 0 ∧ Quaternion.normSq q ≤ (N : ℚ)).ncard : ℝ) -
        Real.pi ^ 2 * (N : ℝ) ^ 2| ≤ C * N * Real.log N) ∧
    ∀ M : ℕ, 0 < M → ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      |((Set.ofPred fun q : Quaternion ℚ => q ∈ (Set.ofPred fun q : Quaternion ℚ =>
              (∃ a b c d : ℤ,
                q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)) ∨
              (∃ a b c d : ℤ,
                q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
                  q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2)) ∧
            ∃ n : ℕ, Quaternion.normSq q = (n : ℚ) ∧ 0 < n ∧ n ≤ N ∧ n.Coprime M).ncard : ℝ) -
          Real.pi ^ 2 * (N : ℝ) ^ 2 * ((Nat.totient (2 * M) : ℝ) / M) *
            ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ) ^ 2)| ≤ C * N * Real.log N := by
  have hsecond := fun M hM => count_bound M hM
  refine ⟨?_, hsecond⟩
  obtain ⟨C, h⟩ := count_bound 1 (by decide)
  refine ⟨C, fun N hN => ?_⟩
  have he : (Set.ofPred fun q : Quaternion ℚ => q ∈ hurwitz ∧ q ≠ 0 ∧
        Quaternion.normSq q ≤ (N : ℚ)) = counted 1 N := by
    ext q
    constructor
    · rintro ⟨hq, hn, hle⟩
      obtain ⟨n, he⟩ := hurwitz_normSq_nat hq
      have hp : 0 < n := by
        by_contra! hz
        obtain rfl : n = 0 := by omega
        exact hn (Quaternion.normSq_eq_zero.mp (by simpa using he))
      rw [he] at hle
      exact ⟨hq, n, he, hp, by exact_mod_cast hle, Nat.coprime_one_right n⟩
    · rintro ⟨hq, n, hn, hp, hle, _⟩
      refine ⟨hq, ?_, by rw [hn]; exact_mod_cast hle⟩
      intro hz
      have hzq : (n : ℚ) = 0 := hn.symm.trans (Quaternion.normSq_eq_zero.mpr hz)
      exact hp.ne' (by exact_mod_cast hzq)
  rw [he]
  simpa using h N hN

end MetaMathlibExt
