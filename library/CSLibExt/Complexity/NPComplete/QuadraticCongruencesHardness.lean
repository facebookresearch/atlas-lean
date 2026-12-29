/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.QuadraticCongruencesDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.Chebyshev

/-!
# SAT reduces to QUADRATIC CONGRUENCES

This module proves `satDec_polyManyOneRed_quadraticCongruences`: SAT reduces in polynomial time
to `QUADRATIC CONGRUENCES`.

The reduction goes through binary `PARTITION` (`MetaMathlibExt.Complexity.NPComplete.Partition`)
and is derived here. On a bit string `x` of length `L` decoding to a nonempty list
`ws = [w₀, ..., w_{n-1}]`, set `W = 2 ^ (2 * L + 2)` and `e = 3 * L + 4`, and let
`p₀ < p₁ < ... < p_{n-1}` be the first `n` odd primes. By Chebyshev's lower bound on the prime
counting function, every `p_i` lies below `16 * (L + 1) ^ 2 + 1`, so all `n` odd primes are found
in unary polynomial time by trial multiplication.

For each `i < n`, define `q_i = ⌊w_i * p_i ^ e / W⌋`, bump `q_i` by `1` when `p_i ∣ q_i` to get
`k_i` coprime to `p_i` with `|W * k_i - w_i * p_i ^ e| ≤ W`, and set `b = ∏_i p_i ^ e`,
`M_i = ∏_{j ≠ i} p_j ^ e`, `x₀ = ∑_i k_i * M_i`, `a = x₀ ^ 2`, and `c = ⌊b / (4 * W)⌋ + 1`.
Modulo each odd prime power `p_i ^ e`, the solutions of `x ^ 2 ≡ a` are `± x₀ ≡ ± k_i * M_i`,
so by the Chinese remainder theorem every solution satisfies
`x = ∑_i s_i * k_i * M_i + m * b` for signs `s_i ∈ {-1, 1}` and an integer `m`. Because
`p_i ^ e ≥ 3 ^ e > 4 * n * W`, the approximation error `W * ∑_i M_i` is strictly less than
`b / 4`, which matches `0 < x < c` with `m = 0` and `∑_i s_i * w_i = 0`, i.e., feasibility of
`PARTITION`.

Empty valid lists map to the feasible instance `(1, 2, 2)`, and malformed bit strings map to the
infeasible instance `(1, 2, 1)`. The bit-level helper maps `unaryDvdBin` (correct on unary moduli
of length at least `2` and arbitrary binary payloads as produced by `allPrimesBits` and `qBitsAt`),
`powBin` (correct on arbitrary binary bases and unary exponents), and `listProdBits` / `listSumBits`
(correct on sequences of self-delimiting binary frames as produced by `peListBits`, `mListBits`, and
`termListBits`) are built from `StreamScan`, `FrameLoop`, `FlatMapRange`, `BinaryArithmetic`,
`CardinalitySubsetSum.polyFramedLength`, and `IsPolyTime.iterate`.

## References

* [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness* (problem AN1)][garey1979computers] (not read; unverified)
* [K. L. Manders and L. M. Adleman, *NP-complete decision problems for binary quadratics*
  (Journal of Computer and System Sciences 16, 1978, pp. 168-184)][manders1978quadratics]
  (not read; unverified)
-/

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticCongruences

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.Partition
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyLengthLe polySize)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)
open Cslib.Complexity (isPolyTime_id)
open Cslib.Complexity.Karp.SSVerify (tail_encodeNat)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.FramedCNF

/-! ### Odd primes and Chebyshev bound -/

private noncomputable def nthOddPrime (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (i + 1)

private theorem nthOddPrime_prime (i : ℕ) : (nthOddPrime i).Prime :=
  Nat.prime_nth_prime (i + 1)

private theorem nthOddPrime_strictMono : StrictMono nthOddPrime :=
  fun _ _ h => Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.add_lt_add_right h 1)

private theorem three_le_nthOddPrime (i : ℕ) : 3 ≤ nthOddPrime i := by
  have h0 : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (i + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.succ_pos i)
  rw [Nat.nth_prime_zero_eq_two] at h0
  exact h0

private theorem nth_prime_le_sq (k : ℕ) : Nat.nth Nat.Prime k ≤ 16 * (k + 1) ^ 2 := by
  let p := Nat.nth Nat.Prime k
  by_cases h4 : 4 ≤ p
  · have hpi : (Nat.primeCounting p : ℝ) = k + 1 := by
      exact_mod_cast Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime k
    have hcheb := Chebyshev.pi_ge_of_four_le h4
    rw [hpi] at hcheb
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hlogp_pos : 0 < Real.log (p : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hmul : (p : ℝ) * Real.log 2 ≤ ((k : ℝ) + 1) * Real.log (p : ℝ) :=
      (div_le_iff₀ hlogp_pos).mp hcheb
    have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
    have hlog_le : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
      have hs := Real.log_sqrt hp0.le
      have hl := Real.log_le_self hsqrt_pos.le
      linarith
    have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) ≤
        4 * ((k : ℝ) + 1) * Real.sqrt (p : ℝ) := by
      have h1 : (p : ℝ) * (1 / 2) ≤ (p : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2 hp0.le
      have h2 : ((k : ℝ) + 1) * Real.log (p : ℝ) ≤ ((k : ℝ) + 1) * (2 * Real.sqrt (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have h3 : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = p := Real.mul_self_sqrt hp0.le
      linarith
    have hsr : Real.sqrt (p : ℝ) ≤ 4 * ((k : ℝ) + 1) :=
      le_of_mul_le_mul_right hsq hsqrt_pos
    have hreal : (p : ℝ) ≤ 16 * ((k : ℝ) + 1) ^ 2 := by
      have h3 : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = p := Real.mul_self_sqrt hp0.le
      nlinarith
    exact_mod_cast hreal
  · have : p ≤ 3 := by omega
    have : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
    omega

private def primeBound (L : ℕ) : ℕ :=
  16 * (L + 1) ^ 2 + 1

private theorem nthOddPrime_lt_primeBound {i L : ℕ} (hi : i < L) :
    nthOddPrime i < primeBound L := by
  have h1 := nth_prime_le_sq (i + 1)
  have h2 : (i + 1 + 1) ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  unfold nthOddPrime primeBound
  omega

private def isOddPrimeBool (m : ℕ) : Bool :=
  decide (3 ≤ m) && !((List.range m).any fun d =>
    (List.range m).any fun q => decide (d * q = m))

private theorem isOddPrimeBool_eq_true_iff (m : ℕ) :
    isOddPrimeBool m = true ↔ 3 ≤ m ∧ m.Prime := by
  unfold isOddPrimeBool
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_false]
  simp only [List.mem_range, List.any_eq_true, decide_eq_true_eq, not_exists, not_and]
  constructor
  · rintro ⟨hm3, hnf⟩
    refine ⟨hm3, Nat.prime_def.mpr ⟨by omega, fun d hd => ?_⟩⟩
    obtain ⟨q, rfl⟩ := hd
    by_contra! hne
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | h
      · simp at hm3
      · exact h
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · simp at hm3
      · exact h
    have hd2 : 2 ≤ d := by omega
    have hq2 : 2 ≤ q := by
      rcases Nat.lt_or_ge q 2 with hq1 | hq2
      · have : q = 1 := by omega
        subst this
        exact absurd (mul_one d).symm hne.2
      · exact hq2
    have hdlt : d < d * q := lt_mul_of_one_lt_right hd0 (by omega)
    have hqlt : q < d * q := lt_mul_of_one_lt_left hq0 (by omega)
    exact hnf d hdlt q hqlt rfl
  · rintro ⟨hm3, hp⟩
    refine ⟨hm3, fun d hd q hq heq => ?_⟩
    have hdvd : d ∣ m := ⟨q, heq.symm⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
    · omega
    · omega

private theorem filter_range_prime (B : ℕ) :
    (List.range B).filter (fun m => decide m.Prime) =
      (List.range (Nat.count Nat.Prime B)).map (Nat.nth Nat.Prime) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [List.range_succ, List.filter_append, ih, List.filter_cons, List.filter_nil]
    by_cases hp : B.Prime
    · simp [hp, Nat.count_succ_eq_succ_count hp, List.range_succ, Nat.nth_count hp]
    · simp [hp, Nat.count_succ_eq_count hp]

private theorem filter_range_isOddPrimeBool {B : ℕ} (hB : 3 ≤ B) :
    (List.range B).filter isOddPrimeBool =
      (List.range (Nat.count Nat.Prime B - 1)).map nthOddPrime := by
  have hcons : (List.range B).filter (fun m => decide m.Prime) =
      2 :: (List.range B).filter isOddPrimeBool := by
    have hB' : B = (B - 3) + 3 := by omega
    rw [hB']
    clear hB hB'
    induction (B - 3) with
    | zero => decide
    | succ k ih =>
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, List.range_succ, List.filter_append,
        List.filter_append, ih, List.cons_append]
      congr 1
      simp only [List.filter_cons, List.filter_nil]
      have hge : 3 ≤ k + 3 := by omega
      by_cases hp : (k + 3).Prime
      · have ho : isOddPrimeBool (k + 3) = true := (isOddPrimeBool_eq_true_iff _).mpr ⟨hge, hp⟩
        simp [hp, ho]
      · have ho : isOddPrimeBool (k + 3) = false := by
          rw [Bool.eq_false_iff]
          intro h
          exact hp ((isOddPrimeBool_eq_true_iff _).mp h).2
        simp [hp, ho]
  have hf := filter_range_prime B
  rw [hcons] at hf
  have hpos : 0 < Nat.count Nat.Prime B :=
    lt_of_lt_of_le (by decide : 0 < Nat.count Nat.Prime 3) (Nat.count_monotone Nat.Prime hB)
  have hlen : Nat.count Nat.Prime B = (Nat.count Nat.Prime B - 1) + 1 := by omega
  rw [hlen, List.range_succ_eq_map, List.map_cons, List.map_map] at hf
  exact (List.cons.inj hf).2

private theorem count_prime_gt_of_nthOddPrime_lt {B i : ℕ} (hi : nthOddPrime i < B) :
    i + 1 < Nat.count Nat.Prime B := by
  have h1 : Nat.count Nat.Prime (nthOddPrime i + 1) = i + 2 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime (i + 1)
  have h2 : Nat.count Nat.Prime (nthOddPrime i + 1) ≤ Nat.count Nat.Prime B :=
    Nat.count_monotone Nat.Prime hi
  omega

private theorem getD_filter_isOddPrimeBool {B i : ℕ} (hi : nthOddPrime i < B) :
    ((List.range B).filter isOddPrimeBool).getD i 0 = nthOddPrime i := by
  have hB3 : 3 ≤ B := by have := three_le_nthOddPrime i; omega
  rw [filter_range_isOddPrimeBool hB3]
  have hcnt := count_prime_gt_of_nthOddPrime_lt hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-! ### Algebraic reduction from PARTITION to QUADRATIC CONGRUENCES -/

private def signInt (b : Bool) : ℤ :=
  if b then 1 else -1

private theorem signInt_sq (b : Bool) : signInt b ^ 2 = 1 := by
  cases b <;> decide

private theorem abs_signInt (b : Bool) : |signInt b| = 1 := by
  cases b <;> decide

private theorem sublist_signed_sum {l ws : List ℕ} (h : l.Sublist ws) :
    ∃ s : Fin ws.length → Bool,
      ∑ i : Fin ws.length, signInt (s i) * (ws[i] : ℤ) = 2 * (l.sum : ℤ) - (ws.sum : ℤ) := by
  induction h with
  | slnil => exact ⟨Fin.elim0, by simp⟩
  | @cons l₁ l₂ a _ ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨Fin.cons false s, ?_⟩
    erw [Fin.sum_univ_succ (n := l₂.length)]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, signInt, Bool.false_eq_true, ↓reduceIte,
      neg_one_mul, List.sum_cons, Nat.cast_add]
    simp only [Fin.getElem_fin, signInt] at hs
    linarith
  | @cons_cons l₁ l₂ a _ ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨Fin.cons true s, ?_⟩
    erw [Fin.sum_univ_succ (n := l₂.length)]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, signInt, ↓reduceIte, one_mul, List.sum_cons,
      Nat.cast_add]
    simp only [Fin.getElem_fin, signInt] at hs
    linarith

private theorem signed_sum_sublist (ws : List ℕ) (s : Fin ws.length → Bool) :
    ∃ l : List ℕ, l.Sublist ws ∧
      ∑ i : Fin ws.length, signInt (s i) * (ws[i] : ℤ) = 2 * (l.sum : ℤ) - (ws.sum : ℤ) := by
  induction ws with
  | nil => exact ⟨[], .slnil, by simp⟩
  | cons a as ih =>
    obtain ⟨l, hl, hsum⟩ := ih (fun i => s i.succ)
    cases hs0 : s 0
    · refine ⟨l, hl.cons a, ?_⟩
      erw [Fin.sum_univ_succ (n := as.length)]
      simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, hs0, signInt, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
        List.sum_cons, Nat.cast_add]
      simp only [Fin.getElem_fin, signInt] at hsum
      linarith
    · refine ⟨a :: l, hl.cons_cons a, ?_⟩
      erw [Fin.sum_univ_succ (n := as.length)]
      simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, hs0, signInt, ↓reduceIte, one_mul, List.sum_cons, Nat.cast_add]
      simp only [Fin.getElem_fin, signInt] at hsum
      linarith

private theorem partitionFeasible_iff_signed_sum (ws : List ℕ) :
    PartitionFeasible ws ↔
      ∃ s : Fin ws.length → Bool, ∑ i : Fin ws.length, signInt (s i) * (ws[i] : ℤ) = 0 := by
  constructor
  · rintro ⟨l, hl, he⟩
    obtain ⟨s, hs⟩ := sublist_signed_sum hl
    refine ⟨s, ?_⟩
    have : (l.sum : ℤ) * 2 = (ws.sum : ℤ) := by exact_mod_cast he
    linarith
  · rintro ⟨s, hs⟩
    obtain ⟨l, hl, hsum⟩ := signed_sum_sublist ws s
    rw [hs] at hsum
    exact ⟨l, hl, by omega⟩

private noncomputable def peVal (L i : ℕ) : ℕ :=
  nthOddPrime i ^ (3 * L + 4)

private noncomputable def qVal (L : ℕ) (ws : List ℕ) (i : ℕ) : ℕ :=
  ws.getD i 0 * peVal L i / 2 ^ (2 * L + 2)

private noncomputable def kVal (L : ℕ) (ws : List ℕ) (i : ℕ) : ℕ :=
  let q := qVal L ws i
  if nthOddPrime i ∣ q then q + 1 else q

private noncomputable def bVal (L n : ℕ) : ℕ :=
  ∏ i : Fin n, peVal L i

private noncomputable def mVal (L n i : ℕ) : ℕ :=
  ∏ j : Fin n, if (j : ℕ) = i then 1 else peVal L j

private noncomputable def x0Val (L : ℕ) (ws : List ℕ) : ℕ :=
  ∑ i : Fin ws.length, kVal L ws i * mVal L ws.length i

private noncomputable def reduceInst (L : ℕ) (ws : List ℕ) : QuadraticCongruencesInstance :=
  (x0Val L ws ^ 2, bVal L ws.length, bVal L ws.length / 2 ^ (2 * L + 4) + 1)

private theorem peVal_pos (L i : ℕ) : 0 < peVal L i :=
  pow_pos (nthOddPrime_prime i).pos _

private theorem peVal_gt (L n i : ℕ) (hn : n ≤ L) :
    4 * n * 2 ^ (2 * L + 2) < peVal L i := by
  have h1 : n < 2 ^ L := lt_of_le_of_lt hn Nat.lt_two_pow_self
  have h2 : 4 * n * 2 ^ (2 * L + 2) < 2 ^ (3 * L + 4) := by
    have hpow : 2 ^ (3 * L + 4) = 4 * 2 ^ L * 2 ^ (2 * L + 2) := by
      rw [show 4 = 2 ^ 2 by rfl, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [hpow]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h1 (by decide)) (by positivity)
  have h3 : 2 ^ (3 * L + 4) < 3 ^ (3 * L + 4) :=
    Nat.pow_lt_pow_left (by decide) (by omega)
  have h4 : 3 ^ (3 * L + 4) ≤ nthOddPrime i ^ (3 * L + 4) :=
    Nat.pow_le_pow_left (three_le_nthOddPrime i) _
  exact lt_of_lt_of_le (lt_trans h2 h3) h4

private theorem bVal_pos (L n : ℕ) : 0 < bVal L n :=
  Finset.prod_pos fun i _ => peVal_pos L i

private theorem mVal_pos (L n i : ℕ) : 0 < mVal L n i := by
  apply Finset.prod_pos
  intro j _
  split_ifs
  · exact Nat.zero_lt_one
  · exact peVal_pos L j

private theorem peVal_mul_mVal (L n : ℕ) (i : Fin n) :
    peVal L i * mVal L n i = bVal L n := by
  unfold bVal mVal
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin n => peVal L j) (Finset.mem_univ i)]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j : Fin n => if (j : ℕ) = (i : ℕ) then 1 else peVal L j) (Finset.mem_univ i)]
  simp only [↓reduceIte, one_mul]
  apply Finset.prod_congr rfl
  intro j hj
  have hne : (j : ℕ) ≠ (i : ℕ) := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  simp [hne]

private theorem peVal_dvd_mVal_of_ne (L n : ℕ) {i j : Fin n} (hne : j ≠ i) :
    peVal L i ∣ mVal L n j := by
  unfold mVal
  have hmem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
  have hne' : (i : ℕ) ≠ (j : ℕ) := fun h => hne (Fin.ext h.symm)
  simpa [hne'] using Finset.dvd_prod_of_mem
    (fun l : Fin n => if (l : ℕ) = (j : ℕ) then 1 else peVal L l) hmem

private theorem not_prime_dvd_mVal (L n : ℕ) (i : Fin n) :
    ¬ nthOddPrime i ∣ mVal L n i := by
  have hcop : Nat.Coprime (nthOddPrime i) (mVal L n i) := by
    apply Nat.Coprime.prod_right
    intro j _
    split_ifs with hji
    · exact Nat.coprime_one_right _
    · have hne : nthOddPrime i ≠ nthOddPrime j := fun heq =>
        hji (nthOddPrime_strictMono.injective heq).symm
      exact ((Nat.coprime_primes (nthOddPrime_prime i) (nthOddPrime_prime j)).mpr hne).pow_right _
  exact (nthOddPrime_prime i).coprime_iff_not_dvd.mp hcop

private theorem not_prime_dvd_kVal (L : ℕ) (ws : List ℕ) (i : ℕ) :
    ¬ nthOddPrime i ∣ kVal L ws i := by
  unfold kVal
  dsimp only
  split_ifs with h
  · intro h1
    exact (nthOddPrime_prime i).not_dvd_one ((Nat.dvd_add_right h).mp h1)
  · exact h

private theorem kVal_pos (L : ℕ) (ws : List ℕ) (i : ℕ) : 0 < kVal L ws i := by
  rcases Nat.eq_zero_or_pos (kVal L ws i) with h | h
  · exfalso
    exact not_prime_dvd_kVal L ws i (h ▸ dvd_zero _)
  · exact h

private theorem wellFormed_reduceInst {L : ℕ} {ws : List ℕ} (hne : ws ≠ []) :
    WellFormed (reduceInst L ws) := by
  refine ⟨?_, bVal_pos L ws.length, Nat.succ_pos _⟩
  have hpos : 0 < ws.length := List.length_pos_iff.mpr hne
  have hx : 0 < x0Val L ws := by
    have hmem : (⟨0, hpos⟩ : Fin ws.length) ∈ Finset.univ := Finset.mem_univ _
    have hterm : 0 < kVal L ws 0 * mVal L ws.length 0 :=
      Nat.mul_pos (kVal_pos L ws 0) (mVal_pos L ws.length 0)
    have hle : kVal L ws 0 * mVal L ws.length 0 ≤ x0Val L ws :=
      Finset.single_le_sum (f := fun j : Fin ws.length => kVal L ws j * mVal L ws.length j)
        (fun _ _ => Nat.zero_le _) hmem
    exact lt_of_lt_of_le hterm hle
  exact pow_pos hx 2

private theorem approx_term (L : ℕ) (ws : List ℕ) (i : Fin ws.length) :
    |((2 ^ (2 * L + 2) : ℕ) : ℤ) * (kVal L ws i : ℤ) -
        (ws[i] : ℤ) * (peVal L i : ℤ)| ≤ (2 ^ (2 * L + 2) : ℕ) := by
  set W := 2 ^ (2 * L + 2)
  change |(W : ℤ) * (kVal L ws i : ℤ) - (ws[i] : ℤ) * (peVal L i : ℤ)| ≤ (W : ℤ)
  have hW : 0 < W := by positivity
  have hget : ws.getD i 0 = ws[i] := by simp
  have hdm : W * qVal L ws i + ws[i] * peVal L i % W = ws[i] * peVal L i := by
    rw [qVal, hget, Nat.mul_comm W, Nat.div_add_mod']
  have hdmZ : (W : ℤ) * (qVal L ws i : ℤ) + ((ws[i] * peVal L i % W : ℕ) : ℤ) =
      (ws[i] : ℤ) * (peVal L i : ℤ) := by
    exact_mod_cast hdm
  have hmodZ : ((ws[i] * peVal L i % W : ℕ) : ℤ) < (W : ℤ) := by
    exact_mod_cast Nat.mod_lt (ws[i] * peVal L i) hW
  unfold kVal
  dsimp only
  split_ifs
  · rw [abs_le, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

private theorem error_sum_lt {L : ℕ} {ws : List ℕ} (hne : ws ≠ []) (hn : ws.length ≤ L) :
    4 * 2 ^ (2 * L + 2) * (∑ i : Fin ws.length, mVal L ws.length i) < bVal L ws.length := by
  set n := ws.length
  have hnpos : 0 < n := List.length_pos_iff.mpr hne
  have hneU : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hnpos⟩, Finset.mem_univ _⟩
  have hlt : ∑ i : Fin n, 4 * n * 2 ^ (2 * L + 2) * mVal L n i < ∑ _i : Fin n, bVal L n := by
    apply Finset.sum_lt_sum_of_nonempty hneU
    intro i _
    rw [← peVal_mul_mVal L n i]
    exact Nat.mul_lt_mul_of_pos_right (peVal_gt L n i hn) (mVal_pos L n i)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
  have hmul : n * (4 * 2 ^ (2 * L + 2) * ∑ i : Fin n, mVal L n i) < n * bVal L n := by
    linarith
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem odd_prime_pow_dvd_sub_or_add {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {x r : ℤ} (hr : ¬ ((p : ℤ) ∣ r)) (h : ((p ^ e : ℕ) : ℤ) ∣ x ^ 2 - r ^ 2) :
    ((p ^ e : ℕ) : ℤ) ∣ (x - r) ∨ ((p ^ e : ℕ) : ℤ) ∣ (x + r) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hfac : (p : ℤ) ^ e ∣ (x - r) * (x + r) := by
    rw [← Nat.cast_pow]
    convert h using 1
    ring
  have hnotboth : ¬ ((p : ℤ) ∣ (x - r) ∧ (p : ℤ) ∣ (x + r)) := by
    rintro ⟨h1, h2⟩
    have h2r : (p : ℤ) ∣ 2 * r := by
      have := dvd_sub h2 h1
      simpa [show x + r - (x - r) = 2 * r by ring] using this
    rcases hpZ.dvd_or_dvd h2r with h2 | hr'
    · have hle := Int.le_of_dvd (by norm_num) h2
      omega
    · exact hr hr'
  by_cases h1 : (p : ℤ) ∣ (x - r)
  · left
    have h2 : ¬ (p : ℤ) ∣ (x + r) := fun h2 => hnotboth ⟨h1, h2⟩
    have hcop : IsCoprime ((p : ℤ) ^ e) (x + r) :=
      (hpZ.coprime_iff_not_dvd.mpr h2).pow_left
    simpa [Nat.cast_pow] using hcop.dvd_of_dvd_mul_right hfac
  · right
    have hcop : IsCoprime ((p : ℤ) ^ e) (x - r) :=
      (hpZ.coprime_iff_not_dvd.mpr h1).pow_left
    simpa [Nat.cast_pow] using hcop.dvd_of_dvd_mul_left hfac

private theorem bVal_dvd_of_forall_peVal_dvd {L n : ℕ} {d : ℤ}
    (h : ∀ i : Fin n, ((peVal L i : ℕ) : ℤ) ∣ d) : ((bVal L n : ℕ) : ℤ) ∣ d := by
  unfold bVal
  rw [Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    have hne : nthOddPrime i ≠ nthOddPrime j := fun heq =>
      hij (Fin.ext (nthOddPrime_strictMono.injective heq))
    have hcopN : Nat.Coprime (peVal L i) (peVal L j) :=
      ((Nat.coprime_primes (nthOddPrime_prime i) (nthOddPrime_prime j)).mpr hne).pow _ _
    exact Nat.isCoprime_iff_coprime.mpr hcopN
  · intro i _
    exact h i

private theorem peVal_dvd_x0_sub_term (L : ℕ) (ws : List ℕ) (i : Fin ws.length) :
    ((peVal L i : ℕ) : ℤ) ∣ ((x0Val L ws : ℤ) - (kVal L ws i : ℤ) * (mVal L ws.length i : ℤ)) := by
  unfold x0Val
  rw [Nat.cast_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Nat.cast_mul, add_sub_cancel_left]
  apply Finset.dvd_sum
  intro j hj
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (peVal_dvd_mVal_of_ne L ws.length hne)) _

private theorem peVal_dvd_signed_sub (L : ℕ) (ws : List ℕ) (s : Fin ws.length → Bool)
    (i : Fin ws.length) :
    ((peVal L i : ℕ) : ℤ) ∣
      ((∑ j : Fin ws.length, signInt (s j) * ((kVal L ws j : ℤ) * (mVal L ws.length j : ℤ))) -
        signInt (s i) * (x0Val L ws : ℤ)) := by
  have hx : ((peVal L i : ℕ) : ℤ) ∣
      signInt (s i) * ((x0Val L ws : ℤ) - (kVal L ws i : ℤ) * (mVal L ws.length i : ℤ)) :=
    dvd_mul_of_dvd_right (peVal_dvd_x0_sub_term L ws i) _
  have hsum : ((peVal L i : ℕ) : ℤ) ∣
      (∑ j : Fin ws.length, signInt (s j) * ((kVal L ws j : ℤ) * (mVal L ws.length j : ℤ))) -
        signInt (s i) * ((kVal L ws i : ℤ) * (mVal L ws.length i : ℤ)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), add_sub_cancel_left]
    apply Finset.dvd_sum
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    exact dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (peVal_dvd_mVal_of_ne L ws.length hne)) _) _
  have hdiff := dvd_sub hsum hx
  convert hdiff using 1
  ring

private theorem reduceInst_feasible_iff {L : ℕ} {ws : List ℕ} (hne : ws ≠ [])
    (hn : ws.length ≤ L) (hsum : ws.sum < 2 ^ (2 * L + 2)) :
    PartitionFeasible ws ↔ QuadraticCongruencesFeasible (reduceInst L ws) := by
  rw [partitionFeasible_iff_signed_sum]
  set W : ℕ := 2 ^ (2 * L + 2)
  set b : ℕ := bVal L ws.length
  have hWpos : 0 < W := by positivity
  have hbpos : 0 < b := bVal_pos L ws.length
  have herr : 4 * (W : ℤ) * (∑ i : Fin ws.length, (mVal L ws.length i : ℤ)) < (b : ℤ) := by
    exact_mod_cast error_sum_lt hne hn
  have happrox (s : Fin ws.length → Bool) :
      |(W : ℤ) * (∑ i : Fin ws.length, signInt (s i) * ((kVal L ws i : ℤ) *
            (mVal L ws.length i : ℤ))) -
          (b : ℤ) * (∑ i : Fin ws.length, signInt (s i) * (ws[i] : ℤ))| ≤
        (W : ℤ) * (∑ i : Fin ws.length, (mVal L ws.length i : ℤ)) := by
    have hrewrite :
        (W : ℤ) * (∑ i : Fin ws.length, signInt (s i) * ((kVal L ws i : ℤ) *
            (mVal L ws.length i : ℤ))) -
          (b : ℤ) * (∑ i : Fin ws.length, signInt (s i) * (ws[i] : ℤ)) =
        ∑ i : Fin ws.length, signInt (s i) * (mVal L ws.length i : ℤ) *
          ((W : ℤ) * (kVal L ws i : ℤ) - (ws[i] : ℤ) * (peVal L i : ℤ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hbm : (b : ℤ) = (peVal L i : ℤ) * (mVal L ws.length i : ℤ) := by
        exact_mod_cast (peVal_mul_mVal L ws.length i).symm
      rw [hbm]
      ring
    rw [hrewrite]
    calc
      |∑ i : Fin ws.length, signInt (s i) * (mVal L ws.length i : ℤ) *
          ((W : ℤ) * (kVal L ws i : ℤ) - (ws[i] : ℤ) * (peVal L i : ℤ))|
        ≤ ∑ i : Fin ws.length, |signInt (s i) * (mVal L ws.length i : ℤ) *
          ((W : ℤ) * (kVal L ws i : ℤ) - (ws[i] : ℤ) * (peVal L i : ℤ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin ws.length, (W : ℤ) * (mVal L ws.length i : ℤ) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, abs_mul, abs_signInt, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have ha := approx_term L ws i
          have hm0 : (0 : ℤ) ≤ (mVal L ws.length i : ℤ) := Nat.cast_nonneg _
          nlinarith
      _ = (W : ℤ) * (∑ i : Fin ws.length, (mVal L ws.length i : ℤ)) := by
          rw [← Finset.mul_sum]
  constructor
  · rintro ⟨s, hs⟩
    let Y : ℤ := ∑ i : Fin ws.length, signInt (s i) * ((kVal L ws i : ℤ) * (mVal L ws.length i : ℤ))
    have hYne : Y ≠ 0 := by
      intro hY0
      have h0pos : 0 < ws.length := List.length_pos_iff.mpr hne
      let i0 : Fin ws.length := ⟨0, h0pos⟩
      have hdvd1 := peVal_dvd_signed_sub L ws s i0
      have hdvd2 := peVal_dvd_x0_sub_term L ws i0
      have hp_dvd_pe : ((nthOddPrime 0 : ℕ) : ℤ) ∣ ((peVal L 0 : ℕ) : ℤ) :=
        Int.ofNat_dvd.mpr (dvd_pow_self _ (by omega))
      have hdvdY : ((nthOddPrime 0 : ℕ) : ℤ) ∣
          (Y - signInt (s i0) * ((kVal L ws 0 : ℤ) * (mVal L ws.length 0 : ℤ))) := by
        have := dvd_add hdvd1 (dvd_mul_of_dvd_right hdvd2 (signInt (s i0)))
        have heq : Y - signInt (s i0) * (x0Val L ws : ℤ) +
            signInt (s i0) * ((x0Val L ws : ℤ) - (kVal L ws 0 : ℤ) * (mVal L ws.length 0 : ℤ)) =
            Y - signInt (s i0) * ((kVal L ws 0 : ℤ) * (mVal L ws.length 0 : ℤ)) := by ring
        rw [heq] at this
        exact dvd_trans hp_dvd_pe this
      rw [hY0, zero_sub, dvd_neg] at hdvdY
      have hpZ : Prime (nthOddPrime 0 : ℤ) :=
        Nat.prime_iff_prime_int.mp (nthOddPrime_prime 0)
      rcases hpZ.dvd_or_dvd hdvdY with hsign | hkm
      · cases hsi : s i0
        · rw [hsi, signInt, ite_eq_right Bool.false_ne_true, dvd_neg] at hsign
          exact (nthOddPrime_prime 0).not_dvd_one (Int.ofNat_dvd.mp hsign)
        · rw [hsi, signInt, ite_eq_left rfl] at hsign
          exact (nthOddPrime_prime 0).not_dvd_one (Int.ofNat_dvd.mp hsign)
      · rcases hpZ.dvd_or_dvd hkm with hk | hm
        · exact not_prime_dvd_kVal L ws 0 (Int.ofNat_dvd.mp hk)
        · exact not_prime_dvd_mVal L ws.length i0 (Int.ofNat_dvd.mp hm)
    have hYlt : 4 * (W : ℤ) * |Y| < (b : ℤ) := by
      have ha := happrox s
      rw [hs, mul_zero, sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg W)] at ha
      linarith
    refine ⟨Y.natAbs, Int.natAbs_pos.mpr hYne, ?_, ?_⟩
    · change Y.natAbs < b / 2 ^ (2 * L + 4) + 1
      have h4W : 2 ^ (2 * L + 4) = 4 * W := by
        change 2 ^ (2 * L + 4) = 4 * 2 ^ (2 * L + 2)
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]
        congr 1
        omega
      rw [h4W]
      have hnat : 4 * W * Y.natAbs < b := by
        have hcast : (Y.natAbs : ℤ) = |Y| := Int.natCast_natAbs Y
        exact_mod_cast (hcast ▸ hYlt)
      have hle : Y.natAbs ≤ b / (4 * W) := by
        rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]
        exact hnat.le
      omega
    · change Y.natAbs ^ 2 ≡ x0Val L ws ^ 2 [MOD b]
      rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
      rw [show ((x0Val L ws ^ 2 : ℕ) : ℤ) - ((Y.natAbs ^ 2 : ℕ) : ℤ) =
          (x0Val L ws : ℤ) ^ 2 - Y ^ 2 by push_cast; rw [sq_abs]]
      apply bVal_dvd_of_forall_peVal_dvd
      intro i
      have h1 := peVal_dvd_signed_sub L ws s i
      have h2 : (x0Val L ws : ℤ) ^ 2 - Y ^ 2 =
          -(Y - signInt (s i) * (x0Val L ws : ℤ)) *
            (Y + signInt (s i) * (x0Val L ws : ℤ)) := by
        have hsq := signInt_sq (s i)
        calc
          (x0Val L ws : ℤ) ^ 2 - Y ^ 2 = (signInt (s i) * (x0Val L ws : ℤ)) ^ 2 - Y ^ 2 := by
            rw [mul_pow, hsq, one_mul]
          _ = -(Y - signInt (s i) * (x0Val L ws : ℤ)) *
                (Y + signInt (s i) * (x0Val L ws : ℤ)) := by ring
      rw [h2]
      exact dvd_mul_of_dvd_left (dvd_neg.mpr h1) _
  · rintro ⟨x, hx0, hxc, hmod⟩
    change x < b / 2 ^ (2 * L + 4) + 1 at hxc
    change x ^ 2 ≡ x0Val L ws ^ 2 [MOD b] at hmod
    have h4Wx : 4 * W * x ≤ b := by
      have h4W : 2 ^ (2 * L + 4) = 4 * W := by
        change 2 ^ (2 * L + 4) = 4 * 2 ^ (2 * L + 2)
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]
        congr 1
        omega
      rw [h4W] at hxc
      have hle : x ≤ b / (4 * W) := Nat.lt_succ_iff.mp hxc
      have := (Nat.le_div_iff_mul_le (by positivity)).mp hle
      linarith
    have hb_dvd : (b : ℤ) ∣ (x : ℤ) ^ 2 - (x0Val L ws : ℤ) ^ 2 := by
      have h1 := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)
      simpa using h1
    have hsign_exists : ∀ i : Fin ws.length, ∃ b_i : Bool,
        ((peVal L i : ℕ) : ℤ) ∣ ((x : ℤ) - signInt b_i * (x0Val L ws : ℤ)) := by
      intro i
      have hpe_dvd_b : ((peVal L i : ℕ) : ℤ) ∣ (b : ℤ) :=
        Int.ofNat_dvd.mpr ⟨mVal L ws.length i, (peVal_mul_mVal L ws.length i).symm⟩
      have hpe_dvd : ((peVal L i : ℕ) : ℤ) ∣ (x : ℤ) ^ 2 - (x0Val L ws : ℤ) ^ 2 :=
        dvd_trans hpe_dvd_b hb_dvd
      have hnot_dvd : ¬ ((nthOddPrime i : ℕ) : ℤ) ∣ (x0Val L ws : ℤ) := by
        intro hd
        have hp_dvd_pe : ((nthOddPrime i : ℕ) : ℤ) ∣ ((peVal L i : ℕ) : ℤ) :=
          Int.ofNat_dvd.mpr (dvd_pow_self _ (by omega))
        have h1 := dvd_trans hp_dvd_pe (peVal_dvd_x0_sub_term L ws i)
        have h2 : ((nthOddPrime i : ℕ) : ℤ) ∣ (kVal L ws i : ℤ) * (mVal L ws.length i : ℤ) := by
          have := dvd_sub hd h1
          simpa using this
        have hpZ : Prime (nthOddPrime i : ℤ) :=
          Nat.prime_iff_prime_int.mp (nthOddPrime_prime i)
        rcases hpZ.dvd_or_dvd h2 with hk | hm
        · exact not_prime_dvd_kVal L ws i (Int.ofNat_dvd.mp hk)
        · exact not_prime_dvd_mVal L ws.length i (Int.ofNat_dvd.mp hm)
      rcases odd_prime_pow_dvd_sub_or_add (nthOddPrime_prime i) (three_le_nthOddPrime i)
          hnot_dvd hpe_dvd with hminus | hplus
      · exact ⟨true, by simpa [peVal, signInt] using hminus⟩
      · exact ⟨false, by simpa [peVal, signInt, sub_neg_eq_add] using hplus⟩
    choose s hs using hsign_exists
    let Y : ℤ := ∑ i : Fin ws.length, signInt (s i) * ((kVal L ws i : ℤ) * (mVal L ws.length i : ℤ))
    have hb_dvd_xy : (b : ℤ) ∣ ((x : ℤ) - Y) := by
      apply bVal_dvd_of_forall_peVal_dvd
      intro i
      have h1 := hs i
      have h2 := peVal_dvd_signed_sub L ws s i
      have h3 := dvd_sub h1 h2
      convert h3 using 1
      ring
    obtain ⟨m, hm⟩ := hb_dvd_xy
    have hx_eq : (x : ℤ) = Y + (b : ℤ) * m := by linarith
    let S : ℤ := ∑ i : Fin ws.length, signInt (s i) * (ws[i] : ℤ)
    let K : ℤ := m * (W : ℤ) + S
    have hdiff : |(W : ℤ) * (x : ℤ) - (b : ℤ) * K| ≤
        (W : ℤ) * (∑ i : Fin ws.length, (mVal L ws.length i : ℤ)) := by
      have heq : (W : ℤ) * (x : ℤ) - (b : ℤ) * K = (W : ℤ) * Y - (b : ℤ) * S := by
        dsimp only [K]
        rw [hx_eq]
        ring
      rw [heq]
      exact happrox s
    have h4diff : |4 * (W : ℤ) * (x : ℤ) - 4 * (b : ℤ) * K| < (b : ℤ) := by
      have h1 : |4 * ((W : ℤ) * (x : ℤ) - (b : ℤ) * K)| =
          4 * |(W : ℤ) * (x : ℤ) - (b : ℤ) * K| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4)]
      have h2 : 4 * ((W : ℤ) * (x : ℤ) - (b : ℤ) * K) =
          4 * (W : ℤ) * (x : ℤ) - 4 * (b : ℤ) * K := by ring
      rw [← h2, h1]
      linarith
    have hK0 : K = 0 := by
      rw [abs_lt] at h4diff
      have h4WxZ : 4 * (W : ℤ) * (x : ℤ) ≤ (b : ℤ) := by exact_mod_cast h4Wx
      have h4Wxpos : 0 < 4 * (W : ℤ) * (x : ℤ) := by positivity
      have hbZ : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hbpos
      have hlo : -(b : ℤ) < 4 * (b : ℤ) * K := by linarith
      have hhi : 4 * (b : ℤ) * K < 2 * (b : ℤ) := by linarith
      have hlo' : (-1 : ℤ) < 4 * K := by nlinarith
      have hhi' : 4 * K < 2 := by nlinarith
      omega
    have hSbound : |S| < (W : ℤ) := by
      have h1 : |S| ≤ ∑ i : Fin ws.length, (ws[i] : ℤ) := by
        calc
          |S| ≤ ∑ i : Fin ws.length, |signInt (s i) * (ws[i] : ℤ)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin ws.length, (ws[i] : ℤ) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [abs_mul, abs_signInt, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have h2 : (∑ i : Fin ws.length, (ws[i] : ℤ)) = (ws.sum : ℤ) := by
        rw [← Nat.cast_sum, ← Fin.sum_ofFn]
        simp only [Fin.getElem_fin, List.ofFn_getElem]
      have h3 : (ws.sum : ℤ) < (W : ℤ) := by exact_mod_cast hsum
      linarith
    have hm0 : m = 0 := by
      have heq : m * (W : ℤ) = -S := by dsimp only [K] at hK0; linarith
      have habs : |m| * (W : ℤ) < (W : ℤ) := by
        have h1 : |m * (W : ℤ)| = |m| * (W : ℤ) := by
          rw [abs_mul, Int.abs_natCast]
        rw [← h1, heq, abs_neg]
        exact hSbound
      have hWZ : (0 : ℤ) < (W : ℤ) := by exact_mod_cast hWpos
      have hm1 : |m| < 1 := by nlinarith
      rw [abs_lt] at hm1
      omega
    refine ⟨s, ?_⟩
    dsimp only [K] at hK0
    rw [hm0, zero_mul, zero_add] at hK0
    exact hK0

/-! ### Polynomial-time bit-level combinators -/

private theorem polyUnary {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => List.replicate (f s).length false) := by
  have h := hf.comp (polySize Polynomial.X)
  simpa only [Function.comp_def, Polynomial.eval_X] using h

private theorem polyEncodeLen : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  have h := CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame
  convert h using 2 with x
  simpa using (firstFrame_delimit (encodeNat x.length) []).symm

private theorem encodeNat_drop (n t : ℕ) : (encodeNat n).drop t = encodeNat (n / 2 ^ t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.drop_add_one_eq_tail_drop, ih, tail_encodeNat, Nat.div_div_eq_div_mul, pow_succ]

-- Dropping `u.length` leading bits from `x`, on `delimit u ++ x`.
private def dropStep (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem polyDropStep : IsPolyTime dropStep :=
  polyIte (polyFirstFrame.comp polyIsEmpty) isPolyTime_id
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))

private theorem length_dropStep (s : Bits) : (dropStep s).length ≤ s.length := by
  have h := length_frames s
  unfold dropStep
  split
  · exact le_rfl
  next hne =>
    have hpos : 0 < (firstFrame s).length := by
      cases hf : firstFrame s with
      | nil => simp [hf] at hne
      | cons _ _ => simp
    simp only [List.length_append, length_delimit, List.length_tail]
    omega

private theorem dropStep_run (k : ℕ) (u x : Bits) (hk : u.length ≤ k) :
    afterFrame (dropStep^[k] (delimit u ++ x)) = x.drop u.length := by
  induction k generalizing u x with
  | zero =>
    obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp
  | succ k ih =>
    cases u with
    | nil =>
      have hfix : dropStep (delimit [] ++ x) = delimit [] ++ x := by simp [dropStep]
      rw [Function.iterate_fixed hfix]
      simp
    | cons b u =>
      rw [Function.iterate_succ_apply]
      have hs : dropStep (delimit (b :: u) ++ x) = delimit u ++ x.tail := by
        simp [dropStep]
      rw [hs, ih u x.tail (by simpa using hk), List.length_cons]
      cases x <;> simp

private def dropBits (u x : Bits) : Bits :=
  x.drop u.length

private theorem polyDropBits {u x : Bits → Bits} (hu : IsPolyTime u) (hx : IsPolyTime x) :
    IsPolyTime (fun s => dropBits (u s) (x s)) := by
  have hiter := polyDropStep.iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_dropStep s
    omega)
  have h := ((polyPack hu hx).comp hiter).comp polyAfterFrame
  convert h using 2 with s
  simp only [Function.comp_apply, dropBits]
  exact (dropStep_run _ (u s) (x s) (by
    rw [length_bitEncode_bits, List.length_append, length_delimit]; omega)).symm

-- Unary addition modulo `p.length`: correct when `a.length < p.length` and `b.length < p.length`.
private def addMod (p a b : Bits) : Bits :=
  let s := a ++ b
  if decide (p.length ≤ s.length) then dropBits p s else s

private theorem polyAddMod {p a b : Bits → Bits} (hp : IsPolyTime p) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime (fun s => addMod (p s) (a s) (b s)) :=
  polyIte ((polyPair (polyAppend ha hb) hp).comp polyLengthLe)
    (polyDropBits hp (polyAppend ha hb)) (polyAppend ha hb)

private theorem length_addMod {p a b : Bits} (ha : a.length < p.length) (hb : b.length < p.length) :
    (addMod p a b).length = (a.length + b.length) % p.length := by
  unfold addMod dropBits
  dsimp only
  split_ifs with h
  · rw [decide_eq_true_eq, List.length_append] at h
    rw [List.length_drop, List.length_append]
    have : a.length + b.length = (a.length + b.length - p.length) + p.length := by omega
    conv_rhs => rw [this]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [decide_eq_true_eq, not_le, List.length_append] at h
    rw [List.length_append, Nat.mod_eq_of_lt h]

-- Divisibility of a binary number `q` by a unary modulus `p` (correct for `2 ≤ p.length`).
private def remPack (p qs pw acc : Bits) : Bits :=
  delimit p ++ (delimit qs ++ (delimit pw ++ (delimit (dropBits pw p) ++
    (delimit acc ++ delimit (dropBits acc p)))))

private def remNext (s : Bits) : Bits :=
  let p := firstFrame s
  let r1 := afterFrame s
  let qs := firstFrame r1
  let r2 := afterFrame r1
  let pw := firstFrame r2
  let r3 := afterFrame r2
  let r4 := afterFrame r3
  let acc := firstFrame r4
  let acc' := if qs.headD false then addMod p acc pw else acc
  let pw' := addMod p pw pw
  remPack p qs.tail pw' acc'

private def remStep (s : Bits) : Bits :=
  if (firstFrame (afterFrame s)).isEmpty then s
  else if decide ((remNext s).length ≤ s.length) then remNext s else s

private theorem polyRemStep : IsPolyTime remStep := by
  have hp := polyFirstFrame
  have hr1 := polyAfterFrame
  have hqs := hr1.comp polyFirstFrame
  have hr2 := hr1.comp polyAfterFrame
  have hpw := hr2.comp polyFirstFrame
  have hr3 := hr2.comp polyAfterFrame
  have hr4 := hr3.comp polyAfterFrame
  have hacc := hr4.comp polyFirstFrame
  have hacc' := polyIte (polyHead hqs) (polyAddMod hp hacc hpw) hacc
  have hpw' := polyAddMod hp hpw hpw
  have hnext : IsPolyTime remNext :=
    polyPack hp (polyPack (hqs.comp polyTail) (polyPack hpw'
      (polyPack (polyDropBits hpw' hp) (polyPack hacc'
        ((polyDropBits hacc' hp).comp polyDelimit)))))
  exact polyIte (hqs.comp polyIsEmpty) isPolyTime_id
    (polyIte ((polyPair isPolyTime_id hnext).comp polyLengthLe) hnext isPolyTime_id)

private theorem length_remStep (s : Bits) : (remStep s).length ≤ s.length := by
  unfold remStep
  split
  · exact le_rfl
  · split
    next h => exact of_decide_eq_true h
    · exact le_rfl

private theorem length_remPack {p qs pw acc : Bits} (hpw : pw.length ≤ p.length)
    (hacc : acc.length ≤ p.length) :
    (remPack p qs pw acc).length = 6 * p.length + 2 * qs.length + 6 := by
  simp only [remPack, dropBits, List.length_append, length_delimit, List.length_drop]
  omega

private theorem remStep_run (p : Bits) (hp : 0 < p.length) :
    ∀ (k : ℕ) (qs pw acc : Bits), qs.length ≤ k → pw.length < p.length → acc.length < p.length →
      (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame
        (remStep^[k] (remPack p qs pw acc))))))).length =
      (acc.length + bitsVal qs * pw.length) % p.length := by
  intro k
  induction k with
  | zero =>
    intro qs pw acc hq hpw hacc
    obtain rfl : qs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [remPack, bitsVal, Nat.mod_eq_of_lt hacc]
  | succ k ih =>
    intro qs pw acc hq hpw hacc
    cases qs with
    | nil =>
      have hfix : remStep (remPack p [] pw acc) = remPack p [] pw acc := by
        simp [remStep, remPack]
      rw [Function.iterate_fixed hfix]
      simp [remPack, bitsVal, Nat.mod_eq_of_lt hacc]
    | cons b qs =>
      rw [Function.iterate_succ_apply]
      let acc' := if b then addMod p acc pw else acc
      let pw' := addMod p pw pw
      have hpw' : pw'.length < p.length := by
        rw [length_addMod hpw hpw]
        exact Nat.mod_lt _ hp
      have hacc' : acc'.length < p.length := by
        cases b <;> dsimp only [acc']
        · simpa using hacc
        · rw [ite_eq_left rfl, length_addMod hacc hpw]
          exact Nat.mod_lt _ hp
      have hnext : remNext (remPack p (b :: qs) pw acc) = remPack p qs pw' acc' := by
        simp [remNext, remPack, acc', pw']
      have hlen : (remPack p qs pw' acc').length ≤ (remPack p (b :: qs) pw acc).length := by
        rw [length_remPack hpw'.le hacc'.le, length_remPack hpw.le hacc.le, List.length_cons]
        omega
      have hne : (firstFrame (afterFrame (remPack p (b :: qs) pw acc))).isEmpty = false := by
        simp [remPack]
      have hstep : remStep (remPack p (b :: qs) pw acc) = remPack p qs pw' acc' := by
        simp only [remStep, hne, Bool.false_eq_true, ↓reduceIte, hnext, hlen, decide_true]
      rw [hstep, ih qs pw' acc' (by simpa using hq) hpw' hacc']
      have hpw'_eq : pw'.length = (2 * pw.length) % p.length := by
        rw [length_addMod hpw hpw, two_mul]
      have hacc'_eq : acc'.length = (acc.length + b.toNat * pw.length) % p.length := by
        cases b <;> dsimp only [acc']
        · simp [Nat.mod_eq_of_lt hacc]
        · rw [ite_eq_left rfl, length_addMod hacc hpw]; simp
      have hbv : bitsVal (b :: qs) = b.toNat + 2 * bitsVal qs := by
        cases b <;> simp [bitsVal, two_mul, add_comm]
      rw [hacc'_eq, hpw'_eq, hbv]
      conv_lhs => rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
        ← Nat.add_mod]
      congr 1
      ring

private def unaryDvdBin (p q : Bits) : Bool :=
  let s := remPack p (normalizeNat q) [false] []
  (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame
    (remStep^[(bitEncode s).length + 1] s)))))).isEmpty

private theorem polyUnaryDvdBin {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime (fun s => unaryDvdBin (p s) (q s)) := by
  have hinit : IsPolyTime (fun s => remPack (p s) (normalizeNat (q s)) [false] []) :=
    polyPack hp (polyPack (hq.comp NormalizeMachine.isPolyTime_normalizeNat)
      (polyPack (polyConst [false]) (polyPack (polyDropBits (polyConst [false]) hp)
        (polyPack (polyConst []) ((polyDropBits (polyConst []) hp).comp polyDelimit)))))
  have hiter := polyRemStep.iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_remStep s
    omega)
  have hextract := (((polyAfterFrame.comp polyAfterFrame).comp
    (polyAfterFrame.comp polyAfterFrame)).comp polyFirstFrame).comp polyIsEmpty
  exact (hinit.comp hiter).comp hextract

private theorem unaryDvdBin_eq {p q : Bits} (hp : 2 ≤ p.length) :
    unaryDvdBin p q = decide (p.length ∣ decodeNat q) := by
  unfold unaryDvdBin
  set s := remPack p (normalizeNat q) [false] []
  have hk : (normalizeNat q).length ≤ (bitEncode s).length + 1 := by
    rw [length_bitEncode_bits]
    simp only [s, remPack, List.length_append, length_delimit]
    omega
  have hlen := remStep_run p (by omega) ((bitEncode s).length + 1) (normalizeNat q) [false] []
    hk (by simp; omega) (by simp; omega)
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.eq_nil_iff_length_eq_zero, hlen,
    normalizeNat_eq_encode_decode, bitsVal_encodeNat]
  simp [Nat.dvd_iff_mod_eq_zero]

-- Exponentiation `encodeNat (decodeNat a ^ u.length)` using padded iteration.
private def powPad (u a : Bits) : Bits :=
  (List.range u.length).flatMap fun _ => a ++ [false, false]

private theorem polyPowPad {u a : Bits → Bits} (hu : IsPolyTime u) (ha : IsPolyTime a) :
    IsPolyTime (fun s => powPad (u s) (a s)) := by
  have h := polyFlatMapRange (n := fun s => (u s).length)
    (f := fun s _ => a s ++ [false, false])
    (polyUnary hu)
    (polyAppend (polyAfterFrame.comp ha) (polyConst [false, false]))
  simpa [powPad] using h

private theorem length_powPad (u a : Bits) : (powPad u a).length = u.length * (a.length + 2) := by
  unfold powPad
  rw [List.length_flatMap]
  simp [List.sum_replicate]

private def powPack (u a acc : Bits) : Bits :=
  delimit u ++ (delimit a ++ (delimit (powPad u a) ++ acc))

private def powNext (s : Bits) : Bits :=
  let u := firstFrame s
  let a := firstFrame (afterFrame s)
  let acc := afterFrame (afterFrame (afterFrame s))
  powPack u.tail a (encodeNat (decodeNat acc * decodeNat a))

private def powStep (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else if decide ((powNext s).length ≤ s.length) then powNext s else s

private theorem polyPowStep : IsPolyTime powStep := by
  have hu := polyFirstFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hacc := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hu' := hu.comp polyTail
  have hacc' := polyEncodeMul hacc ha
  have hnext : IsPolyTime powNext :=
    polyPack hu' (polyPack ha (polyPack (polyPowPad hu' ha) hacc'))
  exact polyIte (hu.comp polyIsEmpty) isPolyTime_id
    (polyIte ((polyPair isPolyTime_id hnext).comp polyLengthLe) hnext isPolyTime_id)

private theorem length_powStep (s : Bits) : (powStep s).length ≤ s.length := by
  unfold powStep
  split
  · exact le_rfl
  · split
    next h => exact of_decide_eq_true h
    · exact le_rfl

private theorem powStep_run (k : ℕ) (u : Bits) (base v : ℕ) (hk : u.length ≤ k) :
    afterFrame (afterFrame (afterFrame
      (powStep^[k] (powPack u (encodeNat base) (encodeNat v))))) =
      encodeNat (v * base ^ u.length) := by
  induction k generalizing u v with
  | zero =>
    obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [powPack]
  | succ k ih =>
    cases u with
    | nil =>
      have hfix : powStep (powPack [] (encodeNat base) (encodeNat v)) =
          powPack [] (encodeNat base) (encodeNat v) := by
        simp [powStep, powPack]
      rw [Function.iterate_fixed hfix]
      simp [powPack]
    | cons b u =>
      rw [Function.iterate_succ_apply]
      have hnext : powNext (powPack (b :: u) (encodeNat base) (encodeNat v)) =
          powPack u (encodeNat base) (encodeNat (v * base)) := by
        simp [powNext, powPack]
      have hsize : (v * base).size ≤ v.size + base.size := by
        rw [Nat.size_le, pow_add]
        exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self v) (Nat.lt_size_self base)
      have hlen : (powPack u (encodeNat base) (encodeNat (v * base))).length ≤
          (powPack (b :: u) (encodeNat base) (encodeNat v)).length := by
        simp only [powPack, List.length_append, length_delimit, length_powPad,
          BinaryNatEncoding.length_encodeNat, List.length_cons, Nat.succ_mul]
        omega
      have hne :
          (firstFrame (powPack (b :: u) (encodeNat base) (encodeNat v))).isEmpty = false := by
        simp [powPack]
      have hstep : powStep (powPack (b :: u) (encodeNat base) (encodeNat v)) =
          powPack u (encodeNat base) (encodeNat (v * base)) := by
        simp only [powStep, hne, Bool.false_eq_true, ↓reduceIte, hnext, hlen, decide_true]
      rw [hstep, ih u (v * base) (by simpa using hk), List.length_cons, pow_succ', mul_assoc]

private def powBin (a u : Bits) : Bits :=
  encodeNat (decodeNat a ^ u.length)

private theorem polyPowBin {a u : Bits → Bits} (ha : IsPolyTime a) (hu : IsPolyTime u) :
    IsPolyTime (fun s => powBin (a s) (u s)) := by
  have han := ha.comp NormalizeMachine.isPolyTime_normalizeNat
  have hinit : IsPolyTime (fun s => powPack (u s) (normalizeNat (a s)) (encodeNat 1)) :=
    polyPack hu (polyPack han (polyPack (polyPowPad hu han) (polyConst (encodeNat 1))))
  have hiter := polyPowStep.iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_powStep s
    omega)
  have h := (hinit.comp hiter).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
  convert h using 2 with s
  simp only [Function.comp_apply, powBin, normalizeNat_eq_encode_decode]
  have hk : (u s).length ≤
      (bitEncode (powPack (u s) (encodeNat (decodeNat (a s))) (encodeNat 1))).length + 1 := by
    rw [length_bitEncode_bits]
    simp only [powPack, List.length_append, length_delimit]
    omega
  simpa using (powStep_run _ (u s) (decodeNat (a s)) 1 hk).symm

-- Product of a sequence of self-delimiting binary frames.
private def prodStep (s : Bits) : Bits :=
  let xs := firstFrame s
  let acc := afterFrame s
  if xs.isEmpty then s
  else delimit (afterFrame xs) ++ encodeNat (decodeNat acc * decodeNat (firstFrame xs))

private theorem polyProdStep : IsPolyTime prodStep :=
  polyIte (polyFirstFrame.comp polyIsEmpty) isPolyTime_id
    (polyPack (polyFirstFrame.comp polyAfterFrame)
      (polyEncodeMul polyAfterFrame (polyFirstFrame.comp polyFirstFrame)))

private theorem length_prodStep (s : Bits) : (prodStep s).length ≤ s.length + 3 := by
  have h1 := length_frames s
  have h2 := length_frames (firstFrame s)
  have ha := length_normalizeNat_le (afterFrame s)
  have hb := length_normalizeNat_le (firstFrame (firstFrame s))
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at ha hb
  have hsize : (decodeNat (afterFrame s) * decodeNat (firstFrame (firstFrame s))).size ≤
      (afterFrame s).length + (firstFrame (firstFrame s)).length + 2 := by
    rw [Nat.size_le]
    have hlt := Nat.mul_lt_mul_of_lt_of_lt
      (Nat.lt_size_self (decodeNat (afterFrame s)))
      (Nat.lt_size_self (decodeNat (firstFrame (firstFrame s))))
    have hpow : 2 ^ (decodeNat (afterFrame s)).size *
        2 ^ (decodeNat (firstFrame (firstFrame s))).size ≤
        2 ^ ((afterFrame s).length + (firstFrame (firstFrame s)).length + 2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le hlt hpow
  unfold prodStep
  dsimp only
  split
  · omega
  · simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    omega

private theorem prodStep_run (k : ℕ) (bs : List Bits) (acc : ℕ) (hk : bs.length ≤ k) :
    afterFrame (prodStep^[k] (delimit (bs.map delimit).flatten ++ encodeNat acc)) =
      encodeNat (acc * (bs.map decodeNat).prod) := by
  induction k generalizing bs acc with
  | zero =>
    obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp
  | succ k ih =>
    cases bs with
    | nil =>
      simp only [List.map_nil, List.flatten_nil, List.prod_nil, mul_one]
      have hfix : prodStep (delimit [] ++ encodeNat acc) = delimit [] ++ encodeNat acc := by
        simp [prodStep]
      rw [Function.iterate_fixed hfix]
      simp
    | cons b bs =>
      rw [Function.iterate_succ_apply]
      have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
        cases b <;> simp [delimit]
      have hs : prodStep (delimit ((b :: bs).map delimit).flatten ++ encodeNat acc) =
          delimit (bs.map delimit).flatten ++ encodeNat (acc * decodeNat b) := by
        simp [prodStep, hne]
      rw [hs, ih bs (acc * decodeNat b) (by simpa using hk), List.map_cons, List.prod_cons,
        mul_assoc]

private def listProdBits (xs : Bits) : Bits :=
  let s := delimit xs ++ encodeNat 1
  afterFrame (prodStep^[(bitEncode s).length + 1] s)

private theorem polyListProdBits : IsPolyTime listProdBits := by
  have hiter := polyProdStep.iterate 9 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_prodStep s
    omega)
  exact ((polyPack isPolyTime_id (polyConst (encodeNat 1))).comp hiter).comp polyAfterFrame

private theorem listProdBits_frames (bs : List Bits) :
    listProdBits (bs.map delimit).flatten = encodeNat (bs.map decodeNat).prod := by
  unfold listProdBits
  have hk : bs.length ≤
      (bitEncode (delimit (bs.map delimit).flatten ++ encodeNat 1)).length + 1 := by
    have hbl := blocks_length_le (undelimitBlocks_flatten_delimit bs)
    rw [length_bitEncode_bits, List.length_append, length_delimit]
    omega
  simpa using prodStep_run _ bs 1 hk

-- Sum of a sequence of self-delimiting binary frames via the PARTITION-to-SUBSET-SUM map.
private def listSumBits (xs : Bits) : Bits :=
  firstFrame (Partition.reduceToSubsetSum xs)

private theorem polyListSumBits : IsPolyTime listSumBits :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem listSumBits_frames (bs : List Bits) :
    listSumBits (bs.map delimit).flatten = encodeNat (bs.map decodeNat).sum := by
  have hd : bitDecode (α := List ℕ) (bs.map delimit).flatten = some (bs.map decodeNat) := by
    rw [decode_list_nat, undelimitBlocks_flatten_delimit]
    rfl
  simp [listSumBits, Partition.reduceToSubsetSum, hd, Cslib.Complexity.Karp.encodeSS]

/-! ### Assembling the polynomial-time reduction -/

private def natRangeBits (u : Bits) : Bits :=
  (List.range u.length).flatMap fun d => delimit (encodeNat d)

private theorem polyNatRangeBits : IsPolyTime natRangeBits := by
  unfold natRangeBits
  exact polyFlatMapRange (n := fun u : Bits => u.length)
    (f := fun _ d => delimit (encodeNat d))
    (polyUnary isPolyTime_id)
    (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength)

private theorem natRangeBits_eq (u : Bits) :
    natRangeBits u = (((List.range u.length).map encodeNat).map delimit).flatten := by
  simp [natRangeBits, List.flatMap_def, List.map_map, Function.comp_def]

private def mulEqTest (c q : Bits) : Bool :=
  decide (decodeNat (firstFrame c) * decodeNat q = decodeNat (afterFrame c))

private theorem polyMulEqTest : IsPolyTime (fun s => mulEqTest (firstFrame s) (afterFrame s)) := by
  have h := polyNatEq (polyEncodeMul (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
    (polyFirstFrame.comp polyAfterFrame)
  convert h using 2 with s
  simp [mulEqTest]

private def factorOuterTest (c d : Bits) : Bool :=
  anyF mulEqTest (delimit d ++ firstFrame c) (afterFrame c)

private theorem polyFactorOuterTest :
    IsPolyTime (fun s => factorOuterTest (firstFrame s) (afterFrame s)) :=
  polyAnyF polyMulEqTest (polyPack polyAfterFrame (polyFirstFrame.comp polyFirstFrame))
    (polyFirstFrame.comp polyAfterFrame)

private def isOddPrimeWord (u : Bits) : Bool :=
  !u.tail.tail.isEmpty &&
    !anyF factorOuterTest (delimit (encodeNat u.length) ++ natRangeBits u) (natRangeBits u)

private theorem polyIsOddPrimeWord : IsPolyTime isOddPrimeWord :=
  IsPolyTime.combine Bool.and
    (polyNotB ((polyTail.comp polyTail).comp polyIsEmpty))
    (polyNotB (polyAnyF polyFactorOuterTest (polyPack polyEncodeLen polyNatRangeBits)
      polyNatRangeBits))

private theorem isOddPrimeWord_eq (u : Bits) :
    isOddPrimeWord u = isOddPrimeBool u.length := by
  have h3 : (!u.tail.tail.isEmpty) = decide (3 ≤ u.length) := by
    match u with
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ => rfl
  have hany : anyF factorOuterTest (delimit (encodeNat u.length) ++ natRangeBits u)
      (natRangeBits u) =
      (List.range u.length).any fun d => (List.range u.length).any fun q =>
        decide (d * q = u.length) := by
    rw [natRangeBits_eq]
    simp only [anyF, undelimitBlocks_flatten_delimit, List.any_map]
    congr 1
    funext d
    simp only [Function.comp_apply, factorOuterTest, firstFrame_delimit, afterFrame_delimit,
      anyF, undelimitBlocks_flatten_delimit, List.any_map]
    congr 1
    funext q
    simp [mulEqTest]
  simp [isOddPrimeWord, isOddPrimeBool, h3, hany]

private theorem flatMap_ite_delimit {α : Type} (l : List α) (P : α → Bool) (g : α → Bits) :
    (l.flatMap fun a => if P a then delimit (g a) else []) =
      (((l.filter P).map g).map delimit).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    cases h : P a <;> simp [ih]

private def allPrimesBits (x : Bits) : Bits :=
  (List.range (primeBound x.length)).flatMap fun m =>
    if isOddPrimeWord (List.replicate m false) then delimit (List.replicate m false) else []

private theorem polyAllPrimesBits : IsPolyTime allPrimesBits := by
  have hn : IsPolyTime (fun x : Bits => List.replicate (primeBound x.length) false) := by
    have h := polySize (Polynomial.C 16 * (Polynomial.X + 1) ^ 2 + 1)
    convert h using 2 with x
    simp [primeBound]
  have hu : IsPolyTime (fun s : Bits => List.replicate (firstFrame s).length false) :=
    polyUnary polyFirstFrame
  unfold allPrimesBits
  exact polyFlatMapRange hn (polyIte (hu.comp polyIsOddPrimeWord) (hu.comp polyDelimit)
    (polyConst []))

private theorem frameAt_allPrimesBits {x : Bits} {i : ℕ} (hi : i < x.length) :
    frameAt (encodeNat i) (allPrimesBits x) = List.replicate (nthOddPrime i) false := by
  have h1 : allPrimesBits x =
      ((((List.range (primeBound x.length)).filter isOddPrimeBool).map
        (fun m => List.replicate m false)).map delimit).flatten := by
    simp only [allPrimesBits, isOddPrimeWord_eq, List.length_replicate]
    exact flatMap_ite_delimit (List.range (primeBound x.length)) isOddPrimeBool
      (fun m => List.replicate m false)
  rw [h1]
  simp only [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
  have hlt := nthOddPrime_lt_primeBound hi
  have hB3 : 3 ≤ primeBound x.length := by have := three_le_nthOddPrime i; omega
  have hcnt := count_prime_gt_of_nthOddPrime_lt hlt
  have hlen : i < ((List.range (primeBound x.length)).filter isOddPrimeBool).length := by
    rw [filter_range_isOddPrimeBool hB3, List.length_map, List.length_range]
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hlen, Option.map_some, Option.getD_some]
  congr 1
  have hg := getD_filter_isOddPrimeBool hlt
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some] at hg

private def pUnaryAt (x : Bits) (i : ℕ) : Bits :=
  frameAt (encodeNat i) (allPrimesBits x)

private theorem polyPUnaryAt :
    IsPolyTime (fun s => pUnaryAt (afterFrame s) (firstFrame s).length) :=
  polyFrameAt (polyFirstFrame.comp polyEncodeLen) (polyAfterFrame.comp polyAllPrimesBits)

private def peAt (x : Bits) (i : ℕ) : Bits :=
  powBin (encodeNat (pUnaryAt x i).length) (List.replicate (3 * x.length + 4) false)

private theorem polyPeAt : IsPolyTime (fun s => peAt (afterFrame s) (firstFrame s).length) := by
  have he : IsPolyTime (fun s : Bits => List.replicate (3 * (afterFrame s).length + 4) false) := by
    have h := polyAfterFrame.comp (polySize (Polynomial.C 3 * Polynomial.X + Polynomial.C 4))
    convert h using 2 with s
    simp
  exact polyPowBin (polyPUnaryAt.comp polyEncodeLen) he

private theorem peAt_eq {x : Bits} {i : ℕ} (hi : i < x.length) :
    peAt x i = encodeNat (peVal x.length i) := by
  simp [peAt, powBin, pUnaryAt, frameAt_allPrimesBits hi, peVal]

private def peListBits (x : Bits) : Bits :=
  (List.range (frameMarks x).length).flatMap fun i => delimit (peAt x i)

private theorem polyPeListBits : IsPolyTime peListBits := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have hf : IsPolyTime (fun s => delimit (peAt (afterFrame s) (firstFrame s).length)) := by
    simpa only [Function.comp_def] using polyPeAt.comp polyDelimit
  unfold peListBits
  exact polyFlatMapRange (f := fun x i => delimit (peAt x i)) (polyUnary hm) hf

private def bBits (x : Bits) : Bits :=
  listProdBits (peListBits x)

private theorem polyBBits : IsPolyTime bBits :=
  polyPeListBits.comp polyListProdBits

private def qBitsAt (x : Bits) (i : ℕ) : Bits :=
  dropBits (List.replicate (2 * x.length + 2) false)
    (encodeNat (decodeNat (frameAt (encodeNat i) x) * decodeNat (peAt x i)))

private theorem polyQBitsAt :
    IsPolyTime (fun s => qBitsAt (afterFrame s) (firstFrame s).length) := by
  have ht : IsPolyTime (fun s : Bits => List.replicate (2 * (afterFrame s).length + 2) false) := by
    have h := polyAfterFrame.comp (polySize (Polynomial.C 2 * Polynomial.X + Polynomial.C 2))
    convert h using 2 with s
    simp
  have hw := polyFrameAt (polyFirstFrame.comp polyEncodeLen) polyAfterFrame
  exact polyDropBits ht (polyEncodeMul hw polyPeAt)

private def kBitsAt (x : Bits) (i : ℕ) : Bits :=
  let q := qBitsAt x i
  if unaryDvdBin (pUnaryAt x i) q then encodeNat (decodeNat q + 1) else q

private theorem polyKBitsAt :
    IsPolyTime (fun s => kBitsAt (afterFrame s) (firstFrame s).length) := by
  have hinc : IsPolyTime (fun s =>
      encodeNat (decodeNat (qBitsAt (afterFrame s) (firstFrame s).length) + 1)) := by
    simpa only [decode_encodeNat] using polyEncodeAdd polyQBitsAt (polyConst (encodeNat 1))
  unfold kBitsAt
  exact polyIte (polyUnaryDvdBin polyPUnaryAt polyQBitsAt) hinc polyQBitsAt

private def mListBits (x : Bits) (i : ℕ) : Bits :=
  (List.range (frameMarks x).length).flatMap fun j =>
    delimit (if decide (j = i) then encodeNat 1 else peAt x j)

private theorem polyMListBits :
    IsPolyTime (fun s => mListBits (afterFrame s) (firstFrame s).length) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have hn : IsPolyTime (fun s : Bits =>
      List.replicate (frameMarks (afterFrame s)).length false) :=
    polyUnary (polyAfterFrame.comp hm)
  have heq : IsPolyTime (fun t : Bits =>
      decide ((firstFrame t).length = (firstFrame (afterFrame t)).length)) := by
    have h := polyNatEq (polyFirstFrame.comp polyEncodeLen)
      ((polyAfterFrame.comp polyFirstFrame).comp polyEncodeLen)
    convert h using 2 with t
    simp
  have hpe : IsPolyTime (fun t : Bits =>
      peAt (afterFrame (afterFrame t)) (firstFrame t).length) := by
    have h := (polyPack polyFirstFrame (polyAfterFrame.comp polyAfterFrame)).comp polyPeAt
    simpa [Function.comp_def] using h
  have hf : IsPolyTime (fun t =>
      delimit (if decide ((firstFrame t).length = (firstFrame (afterFrame t)).length)
        then encodeNat 1 else peAt (afterFrame (afterFrame t)) (firstFrame t).length)) :=
    (polyIte heq (polyConst (encodeNat 1)) hpe).comp polyDelimit
  unfold mListBits
  exact polyFlatMapRange (f := fun s j =>
    delimit (if decide (j = (firstFrame s).length) then encodeNat 1
      else peAt (afterFrame s) j)) hn hf

private def termListBits (x : Bits) : Bits :=
  (List.range (frameMarks x).length).flatMap fun i =>
    delimit (encodeNat (decodeNat (kBitsAt x i) * decodeNat (listProdBits (mListBits x i))))

private theorem polyTermListBits : IsPolyTime termListBits := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have hf : IsPolyTime (fun s => delimit (encodeNat
      (decodeNat (kBitsAt (afterFrame s) (firstFrame s).length) *
        decodeNat (listProdBits (mListBits (afterFrame s) (firstFrame s).length))))) := by
    simpa only [Function.comp_def] using
      (polyEncodeMul polyKBitsAt (polyMListBits.comp polyListProdBits)).comp polyDelimit
  unfold termListBits
  exact polyFlatMapRange (f := fun x i =>
    delimit (encodeNat (decodeNat (kBitsAt x i) * decodeNat (listProdBits (mListBits x i)))))
    (polyUnary hm) hf

private def reduceValidBits (x : Bits) : Bits :=
  let x0 := listSumBits (termListBits x)
  let a := encodeNat (decodeNat x0 * decodeNat x0)
  let b := bBits x
  let c := encodeNat (decodeNat (dropBits (List.replicate (2 * x.length + 4) false) b) + 1)
  delimit a ++ (delimit b ++ c)

private theorem polyReduceValidBits : IsPolyTime reduceValidBits := by
  have hx0 := polyTermListBits.comp polyListSumBits
  have ha := polyEncodeMul hx0 hx0
  have ht2 : IsPolyTime (fun x : Bits => List.replicate (2 * x.length + 4) false) := by
    have h := polySize (Polynomial.C 2 * Polynomial.X + Polynomial.C 4)
    convert h using 2 with x
    simp
  have hc : IsPolyTime (fun x =>
      encodeNat (decodeNat
        (dropBits (List.replicate (2 * x.length + 4) false) (bBits x)) + 1)) := by
    simpa only [decode_encodeNat] using polyEncodeAdd (polyDropBits ht2 polyBBits)
      (polyConst (encodeNat 1))
  unfold reduceValidBits
  exact polyPack ha (polyPack polyBBits hc)

private def reduceBits (x : Bits) : Bits :=
  if (bitDecode (α := List ℕ) x).isSome then
    if x.isEmpty then bitEncode ((1, 2, 2) : QuadraticCongruencesInstance)
    else reduceValidBits x
  else bitEncode ((1, 2, 1) : QuadraticCongruencesInstance)

private theorem polyReduceBits : IsPolyTime reduceBits := by
  unfold reduceBits
  exact polyIte (polyDecodable_list polyDecodable_nat id isPolyTime_id)
    (polyIte polyIsEmpty (polyConst _) polyReduceValidBits)
    (polyConst _)

/-! ### Correctness of the bit-level map -/

private theorem frameMarks_length_of_decode {x : Bits} {ws : List ℕ}
    (h : bitDecode (α := List ℕ) x = some ws) : (frameMarks x).length = ws.length := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hbs, frameMarks_frames, List.length_replicate, List.length_map]

private theorem sum_lt_pow_of_decode {x : Bits} {ws : List ℕ}
    (h : bitDecode (α := List ℕ) x = some ws) : ws.sum < 2 ^ (2 * x.length + 2) := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
  have hx := blocks_decode_sound hbs
  have hmem : ∀ b ∈ bs, decodeNat b < 2 ^ (x.length + 1) := by
    intro b hb
    have hbl : b.length ≤ x.length := by
      rw [hx, List.length_flatten]
      have hsub : delimit b ∈ bs.map delimit := List.mem_map_of_mem hb
      have hle : (delimit b).length ≤ ((bs.map delimit).map List.length).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hsub)
      rw [length_delimit] at hle
      omega
    have hsz := length_normalizeNat_le b
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at hsz
    exact lt_of_lt_of_le (Nat.lt_size_self (decodeNat b))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hsum_le : (bs.map decodeNat).sum ≤ bs.length * 2 ^ (x.length + 1) := by
    have h1 : ∀ a ∈ bs.map decodeNat, a ≤ 2 ^ (x.length + 1) := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact (hmem b hb).le
    calc
      (bs.map decodeNat).sum ≤ (bs.map decodeNat).length * 2 ^ (x.length + 1) :=
        List.sum_le_length_nsmul _ _ h1
      _ = bs.length * 2 ^ (x.length + 1) := by rw [List.length_map]
  have hblen : bs.length < 2 ^ x.length :=
    lt_of_le_of_lt (blocks_length_le hbs) Nat.lt_two_pow_self
  have hpow : 2 ^ x.length * 2 ^ (x.length + 1) < 2 ^ (2 * x.length + 2) := by
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  calc
    (bs.map decodeNat).sum ≤ bs.length * 2 ^ (x.length + 1) := hsum_le
    _ < 2 ^ x.length * 2 ^ (x.length + 1) := Nat.mul_lt_mul_of_pos_right hblen (by positivity)
    _ < 2 ^ (2 * x.length + 2) := hpow

private theorem list_prod_range_eq {n : ℕ} (f : ℕ → ℕ) :
    ((List.range n).map f).prod = ∏ i : Fin n, f i := by
  rw [← Fin.prod_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

private theorem list_sum_range_eq {n : ℕ} (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [← Fin.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

private theorem reduceValidBits_eq {x : Bits} {ws : List ℕ}
    (h : bitDecode (α := List ℕ) x = some ws) :
    reduceValidBits x = bitEncode (reduceInst x.length ws) := by
  have hlen_le : ws.length ≤ x.length := decoded_list_length_le h
  have hmarks : (frameMarks x).length = ws.length := frameMarks_length_of_decode h
  have hb_eq : bBits x = encodeNat (bVal x.length ws.length) := by
    unfold bBits peListBits
    rw [hmarks]
    have hflat : ((List.range ws.length).flatMap fun i => delimit (peAt x i)) =
        (((List.range ws.length).map (peAt x)).map delimit).flatten := by
      simp [List.flatMap_def, List.map_map, Function.comp_def]
    rw [hflat, listProdBits_frames, List.map_map]
    congr 1
    have hmap : (List.range ws.length).map (decodeNat ∘ peAt x) =
        (List.range ws.length).map (peVal x.length) := by
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      simp [Function.comp_apply, peAt_eq (lt_of_lt_of_le hi hlen_le)]
    rw [hmap, list_prod_range_eq]
    rfl
  have hk_eq : ∀ i < ws.length, kBitsAt x i = encodeNat (kVal x.length ws i) := by
    intro i hi
    have hix : i < x.length := lt_of_lt_of_le hi hlen_le
    have hwi : decodeNat (frameAt (encodeNat i) x) = ws[i] := by
      have hf := frameAt_decode h (j := encodeNat i) (by simpa using hi)
      simp only [decode_encodeNat] at hf
      exact Option.some.inj hf
    have hq_eq : qBitsAt x i = encodeNat (qVal x.length ws i) := by
      unfold qBitsAt dropBits
      rw [peAt_eq hix, hwi, decode_encodeNat, List.length_replicate, encodeNat_drop]
      simp [qVal, hi]
    unfold kBitsAt
    dsimp only
    rw [hq_eq, pUnaryAt, frameAt_allPrimesBits hix,
      unaryDvdBin_eq (by rw [List.length_replicate]; have := three_le_nthOddPrime i; omega),
      List.length_replicate, decode_encodeNat]
    unfold kVal
    dsimp only
    by_cases hd : nthOddPrime i ∣ qVal x.length ws i <;> simp [hd]
  have hm_eq : ∀ i < ws.length,
      listProdBits (mListBits x i) = encodeNat (mVal x.length ws.length i) := by
    intro i _
    unfold mListBits
    rw [hmarks]
    have hflat : ((List.range ws.length).flatMap fun j =>
          delimit (if decide (j = i) then encodeNat 1 else peAt x j)) =
        (((List.range ws.length).map fun j =>
          if decide (j = i) then encodeNat 1 else peAt x j).map delimit).flatten := by
      simp [List.flatMap_def, List.map_map, Function.comp_def]
    rw [hflat, listProdBits_frames, List.map_map]
    congr 1
    have hmap : (List.range ws.length).map
          (decodeNat ∘ fun j => if decide (j = i) then encodeNat 1 else peAt x j) =
        (List.range ws.length).map (fun j => if j = i then 1 else peVal x.length j) := by
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      simp only [Function.comp_apply, decide_eq_true_eq]
      split_ifs
      · exact decode_encodeNat 1
      · rw [peAt_eq (lt_of_lt_of_le hj hlen_le), decode_encodeNat]
    rw [hmap, list_prod_range_eq]
    rfl
  have hx0_eq : listSumBits (termListBits x) = encodeNat (x0Val x.length ws) := by
    unfold termListBits
    rw [hmarks]
    have hflat : ((List.range ws.length).flatMap fun i =>
          delimit (encodeNat (decodeNat (kBitsAt x i) *
            decodeNat (listProdBits (mListBits x i))))) =
        (((List.range ws.length).map fun i =>
          encodeNat (decodeNat (kBitsAt x i) *
            decodeNat (listProdBits (mListBits x i)))).map delimit).flatten := by
      simp [List.flatMap_def, List.map_map, Function.comp_def]
    rw [hflat, listSumBits_frames, List.map_map]
    congr 1
    have hmap : (List.range ws.length).map
          (decodeNat ∘ fun i => encodeNat (decodeNat (kBitsAt x i) *
            decodeNat (listProdBits (mListBits x i)))) =
        (List.range ws.length).map (fun i => kVal x.length ws i * mVal x.length ws.length i) := by
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      simp only [Function.comp_apply, decode_encodeNat, hk_eq i hi, hm_eq i hi]
    rw [hmap, list_sum_range_eq]
    rfl
  unfold reduceValidBits
  dsimp only
  rw [hx0_eq, hb_eq, decode_encodeNat, ← pow_two]
  unfold dropBits
  rw [List.length_replicate, encodeNat_drop, decode_encodeNat]
  rfl

private theorem partition_polyManyOneRed_quadraticCongruences :
    Cslib.Complexity.PolyManyOneRed partitionDec quadraticCongruencesDec := by
  classical
  refine ⟨reduceBits, polyReduceBits, fun x => ?_⟩
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    simp only [partitionDec, hx, reduceBits, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      quadraticCongruencesDec, bitDecode_bitEncode]
    symm
    rw [decide_eq_false_iff_not]
    rintro ⟨-, y, hy0, hy1, -⟩
    dsimp only at hy1
    omega
  | some ws =>
    simp only [partitionDec, hx, reduceBits, Option.isSome_some, ↓reduceIte]
    cases hemp : x.isEmpty
    · have hne : ws ≠ [] := by
        rintro rfl
        rw [decode_list_nat] at hx
        obtain ⟨bs, hbs, hmap⟩ := Option.map_eq_some_iff.mp hx
        have hbs0 : bs = [] := List.eq_nil_of_map_eq_nil hmap
        rw [blocks_decode_sound hbs, hbs0] at hemp
        simp at hemp
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [reduceValidBits_eq hx, Bool.eq_iff_iff]
      simp only [quadraticCongruencesDec, bitDecode_bitEncode, decide_eq_true_eq,
        wellFormed_reduceInst hne, true_and]
      exact reduceInst_feasible_iff hne (decoded_list_length_le hx) (sum_lt_pow_of_decode hx)
    · have hnil : x = [] := List.isEmpty_iff.mp hemp
      subst hnil
      have hws : ws = [] := by
        have : bitDecode (α := List ℕ) [] = some [] := rfl
        rw [this] at hx
        exact (Option.some.inj hx).symm
      subst hws
      simp only [↓reduceIte]
      rw [Bool.eq_iff_iff]
      simp only [quadraticCongruencesDec, bitDecode_bitEncode, decide_eq_true_eq]
      constructor
      · intro _
        exact ⟨by unfold WellFormed; decide, 1, by decide, by decide, by decide⟩
      · intro _
        exact ⟨[], .slnil, rfl⟩

/-- **SAT reduces to QUADRATIC CONGRUENCES.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [AN1]; Manders and Adleman
(1978). -/
public theorem satDec_polyManyOneRed_quadraticCongruences :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec quadraticCongruencesDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 _ cook_levin_SAT_np_complete.1)
    partition_polyManyOneRed_quadraticCongruences

end MetaMathlibExt.Complexity.NPComplete.QuadraticCongruences
