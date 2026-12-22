/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TotalDiscrepancyDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.FramedCNF.Block
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# SAT reduces to TOTAL DISCREPANCY

This module proves `satDec_polyManyOneRed_totalDiscrepancy`: a polynomial-time many-one reduction
from SAT (`Cslib.CookLevin.satDec`) to TOTAL DISCREPANCY (`totalDiscrepancyDec`).

The reduction composes the library's reduction from SAT to binary PARTITION
(`MetaMathlibExt.Complexity.NPComplete.Partition.partition_npComplete`) with a polynomial-time
reduction from PARTITION to TOTAL DISCREPANCY following Garey, Tarjan, and Wilfong (1986),
Section 2.1 (Lemma 1, p. 4; Lemmas 2-6, pp. 5-7; Theorem 1, pp. 8-9), with the following
adaptations derived here for the repository's encoding and unbounded starting-time model:

1. Input canonicalization and zero filtering: the PARTITION-to-SUBSET-SUM transducer
   `Partition.reduceToSubsetSum` normalizes decodable inputs and rejects malformed bitstrings.
   Zero entries are removed by a finite-state scan; all-zero (including empty) PARTITION instances
   map to the fixed feasible instance `([(1, 1)], 1)`, and malformed inputs map to `[]`.
2. Even scaling: from a nonempty positive list `as = [a₀, ..., a_{n-1}]`, the half-lengths
   `c₀ = 1` and `c_{2i+1} = i + 2 + ∑_{j < i} aⱼ`, `c_{2i+2} = c_{2i+1} + aᵢ` yield strictly
   increasing even task lengths `lⱼ = 2 cⱼ` (`0 ≤ j ≤ 2n`), so the common preferred midtime
   `M = 3 + ∑_{j=1}^{2n} cⱼ`, the cost bound
   `k = 2n + ∑_{i=0}^{n-1} (c_{2i+1} + c_{2i+2})(2(n - i) - 1)`,
   and `l₀ / 2 = 1` are all positive integers.
3. Two boundary tasks: because `IsSchedule` does not constrain starting times to be nonnegative
   (whereas CS-TR-049-86 p. 9 bounds the left side by `0`), both a left boundary task `(2, 1)` and
   a right boundary task `(2, 2M - 1)` are included alongside the `2n + 1` tasks `(lⱼ, M)`.
4. Direct lower bound: the lower bound `cost(S') ≥ k` and its exact equality characterization
   (no gaps, `m₀(S') = M`, and each symmetric pair of positions around `T₀` occupied by
   `{T_{2i+1}, T_{2i+2}}`) are proved algebraically for every schedule `S'` via opposite-pair
   triangle inequalities and prefix-sum Abel summation, without invoking existence of a
   minimum-cost schedule.

## References

* [M. R. Garey, R. E. Tarjan, and G. T. Wilfong, *One-Processor Scheduling of Tasks with
  Preferred Starting Times* (Section 2.1, Lemma 1, p. 4; Lemmas 2-6, pp. 5-7;
  Theorem 1, pp. 8-9)][garey1986preferred]
* M. R. Garey, R. E. Tarjan, and G. T. Wilfong, "One-processor scheduling with symmetric
  earliness and tardiness penalties", *Mathematics of Operations Research* 13 (1988), 330-348,
  doi:10.1287/moor.13.2.330, Section 2.1 (not read; unverified).
-/

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.NPComplete.TotalDiscrepancy

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability Turing Function
open MetaMathlibExt.TM2Program
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Section 1: Pure instance construction and combinatorial correctness -/

/-- Half-lengths `c₁, ..., c₂ₙ` built from `as` starting at running accumulator `acc`. -/
private def halfLengthsAux (acc : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => acc :: (acc + a) :: halfLengthsAux (acc + a + 1) as

private def halfLengths (as : List ℕ) : List ℕ := halfLengthsAux 2 as

/-- Running accumulator, half-length sum `S`, and cost bound `K` for `as`. -/
private def paramsAux (acc S K : ℕ) : List ℕ → ℕ × ℕ × ℕ
  | [] => (acc, S, K)
  | a :: as =>
    let S' := S + acc + (acc + a)
    paramsAux (acc + a + 1) S' (K + S + S' + 2) as

private def totalHalfSum (as : List ℕ) : ℕ := (paramsAux 2 0 0 as).2.1
private def targetCost (as : List ℕ) : ℕ := (paramsAux 2 0 0 as).2.2

/-- The `2n + 3` tasks constructed from a positive list `as`: left boundary `(2, 1)`, center task
`(2, M)`, the `2n` even-odd tasks `(2 cⱼ, M)`, and right boundary `(2, 2M - 1)`. -/
private def mkTasks (as : List ℕ) : List (ℕ × ℕ) :=
  let S := totalHalfSum as
  (2, 1) :: (2, S + 3) :: ((halfLengths as).map fun c => (2 * c, S + 3)) ++ [(2, 2 * S + 5)]

private def mkInstance (as : List ℕ) : TotalDiscrepancyInstance := (mkTasks as, targetCost as)

private theorem halfLengthsAux_length (acc : ℕ) (as : List ℕ) :
    (halfLengthsAux acc as).length = 2 * as.length := by
  induction as generalizing acc with
  | nil => rfl
  | cons a as ih => simp only [halfLengthsAux, List.length_cons, ih]; omega

private theorem halfLengthsAux_ge (acc : ℕ) (as : List ℕ) :
    ∀ c ∈ halfLengthsAux acc as, acc ≤ c := by
  induction as generalizing acc with
  | nil => simp [halfLengthsAux]
  | cons a as ih =>
    intro c hc; simp only [halfLengthsAux, List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · exact le_rfl
    · omega
    · exact le_trans (by omega) (ih (acc + a + 1) c hc)

private theorem halfLengthsAux_getElem_pair (acc : ℕ) (as : List ℕ) (i : ℕ) (hi : i < as.length) :
    (halfLengthsAux acc as)[2 * i + 1]'(by rw [halfLengthsAux_length]; omega) =
      (halfLengthsAux acc as)[2 * i]'(by rw [halfLengthsAux_length]; omega) + as[i] := by
  induction as generalizing acc i with
  | nil => cases hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa [halfLengthsAux, Nat.mul_succ, Nat.add_assoc] using
        ih (acc + a + 1) i (Nat.lt_of_succ_lt_succ hi)

private theorem halfLengthsAux_getElem_step (acc : ℕ) (as : List ℕ) (i : ℕ)
    (hi : i + 1 < as.length) :
    (halfLengthsAux acc as)[2 * (i + 1)]'(by rw [halfLengthsAux_length]; omega) =
      (halfLengthsAux acc as)[2 * i + 1]'(by rw [halfLengthsAux_length]; omega) + 1 := by
  induction as generalizing acc i with
  | nil => cases hi
  | cons a as ih =>
    cases i with
    | zero => cases as with | nil => simp at hi | cons _ _ => rfl
    | succ i =>
      simpa [halfLengthsAux, Nat.mul_succ, Nat.add_assoc] using
        ih (acc + a + 1) i (Nat.lt_of_succ_lt_succ hi)

private theorem halfLengthsAux_strictMono (acc : ℕ) (as : List ℕ) (hpos : ∀ a ∈ as, 0 < a) :
    ∀ {p q : ℕ} (hp : p < (halfLengthsAux acc as).length) (hq : q < (halfLengthsAux acc as).length),
      p < q → (halfLengthsAux acc as)[p] < (halfLengthsAux acc as)[q] := by
  have hstep : ∀ k (hk : k + 1 < (halfLengthsAux acc as).length),
      (halfLengthsAux acc as)[k]'(by omega) < (halfLengthsAux acc as)[k + 1] := by
    intro k hk; rw [halfLengthsAux_length] at hk
    rcases Nat.even_or_odd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hp := halfLengthsAux_getElem_pair acc as i (by omega)
      have hpa : 0 < as[i]'(by omega) := hpos _ (List.getElem_mem _)
      have h2 : i + i = 2 * i := by omega
      simp only [h2] at hp ⊢; omega
    · have hs := halfLengthsAux_getElem_step acc as i (by omega)
      have h2 : 2 * i + 1 + 1 = 2 * (i + 1) := by omega
      simp only [h2] at hs ⊢; omega
  intro p q hp hq hpq
  induction q with
  | zero => omega
  | succ q ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hpq) with hlt | rfl
    · exact lt_trans (ih (by omega) hlt) (hstep q hq)
    · exact hstep p hq

private theorem paramsAux_sum (acc S K : ℕ) (as : List ℕ) :
    (paramsAux acc S K as).2.1 = S + (halfLengthsAux acc as).sum := by
  induction as generalizing acc S K with
  | nil => simp [paramsAux, halfLengthsAux]
  | cons a as ih => simp only [paramsAux, halfLengthsAux, List.sum_cons, ih]; omega

private theorem totalHalfSum_eq (as : List ℕ) : totalHalfSum as = (halfLengths as).sum := by
  simpa [totalHalfSum, halfLengths] using paramsAux_sum 2 0 0 as

private theorem paramsAux_cost (acc S K : ℕ) (as : List ℕ) :
    (paramsAux acc S K as).2.2 =
      K + 2 * as.length * S + 2 * as.length +
        ∑ i : Fin as.length,
          ((halfLengthsAux acc as)[2 * i.1]'(by rw [halfLengthsAux_length]; omega) +
            (halfLengthsAux acc as)[2 * i.1 + 1]'(by rw [halfLengthsAux_length]; omega)) *
            (2 * (as.length - i.1) - 1) := by
  induction as generalizing acc S K with
  | nil => simp [paramsAux]
  | cons a as ih =>
    have hsum :
        ∑ i : Fin (as.length + 1),
          ((halfLengthsAux acc (a :: as))[2 * i.1]'(by rw [halfLengthsAux_length]; simp; omega) +
            (halfLengthsAux acc (a :: as))[2 * i.1 + 1]'(by
              rw [halfLengthsAux_length]; simp; omega)) *
            (2 * (as.length + 1 - i.1) - 1) =
        (acc + (acc + a)) * (2 * as.length + 1) +
        ∑ i : Fin as.length,
          ((halfLengthsAux (acc + a + 1) as)[2 * i.1]'(by rw [halfLengthsAux_length]; omega) +
            (halfLengthsAux (acc + a + 1) as)[2 * i.1 + 1]'(by
              rw [halfLengthsAux_length]; omega)) *
            (2 * (as.length - i.1) - 1) := by
      rw [Fin.sum_univ_succ]
      refine congrArg₂ (· + ·) ?_ ?_
      · simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, Nat.sub_zero, halfLengthsAux,
          List.getElem_cons_zero, List.getElem_cons_succ]
        have h1 : 2 * (as.length + 1) - 1 = 2 * as.length + 1 := by omega
        rw [h1]
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hsub : as.length + 1 - (i.1 + 1) = as.length - i.1 := by omega
        simp only [Fin.val_succ, hsub, halfLengthsAux, Nat.mul_succ, Nat.add_assoc]
        rfl
    change (paramsAux (acc + a + 1) (S + acc + (acc + a))
        (K + S + (S + acc + (acc + a)) + 2) as).2.2 =
      K + 2 * (as.length + 1) * S + 2 * (as.length + 1) +
        ∑ i : Fin (as.length + 1),
          ((halfLengthsAux acc (a :: as))[2 * i.1]'(by rw [halfLengthsAux_length]; simp; omega) +
            (halfLengthsAux acc (a :: as))[2 * i.1 + 1]'(by
              rw [halfLengthsAux_length]; simp; omega)) *
            (2 * (as.length + 1 - i.1) - 1)
    rw [hsum, ih]
    ring_nf

private theorem halfLengths_sum_pairs (as : List ℕ) :
    (halfLengths as).sum =
      ∑ i : Fin as.length,
        ((halfLengths as)[2 * i.1]'(by rw [halfLengths, halfLengthsAux_length]; omega) +
          (halfLengths as)[2 * i.1 + 1]'(by rw [halfLengths, halfLengthsAux_length]; omega)) := by
  suffices ∀ acc (bs : List ℕ),
      (halfLengthsAux acc bs).sum =
        ∑ i : Fin bs.length,
          ((halfLengthsAux acc bs)[2 * i.1]'(by rw [halfLengthsAux_length]; omega) +
            (halfLengthsAux acc bs)[2 * i.1 + 1]'(by rw [halfLengthsAux_length]; omega)) from
    this 2 as
  intro acc bs
  induction bs generalizing acc with
  | nil => simp [halfLengthsAux]
  | cons a bs ih =>
    have hsum :
        ∑ i : Fin (bs.length + 1),
          ((halfLengthsAux acc (a :: bs))[2 * i.1]'(by rw [halfLengthsAux_length]; simp; omega) +
            (halfLengthsAux acc (a :: bs))[2 * i.1 + 1]'(by
              rw [halfLengthsAux_length]; simp; omega)) =
        (acc + (acc + a)) +
        ∑ i : Fin bs.length,
          ((halfLengthsAux (acc + a + 1) bs)[2 * i.1]'(by rw [halfLengthsAux_length]; omega) +
            (halfLengthsAux (acc + a + 1) bs)[2 * i.1 + 1]'(by
              rw [halfLengthsAux_length]; omega)) := by
      rw [Fin.sum_univ_succ]
      refine congrArg₂ (· + ·) (by simp [halfLengthsAux]) ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, halfLengthsAux, Nat.mul_succ, Nat.add_assoc]
      rfl
    change (halfLengthsAux acc (a :: bs)).sum =
      ∑ i : Fin (bs.length + 1),
        ((halfLengthsAux acc (a :: bs))[2 * i.1]'(by rw [halfLengthsAux_length]; simp; omega) +
          (halfLengthsAux acc (a :: bs))[2 * i.1 + 1]'(by rw [halfLengthsAux_length]; simp; omega))
    rw [hsum, ← ih (acc + a + 1)]
    simp [halfLengthsAux, Nat.add_assoc]

/-! #### Pure algebraic lower bound for common preferred midtime -/

/-- Position weights in the opposite-pair expansion of `2n + 1` ordered tasks. -/
private noncomputable def posWeight (n : ℕ) (r : Fin (2 * n + 1)) : ℝ :=
  if r.1 = n then (n : ℝ) else ((min r.1 (2 * n - r.1) : ℕ) : ℝ) + 1 / 2

/-- Layer weights indexed by sorted length rank `0, 1, ..., 2n`: rank `0` has weight `n`, and
ranks `2i + 1, 2i + 2` share weight `n - i - 1/2`. -/
private noncomputable def rankWeight (n : ℕ) (u : Fin (2 * n + 1)) : ℝ :=
  if u.1 = 0 then (n : ℝ) else ((n - (u.1 - 1) / 2 : ℕ) : ℝ) - 1 / 2

/-- Bijection sending rank `0` to the middle position `n`, and ranks `2i + 1, 2i + 2` to the
symmetric positions `n - 1 - i` and `n + 1 + i`. -/
private def rankToPos (n : ℕ) (u : Fin (2 * n + 1)) : Fin (2 * n + 1) :=
  if h0 : u.1 = 0 then ⟨n, by omega⟩
  else if u.1 % 2 = 1 then ⟨n - 1 - (u.1 - 1) / 2, by omega⟩
  else ⟨n + 1 + (u.1 - 1) / 2, by omega⟩

private def posToRank (n : ℕ) (r : Fin (2 * n + 1)) : Fin (2 * n + 1) :=
  if h0 : r.1 = n then ⟨0, by omega⟩
  else if r.1 < n then ⟨2 * (n - 1 - r.1) + 1, by omega⟩
  else ⟨2 * (r.1 - n - 1) + 2, by omega⟩

private def rankEquivPos (n : ℕ) : Fin (2 * n + 1) ≃ Fin (2 * n + 1) where
  toFun := rankToPos n
  invFun := posToRank n
  left_inv u := by
    ext
    unfold rankToPos
    by_cases h0 : u.1 = 0
    · simp [h0, posToRank]
    · by_cases hm : u.1 % 2 = 1
      · have hne : n - 1 - (u.1 - 1) / 2 ≠ n := by omega
        have hlt : n - 1 - (u.1 - 1) / 2 < n := by omega
        simp only [h0, hm, ↓reduceDIte, ↓reduceIte, posToRank, Fin.val_mk, hne, hlt]; omega
      · have hne : n + 1 + (u.1 - 1) / 2 ≠ n := by omega
        have hlt : ¬ n + 1 + (u.1 - 1) / 2 < n := by omega
        simp only [h0, hm, ↓reduceDIte, ↓reduceIte, posToRank, Fin.val_mk, hne, hlt]; omega
  right_inv r := by
    ext
    unfold posToRank
    by_cases h0 : r.1 = n
    · simp [h0, rankToPos]
    · by_cases hlt : r.1 < n
      · have hne : 2 * (n - 1 - r.1) + 1 ≠ 0 := by omega
        have hm : (2 * (n - 1 - r.1) + 1) % 2 = 1 := by omega
        simp only [h0, hlt, ↓reduceDIte, ↓reduceIte, rankToPos, Fin.val_mk, hne, hm]; omega
      · have hne : 2 * (r.1 - n - 1) + 2 ≠ 0 := by omega
        have hm : ¬ (2 * (r.1 - n - 1) + 2) % 2 = 1 := by omega
        simp only [h0, hlt, ↓reduceDIte, ↓reduceIte, rankToPos, Fin.val_mk, hne, hm]; omega

private theorem posWeight_rankToPos (n : ℕ) (u : Fin (2 * n + 1)) :
    posWeight n (rankToPos n u) = rankWeight n u := by
  unfold rankToPos
  by_cases h0 : u.1 = 0
  · simp [h0, posWeight, rankWeight]
  · by_cases hm : u.1 % 2 = 1
    · have hne : n - 1 - (u.1 - 1) / 2 ≠ n := by omega
      have hmin : min (n - 1 - (u.1 - 1) / 2) (2 * n - (n - 1 - (u.1 - 1) / 2)) =
          n - 1 - (u.1 - 1) / 2 := by omega
      have hcast : ((n - 1 - (u.1 - 1) / 2 : ℕ) : ℝ) + 1 = ((n - (u.1 - 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show n - 1 - (u.1 - 1) / 2 + 1 = n - (u.1 - 1) / 2 by omega)
      simp only [h0, hm, ↓reduceDIte, ↓reduceIte, posWeight, rankWeight, Fin.val_mk, hne, hmin]
      linarith
    · have hne : n + 1 + (u.1 - 1) / 2 ≠ n := by omega
      have hmin : min (n + 1 + (u.1 - 1) / 2) (2 * n - (n + 1 + (u.1 - 1) / 2)) =
          n - 1 - (u.1 - 1) / 2 := by omega
      have hcast : ((n - 1 - (u.1 - 1) / 2 : ℕ) : ℝ) + 1 = ((n - (u.1 - 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show n - 1 - (u.1 - 1) / 2 + 1 = n - (u.1 - 1) / 2 by omega)
      simp only [h0, hm, ↓reduceDIte, ↓reduceIte, posWeight, rankWeight, Fin.val_mk, hne, hmin]
      linarith

/-- Involution swapping `{2i + 1, 2i + 2}` whenever `b i = true`, preserving `rankWeight`. -/
private def pairSwapFun {n : ℕ} (b : Fin n → Bool) (u : Fin (2 * n + 1)) : Fin (2 * n + 1) :=
  if h0 : u.1 = 0 then ⟨0, by omega⟩
  else if b ⟨(u.1 - 1) / 2, by omega⟩ then
    if hm : u.1 % 2 = 1 then ⟨u.1 + 1, by omega⟩ else ⟨u.1 - 1, by omega⟩
  else u

private def pairSwap {n : ℕ} (b : Fin n → Bool) : Equiv.Perm (Fin (2 * n + 1)) :=
  Function.Involutive.toPerm (pairSwapFun b) fun u => by
    ext
    by_cases h0 : u.1 = 0
    · simp [pairSwapFun, h0]
    · by_cases hb : b ⟨(u.1 - 1) / 2, by omega⟩ = true
      · by_cases hm : u.1 % 2 = 1
        · have hu1 : pairSwapFun b u = ⟨u.1 + 1, by omega⟩ := by
            simp only [pairSwapFun, h0, hb, hm, ↓reduceDIte, ↓reduceIte]
          rw [hu1]
          have hne : u.1 + 1 ≠ 0 := by omega
          have hm' : ¬ (u.1 + 1) % 2 = 1 := by omega
          have hb' : b ⟨(u.1 + 1 - 1) / 2, by omega⟩ = true := by
            convert hb using 2; ext; dsimp; omega
          simp only [pairSwapFun, Fin.val_mk, hne, hb', hm', ↓reduceDIte, ↓reduceIte]; omega
        · have hu1 : pairSwapFun b u = ⟨u.1 - 1, by omega⟩ := by
            simp only [pairSwapFun, h0, hb, hm, ↓reduceDIte, ↓reduceIte]
          rw [hu1]
          have hne : u.1 - 1 ≠ 0 := by omega
          have hm' : (u.1 - 1) % 2 = 1 := by omega
          have hb' : b ⟨(u.1 - 1 - 1) / 2, by omega⟩ = true := by
            convert hb using 2; ext; dsimp; omega
          simp only [pairSwapFun, Fin.val_mk, hne, hb', hm', ↓reduceDIte, ↓reduceIte]; omega
      · have hbf : b ⟨(u.1 - 1) / 2, by omega⟩ = false := Bool.eq_false_iff.mpr hb
        have hu1 : pairSwapFun b u = u := by
          simp only [pairSwapFun, h0, hbf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
        rw [hu1, hu1]

private theorem rankWeight_pairSwap {n : ℕ} (b : Fin n → Bool) (u : Fin (2 * n + 1)) :
    rankWeight n (pairSwap b u) = rankWeight n u := by
  change rankWeight n (pairSwapFun b u) = rankWeight n u
  unfold pairSwapFun
  by_cases h0 : u.1 = 0
  · simp [h0, rankWeight]
  · simp only [h0, ↓reduceDIte]
    cases hb : b ⟨(u.1 - 1) / 2, by omega⟩
    · simp
    · by_cases hm : u.1 % 2 = 1
      · have hne : u.1 + 1 ≠ 0 := by omega
        have hdiv : (u.1 + 1 - 1) / 2 = (u.1 - 1) / 2 := by omega
        simp only [hm, ↓reduceDIte, ↓reduceIte, rankWeight, Fin.val_mk, hne, h0, hdiv]
      · have hne : u.1 - 1 ≠ 0 := by omega
        have hdiv : (u.1 - 1 - 1) / 2 = (u.1 - 1) / 2 := by omega
        simp only [hm, ↓reduceDIte, ↓reduceIte, rankWeight, Fin.val_mk, hne, h0, hdiv]

/-- Abel-summation decomposition of `rankWeight` into prefix indicator functions (for `n ≥ 1`). -/
private theorem rankWeight_eq_prefix_sum {n : ℕ} (hn : 0 < n) (u : Fin (2 * n + 1)) :
    rankWeight n u =
      (1 / 2 : ℝ) + (∑ m ∈ Finset.Ico 1 n, if u.1 ≤ 2 * m then (1 : ℝ) else 0) +
        if u.1 = 0 then (1 / 2 : ℝ) else 0 := by
  have hcard (k : ℕ) (hk : k ≤ n) :
      (∑ m ∈ Finset.Ico 1 n, if k ≤ m then (1 : ℝ) else 0) =
        ((n - max k 1 : ℕ) : ℝ) := by
    rw [Finset.sum_boole]
    have hfilt : Finset.filter (fun m => k ≤ m) (Finset.Ico 1 n) = Finset.Ico (max k 1) n := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ico, max_le_iff]
      omega
    rw [hfilt, Nat.card_Ico]
  unfold rankWeight
  by_cases h0 : u.1 = 0
  · simp only [h0, ↓reduceIte, Nat.zero_le]
    have h1 : (∑ m ∈ Finset.Ico 1 n, (1 : ℝ)) = ((n - 1 : ℕ) : ℝ) := by
      simp [Nat.card_Ico]
    rw [h1]
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
    linarith
  · simp only [h0, ↓reduceIte, add_zero]
    have hiff : ∀ m, (u.1 ≤ 2 * m ↔ (u.1 - 1) / 2 + 1 ≤ m) := fun m => by omega
    have hsum : (∑ m ∈ Finset.Ico 1 n, if u.1 ≤ 2 * m then (1 : ℝ) else 0) =
        ∑ m ∈ Finset.Ico 1 n, if (u.1 - 1) / 2 + 1 ≤ m then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [hiff]
    rw [hsum, hcard ((u.1 - 1) / 2 + 1) (by omega)]
    have hmax : max ((u.1 - 1) / 2 + 1) 1 = (u.1 - 1) / 2 + 1 := by omega
    rw [hmax]
    have hcast : ((n - ((u.1 - 1) / 2 + 1) : ℕ) : ℝ) + 1 = ((n - (u.1 - 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show n - ((u.1 - 1) / 2 + 1) + 1 = n - (u.1 - 1) / 2 by omega)
    linarith

/-- Among all subsets of `Fin N` of size `k`, the initial segment `{x | x < k}` uniquely minimizes
the sum of a strictly monotone function `f : Fin N → ℝ`. -/
private theorem prefix_sum_le {N : ℕ} {f : Fin N → ℝ} (hf : StrictMono f) (k : ℕ) (hk : k ≤ N)
    (S : Finset (Fin N)) (hS : S.card = k) :
    let I := Finset.univ.filter fun x : Fin N => x.1 < k
    ∑ x ∈ I, f x ≤ ∑ x ∈ S, f x ∧ (∑ x ∈ I, f x = ∑ x ∈ S, f x → S = I) := by
  intro I
  have hIcard : I.card = k := by
    simpa [I, Nat.min_eq_right hk] using (Fin.card_filter_val_lt (n := N) (m := k))
  have hsplit (A B : Finset (Fin N)) : ∑ x ∈ A, f x = (∑ x ∈ A ∩ B, f x) + ∑ x ∈ A \ B, f x := by
    have hdisj : Disjoint (A ∩ B) (A \ B) :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hunion : A ∩ B ∪ A \ B = A := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [← Finset.sum_union hdisj, hunion]
  have hdiff_card : (S \ I).card = (I \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S I
    have h2 := Finset.card_sdiff_add_card_inter I S
    rw [Finset.inter_comm] at h2
    omega
  by_cases hSI : S = I
  · subst hSI
    exact ⟨le_rfl, fun _ => rfl⟩
  · have hne : (S \ I).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hSI (Finset.eq_of_subset_of_card_le hempty (by omega))
    have hkpos : 0 < k := by
      obtain ⟨y, hy⟩ := hne
      have : S.Nonempty := ⟨y, (Finset.mem_sdiff.mp hy).1⟩
      have := Finset.card_pos.mpr this
      omega
    let pivot : Fin N := ⟨k - 1, by omega⟩
    have hlt_S : (S \ I).card • f pivot < ∑ y ∈ S \ I, f y := by
      have hconst : (S \ I).card • f pivot = ∑ _y ∈ S \ I, f pivot := by
        rw [Finset.sum_const]
      rw [hconst]
      refine Finset.sum_lt_sum_of_nonempty hne fun y hy => ?_
      have hyI : ¬ y.1 < k := by
        have := (Finset.mem_sdiff.mp hy).2
        simpa [I] using this
      exact hf (Nat.lt_of_lt_of_le (show pivot.1 < k by simp [pivot]; omega) (Nat.not_lt.mp hyI))
    have hle_I : ∑ x ∈ I \ S, f x ≤ (I \ S).card • f pivot := by
      have hconst : (I \ S).card • f pivot = ∑ _x ∈ I \ S, f pivot := by
        rw [Finset.sum_const]
      rw [hconst]
      refine Finset.sum_le_sum fun x hx => ?_
      have hxI : x.1 < k := by
        have := (Finset.mem_sdiff.mp hx).1
        simpa [I] using this
      exact hf.monotone (show x ≤ pivot from Nat.le_sub_one_of_lt hxI)
    have hstrict : ∑ x ∈ I, f x < ∑ y ∈ S, f y := by
      rw [hsplit I S, hsplit S I, Finset.inter_comm I S, hdiff_card] at *
      linarith
    exact ⟨le_of_lt hstrict, fun heq => absurd heq (ne_of_lt hstrict)⟩

/-- For any strictly increasing `l : Fin (2n + 1) → ℝ` and any permutation `ρ`, the weighted sum
`∑ u, rankWeight n u * l (ρ u)` is minimized at `ρ = id`, with equality iff `ρ` fixes `0` and
preserves every pair `{2i + 1, 2i + 2}`. -/
private theorem rankWeight_perm_ge {n : ℕ} (hn : 0 < n) {l : Fin (2 * n + 1) → ℝ}
    (hl : StrictMono l) (ρ : Equiv.Perm (Fin (2 * n + 1))) :
    ∑ u : Fin (2 * n + 1), rankWeight n u * l u ≤
      ∑ u : Fin (2 * n + 1), rankWeight n u * l (ρ u) ∧
    (∑ u : Fin (2 * n + 1), rankWeight n u * l u =
        ∑ u : Fin (2 * n + 1), rankWeight n u * l (ρ u) →
      ρ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      ∀ i : Fin n,
        (ρ ⟨2 * i.1 + 1, by omega⟩ = ⟨2 * i.1 + 1, by omega⟩ ∧
          ρ ⟨2 * i.1 + 2, by omega⟩ = ⟨2 * i.1 + 2, by omega⟩) ∨
        (ρ ⟨2 * i.1 + 1, by omega⟩ = ⟨2 * i.1 + 2, by omega⟩ ∧
          ρ ⟨2 * i.1 + 2, by omega⟩ = ⟨2 * i.1 + 1, by omega⟩)) := by
  have expand (σ : Equiv.Perm (Fin (2 * n + 1))) :
      ∑ u : Fin (2 * n + 1), rankWeight n u * l (σ u) =
        (1 / 2 : ℝ) * (∑ u : Fin (2 * n + 1), l u) +
        (∑ m ∈ Finset.Ico 1 n,
          ∑ x ∈ (Finset.univ.filter fun u : Fin (2 * n + 1) => u.1 < 2 * m + 1).image σ, l x) +
        (1 / 2 : ℝ) * l (σ ⟨0, by omega⟩) := by
    have h1 : ∀ u : Fin (2 * n + 1),
        rankWeight n u * l (σ u) = (1 / 2 : ℝ) * l (σ u) +
          (∑ m ∈ Finset.Ico 1 n, if u.1 ≤ 2 * m then l (σ u) else 0) +
          if u.1 = 0 then (1 / 2 : ℝ) * l (σ u) else 0 := fun u => by
      rw [rankWeight_eq_prefix_sum hn, add_mul, add_mul, Finset.sum_mul]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun m _ => ?_)) ?_
      · split_ifs <;> ring
      · split_ifs <;> ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hzero : (∑ u : Fin (2 * n + 1), if u.1 = 0 then (1 / 2 : ℝ) * l (σ u) else 0) =
        (1 / 2 : ℝ) * l (σ ⟨0, by omega⟩) := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ 0 from fun h => hb (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmid :
        (∑ u : Fin (2 * n + 1), ∑ m ∈ Finset.Ico 1 n, if u.1 ≤ 2 * m then l (σ u) else 0) =
        ∑ m ∈ Finset.Ico 1 n,
          ∑ x ∈ (Finset.univ.filter fun u : Fin (2 * n + 1) => u.1 < 2 * m + 1).image σ, l x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_image (fun a _ b _ h => σ.injective h), Finset.sum_filter]
      exact Finset.sum_congr rfl fun u _ => by
        simp only [show u.1 ≤ 2 * m ↔ u.1 < 2 * m + 1 by omega]
    rw [Equiv.sum_comp σ l, hzero, hmid]
  have hcard_pref (m : ℕ) (hm : m ∈ Finset.Ico 1 n) :
      ((Finset.univ.filter fun u : Fin (2 * n + 1) => u.1 < 2 * m + 1).image ρ).card =
        2 * m + 1 := by
    rw [Finset.card_image_of_injective _ ρ.injective]
    have hle : 2 * m + 1 ≤ 2 * n + 1 := by have := (Finset.mem_Ico.mp hm).2; omega
    simpa [Nat.min_eq_right hle] using (Fin.card_filter_val_lt (n := 2 * n + 1) (m := 2 * m + 1))
  have hpref_ge (m : ℕ) (hm : m ∈ Finset.Ico 1 n) :
      ∑ x ∈ (Finset.univ.filter fun u : Fin (2 * n + 1) => u.1 < 2 * m + 1).image (Equiv.refl _),
          l x ≤
        ∑ x ∈ (Finset.univ.filter fun u : Fin (2 * n + 1) => u.1 < 2 * m + 1).image ρ, l x := by
    simpa [Finset.image_id] using (prefix_sum_le hl (2 * m + 1)
      (by have := (Finset.mem_Ico.mp hm).2; omega) _ (hcard_pref m hm)).1
  have h0_ge : l ⟨0, by omega⟩ ≤ l (ρ ⟨0, by omega⟩) := hl.monotone (Nat.zero_le _)
  have hL := expand (Equiv.refl _)
  have hR := expand ρ
  simp only [Equiv.refl_apply] at hL
  have hms := Finset.sum_le_sum hpref_ge
  refine ⟨by rw [hL, hR]; linarith, fun heq => ?_⟩
  rw [hL, hR] at heq
  have hρ0 : ρ ⟨0, by omega⟩ = ⟨0, by omega⟩ := (hl.injective (by linarith)).symm
  have hsum_eq :
      ∑ m ∈ Finset.Ico 1 n,
        ∑ x ∈ (Finset.univ.filter fun u : Fin (2 * n + 1) => u.1 < 2 * m + 1).image (Equiv.refl _),
          l x =
      ∑ m ∈ Finset.Ico 1 n,
        ∑ x ∈ (Finset.univ.filter fun u : Fin (2 * n + 1) => u.1 < 2 * m + 1).image ρ, l x := by
    linarith
  have heach : ∀ m ∈ Finset.Ico 1 n,
      (Finset.univ.filter fun u : Fin (2 * n + 1) => u.1 < 2 * m + 1).image ρ =
        Finset.univ.filter fun u : Fin (2 * n + 1) => u.1 < 2 * m + 1 := by
    intro m hm
    have hmeq :
        ∑ x ∈ Finset.univ.filter (fun u : Fin (2 * n + 1) => u.1 < 2 * m + 1), l x =
        ∑ x ∈ (Finset.univ.filter fun u : Fin (2 * n + 1) => u.1 < 2 * m + 1).image ρ, l x := by
      have := (Finset.sum_eq_sum_iff_of_le hpref_ge).mp hsum_eq m hm
      simpa [Finset.image_id] using this
    exact (prefix_sum_le hl (2 * m + 1) (by have := (Finset.mem_Ico.mp hm).2; omega) _
      (hcard_pref m hm)).2 hmeq
  have hpref_iff : ∀ m ≤ n, ∀ u : Fin (2 * n + 1), (ρ u).1 < 2 * m + 1 ↔ u.1 < 2 * m + 1 := by
    intro m hm u
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (ρ u).1 < 1 ↔ ρ u = ⟨0, by omega⟩ :=
        ⟨fun h => Fin.ext (by dsimp; omega), fun h => by simp [h]⟩
      have h2 : u.1 < 1 ↔ u = ⟨0, by omega⟩ :=
        ⟨fun h => Fin.ext (by dsimp; omega), fun h => by simp [h]⟩
      rw [h1, h2]
      exact ⟨fun h => ρ.injective (h.trans hρ0.symm), fun h => by rw [h, hρ0]⟩
    · by_cases hmn : m = n
      · subst hmn
        exact ⟨fun _ => u.2, fun _ => (ρ u).2⟩
      · have hmem : m ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hset := heach m hmem
        constructor
        · intro hlt
          have : ρ u ∈ (Finset.univ.filter fun v : Fin (2 * n + 1) => v.1 < 2 * m + 1).image ρ := by
            rw [hset]; simpa using hlt
          rcases Finset.mem_image.mp this with ⟨v, hv, hev⟩
          have := ρ.injective hev; subst this; simpa using hv
        · intro hlt
          have : ρ u ∈ Finset.univ.filter fun v : Fin (2 * n + 1) => v.1 < 2 * m + 1 := by
            rw [← hset]; exact Finset.mem_image_of_mem ρ (by simpa using hlt)
          simpa using this
  refine ⟨hρ0, fun i => ?_⟩
  have ha1 : (ρ ⟨2 * i.1 + 1, by omega⟩).1 < 2 * (i.1 + 1) + 1 :=
    (hpref_iff (i.1 + 1) (by omega) ⟨2 * i.1 + 1, by omega⟩).mpr (by dsimp; omega)
  have ha2 : ¬ (ρ ⟨2 * i.1 + 1, by omega⟩).1 < 2 * i.1 + 1 :=
    fun h => absurd ((hpref_iff i.1 (by omega) ⟨2 * i.1 + 1, by omega⟩).mp h) (by dsimp; omega)
  have hb1 : (ρ ⟨2 * i.1 + 2, by omega⟩).1 < 2 * (i.1 + 1) + 1 :=
    (hpref_iff (i.1 + 1) (by omega) ⟨2 * i.1 + 2, by omega⟩).mpr (by dsimp; omega)
  have hb2 : ¬ (ρ ⟨2 * i.1 + 2, by omega⟩).1 < 2 * i.1 + 1 :=
    fun h => absurd ((hpref_iff i.1 (by omega) ⟨2 * i.1 + 2, by omega⟩).mp h) (by dsimp; omega)
  have hne : ρ ⟨2 * i.1 + 1, by omega⟩ ≠ ρ ⟨2 * i.1 + 2, by omega⟩ :=
    fun h => by have := congrArg Fin.val (ρ.injective h); simp at this
  have hne' : (ρ ⟨2 * i.1 + 1, by omega⟩).1 ≠ (ρ ⟨2 * i.1 + 2, by omega⟩).1 :=
    fun h => hne (Fin.ext h)
  rcases (show (ρ ⟨2 * i.1 + 1, by omega⟩).1 = 2 * i.1 + 1 ∨
      (ρ ⟨2 * i.1 + 1, by omega⟩).1 = 2 * i.1 + 2 by omega) with h1 | h1
  · exact Or.inl ⟨Fin.ext h1, Fin.ext (by dsimp; omega)⟩
  · exact Or.inr ⟨Fin.ext h1, Fin.ext (by dsimp; omega)⟩

/-- Difference of midtimes between two positions in an ordered schedule, decomposed into lengths
and gaps. -/
private theorem ordered_midtime_diff {N : ℕ} (l : Fin N → ℝ) (s : Fin N → ℝ)
    (a b : Fin N) (hab : a < b) :
    (s b + l b / 2) - (s a + l a / 2) =
      l a / 2 + l b / 2 +
        (∑ r ∈ Finset.univ.filter (fun r : Fin N => a < r ∧ r < b), l r) +
        (∑ r ∈ Finset.univ.filter (fun r : Fin (N - 1) => a.1 ≤ r.1 ∧ r.1 < b.1),
          (s ⟨r.1 + 1, by omega⟩ - (s ⟨r.1, by omega⟩ + l ⟨r.1, by omega⟩))) := by
  obtain ⟨k, hk⟩ : ∃ k, b.1 = a.1 + 1 + k := ⟨b.1 - a.1 - 1, by omega⟩
  induction k generalizing b with
  | zero =>
    have hb1 : b.1 = a.1 + 1 := by omega
    have hmid : (Finset.univ.filter fun r : Fin N => a < r ∧ r < b) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro h1 h2
      have : a.1 < r.1 := h1
      have : r.1 < b.1 := h2
      omega
    have hgap : (Finset.univ.filter fun r : Fin (N - 1) => a.1 ≤ r.1 ∧ r.1 < b.1) =
        {⟨a.1, by omega⟩} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hmid, hgap, Finset.sum_empty, Finset.sum_singleton]
    have ha' : (⟨a.1, by omega⟩ : Fin N) = a := Fin.ext rfl
    have hb' : (⟨a.1 + 1, by omega⟩ : Fin N) = b := Fin.ext hb1.symm
    rw [ha', hb']
    ring
  | succ k ih =>
    let b' : Fin N := ⟨a.1 + 1 + k, by omega⟩
    have hb'lt : a < b' := show a.1 < a.1 + 1 + k by omega
    have hstep := ih b' hb'lt rfl
    have hmid_ins :
        (Finset.univ.filter fun r : Fin N => a < r ∧ r < b) =
        insert b' (Finset.univ.filter fun r : Fin N => a < r ∧ r < b') := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.lt_def, b']
      omega
    have hb'_not_mem : b' ∉ Finset.univ.filter (fun r : Fin N => a < r ∧ r < b') := by
      simp only [Finset.mem_filter, Finset.mem_univ, lt_self_iff_false, and_false,
        not_false_eq_true]
    have hb'_lt : b'.1 < N - 1 := by
      have : b.1 < N := b.2
      simp only [b']; omega
    have hgap_ins :
        (Finset.univ.filter fun r : Fin (N - 1) => a.1 ≤ r.1 ∧ r.1 < b.1) =
        insert ⟨b'.1, hb'_lt⟩
          (Finset.univ.filter fun r : Fin (N - 1) => a.1 ≤ r.1 ∧ r.1 < b'.1) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, b']
      omega
    have hb'_gap_not_mem : (⟨b'.1, hb'_lt⟩ : Fin (N - 1)) ∉
        Finset.univ.filter (fun r : Fin (N - 1) => a.1 ≤ r.1 ∧ r.1 < b'.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, lt_self_iff_false, and_false,
        not_false_eq_true]
    rw [hmid_ins, Finset.sum_insert hb'_not_mem, hgap_ins, Finset.sum_insert hb'_gap_not_mem]
    have hbe1 : (⟨b'.1, by omega⟩ : Fin N) = b' := Fin.ext rfl
    have hbe2 : (⟨b'.1 + 1, by omega⟩ : Fin N) = b := Fin.ext (by simp only [b']; omega)
    rw [hbe1, hbe2]
    linarith

/-- Sum of opposite-pair midtime differences equals the `posWeight`-weighted sum of lengths plus
positively weighted gaps. -/
private theorem sum_opposite_midtime_diffs {n : ℕ} (l : Fin (2 * n + 1) → ℝ)
    (s : Fin (2 * n + 1) → ℝ) :
    (∑ j : Fin n, ((s ⟨2 * n - j.1, by omega⟩ + l ⟨2 * n - j.1, by omega⟩ / 2) -
        (s ⟨j.1, by omega⟩ + l ⟨j.1, by omega⟩ / 2))) =
      (∑ r : Fin (2 * n + 1), posWeight n r * l r) +
        (∑ t : Fin (2 * n), (((min t.1 (2 * n - 1 - t.1) : ℕ) : ℝ) + 1) *
          (s ⟨t.1 + 1, by omega⟩ - (s ⟨t.1, by omega⟩ + l ⟨t.1, by omega⟩))) := by
  have hterm (j : Fin n) := ordered_midtime_diff l s ⟨j.1, by omega⟩ ⟨2 * n - j.1, by omega⟩
    (show j.1 < 2 * n - j.1 by omega)
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 :
      (∑ j : Fin n, l ⟨j.1, by omega⟩ / 2) + (∑ j : Fin n, l ⟨2 * n - j.1, by omega⟩ / 2) +
        (∑ j : Fin n, ∑ r ∈ Finset.univ.filter
          (fun r : Fin (2 * n + 1) => j.1 < r.1 ∧ r.1 < 2 * n - j.1), l r) =
      ∑ r : Fin (2 * n + 1), posWeight n r * l r := by
    have hleft : (∑ j : Fin n, l ⟨j.1, by omega⟩ / 2) =
        ∑ r : Fin (2 * n + 1), if r.1 < n then l r / 2 else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun j : Fin n => ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro j _; simp [j.2]
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro r hr
        have hrn : r.1 < n := (Finset.mem_filter.mp hr).2
        exact ⟨⟨r.1, hrn⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _; rfl
    have hright : (∑ j : Fin n, l ⟨2 * n - j.1, by omega⟩ / 2) =
        ∑ r : Fin (2 * n + 1), if n < r.1 then l r / 2 else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun j : Fin n => ⟨2 * n - j.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro j _; simp; omega
      · intro a _ b _ h; have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
      · intro r hr
        have hrn : n < r.1 := (Finset.mem_filter.mp hr).2
        refine ⟨⟨2 * n - r.1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
      · intro j _; rfl
    have hmid :
        (∑ j : Fin n, ∑ r ∈ Finset.univ.filter
          (fun r : Fin (2 * n + 1) => j.1 < r.1 ∧ r.1 < 2 * n - j.1), l r) =
        ∑ r : Fin (2 * n + 1), ((min r.1 (2 * n - r.1) : ℕ) : ℝ) * l r := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : (Finset.univ.filter fun j : Fin n => j.1 < r.1 ∧ r.1 < 2 * n - j.1).card =
          min r.1 (2 * n - r.1) := by
        have hfeq : (Finset.univ.filter fun j : Fin n => j.1 < r.1 ∧ r.1 < 2 * n - j.1) =
            Finset.univ.filter fun j : Fin n => j.1 < min r.1 (2 * n - r.1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hfeq]
        have hle : min r.1 (2 * n - r.1) ≤ n := by omega
        simpa [Nat.min_eq_right hle] using
          (Fin.card_filter_val_lt (n := n) (m := min r.1 (2 * n - r.1)))
      exact_mod_cast hcard
    rw [hleft, hright, hmid, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold posWeight
    rcases lt_trichotomy r.1 n with hlt | heq | hgt
    · have hne : r.1 ≠ n := ne_of_lt hlt
      have hng : ¬ n < r.1 := not_lt.mpr (le_of_lt hlt)
      simp only [hlt, hne, hng, ↓reduceIte]
      ring
    · simp only [heq, lt_self_iff_false, ↓reduceIte]
      have hmin : min n (2 * n - n) = n := by omega
      rw [hmin]
      ring
    · have hne : r.1 ≠ n := ne_of_gt hgt
      have hnl : ¬ r.1 < n := not_lt.mpr (le_of_lt hgt)
      simp only [hgt, hne, hnl, ↓reduceIte]
      ring
  have h2 :
      (∑ j : Fin n, ∑ t ∈ Finset.univ.filter
        (fun t : Fin (2 * n) => j.1 ≤ t.1 ∧ t.1 < 2 * n - j.1),
          (s ⟨t.1 + 1, by omega⟩ - (s ⟨t.1, by omega⟩ + l ⟨t.1, by omega⟩))) =
      ∑ t : Fin (2 * n), (((min t.1 (2 * n - 1 - t.1) : ℕ) : ℝ) + 1) *
        (s ⟨t.1 + 1, by omega⟩ - (s ⟨t.1, by omega⟩ + l ⟨t.1, by omega⟩)) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter fun j : Fin n => j.1 ≤ t.1 ∧ t.1 < 2 * n - j.1).card =
        min t.1 (2 * n - 1 - t.1) + 1 := by
      have hfeq : (Finset.univ.filter fun j : Fin n => j.1 ≤ t.1 ∧ t.1 < 2 * n - j.1) =
          Finset.univ.filter fun j : Fin n => j.1 < min t.1 (2 * n - 1 - t.1) + 1 := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfeq]
      have hle : min t.1 (2 * n - 1 - t.1) + 1 ≤ n := by omega
      simpa [Nat.min_eq_right hle] using
        (Fin.card_filter_val_lt (n := n) (m := min t.1 (2 * n - 1 - t.1) + 1))
    exact_mod_cast hcard
  have h1' :
      (∑ j : Fin n, l ⟨j.1, by omega⟩ / 2) + (∑ j : Fin n, l ⟨2 * n - j.1, by omega⟩ / 2) +
        (∑ j : Fin n, ∑ r ∈ Finset.univ.filter
          (fun r : Fin (2 * n + 1) =>
            (⟨j.1, by omega⟩ : Fin (2 * n + 1)) < r ∧ r < ⟨2 * n - j.1, by omega⟩), l r) =
      ∑ r : Fin (2 * n + 1), posWeight n r * l r := by
    simpa only [Fin.lt_def] using h1
  have h2' :
      (∑ j : Fin n, ∑ t ∈ Finset.univ.filter
        (fun t : Fin (2 * n + 1 - 1) => j.1 ≤ t.1 ∧ t.1 < 2 * n - j.1),
          (s ⟨t.1 + 1, by omega⟩ - (s ⟨t.1, by omega⟩ + l ⟨t.1, by omega⟩))) =
      ∑ t : Fin (2 * n), (((min t.1 (2 * n - 1 - t.1) : ℕ) : ℝ) + 1) *
        (s ⟨t.1 + 1, by omega⟩ - (s ⟨t.1, by omega⟩ + l ⟨t.1, by omega⟩)) := h2
  linarith

/-- Partitioning `∑ r : Fin (2n + 1), f r` into the center term `f n` and the `n` opposite pairs
`f j + f (2n - j)`. -/
private theorem sum_fin_two_mul_add_one {n : ℕ} (f : Fin (2 * n + 1) → ℝ) :
    ∑ r : Fin (2 * n + 1), f r =
      f ⟨n, by omega⟩ + ∑ j : Fin n, (f ⟨j.1, by omega⟩ + f ⟨2 * n - j.1, by omega⟩) := by
  have hleft : (∑ j : Fin n, f ⟨j.1, by omega⟩) =
      ∑ r : Fin (2 * n + 1), if r.1 < n then f r else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun j : Fin n => ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_
    · intro j _; simp [j.2]
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro r hr; exact ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _; rfl
  have hright : (∑ j : Fin n, f ⟨2 * n - j.1, by omega⟩) =
      ∑ r : Fin (2 * n + 1), if n < r.1 then f r else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun j : Fin n => ⟨2 * n - j.1, by omega⟩) ?_ ?_ ?_ ?_
    · intro j _; simp; omega
    · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
    · intro r hr
      have hrn : n < r.1 := (Finset.mem_filter.mp hr).2
      exact ⟨⟨2 * n - r.1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
    · intro j _; rfl
  have hcenter : f ⟨n, by omega⟩ = ∑ r : Fin (2 * n + 1), if r.1 = n then f r else 0 := by
    rw [Finset.sum_eq_single ⟨n, by omega⟩]
    · simp
    · intro b _ hb; have : b.1 ≠ n := fun h => hb (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_add_distrib, hleft, hright, hcenter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rcases lt_trichotomy r.1 n with hlt | heq | hgt
  · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
  · simp [heq]
  · simp [hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]

/-- Core lower bound and equality characterization for `2n + 1` tasks with strictly increasing
positive lengths `l` and common preferred midtime `M` (`n ≥ 1`). -/
private theorem commonMidtime_bound {n : ℕ} (hn : 0 < n) {l : Fin (2 * n + 1) → ℕ}
    (hpos : ∀ u, 0 < l u) (hl : StrictMono l) (M : ℝ) {s : Fin (2 * n + 1) → ℝ}
    (hs : IsSchedule l s) :
    let π := Tuple.sort s
    let opt := ∑ u : Fin (2 * n + 1), rankWeight n u * (l u : ℝ)
    opt ≤ ∑ u : Fin (2 * n + 1), |s u + (l u : ℝ) / 2 - M| ∧
    (∑ u : Fin (2 * n + 1), |s u + (l u : ℝ) / 2 - M| ≤ opt →
      s (π ⟨n, by omega⟩) + (l (π ⟨n, by omega⟩) : ℝ) / 2 = M ∧
      (∀ t : Fin (2 * n),
        s (π ⟨t.1, by omega⟩) + (l (π ⟨t.1, by omega⟩) : ℝ) = s (π ⟨t.1 + 1, by omega⟩)) ∧
      π ⟨n, by omega⟩ = ⟨0, by omega⟩ ∧
      ∀ i : Fin n,
        (π ⟨n - 1 - i.1, by omega⟩ = ⟨2 * i.1 + 1, by omega⟩ ∧
          π ⟨n + 1 + i.1, by omega⟩ = ⟨2 * i.1 + 2, by omega⟩) ∨
        (π ⟨n - 1 - i.1, by omega⟩ = ⟨2 * i.1 + 2, by omega⟩ ∧
          π ⟨n + 1 + i.1, by omega⟩ = ⟨2 * i.1 + 1, by omega⟩)) := by
  intro π opt
  have hmono : Monotone (s ∘ π) := Tuple.monotone_sort s
  have hgap_nonneg : ∀ t : Fin (2 * n),
      0 ≤ s (π ⟨t.1 + 1, by omega⟩) - (s (π ⟨t.1, by omega⟩) + (l (π ⟨t.1, by omega⟩) : ℝ)) := by
    intro t
    have hne : π ⟨t.1, by omega⟩ ≠ π ⟨t.1 + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val (π.injective h); simp at this
    have hle : s (π ⟨t.1, by omega⟩) ≤ s (π ⟨t.1 + 1, by omega⟩) :=
      hmono (show (⟨t.1, by omega⟩ : Fin (2 * n + 1)) ≤ ⟨t.1 + 1, by omega⟩ by simp [Fin.le_def])
    rcases hs _ _ hne with h1 | h2
    · linarith
    · have hlpos : (0 : ℝ) < l (π ⟨t.1 + 1, by omega⟩) := by exact_mod_cast hpos _
      linarith
  have hcost_eq : ∑ u : Fin (2 * n + 1), |s u + (l u : ℝ) / 2 - M| =
      |s (π ⟨n, by omega⟩) + (l (π ⟨n, by omega⟩) : ℝ) / 2 - M| +
      ∑ j : Fin n,
        (|s (π ⟨j.1, by omega⟩) + (l (π ⟨j.1, by omega⟩) : ℝ) / 2 - M| +
          |s (π ⟨2 * n - j.1, by omega⟩) + (l (π ⟨2 * n - j.1, by omega⟩) : ℝ) / 2 - M|) := by
    rw [← Equiv.sum_comp π (fun u => |s u + (l u : ℝ) / 2 - M|)]
    exact sum_fin_two_mul_add_one (fun r => |s (π r) + (l (π r) : ℝ) / 2 - M|)
  have htri :
      ∑ j : Fin n,
        ((s (π ⟨2 * n - j.1, by omega⟩) + (l (π ⟨2 * n - j.1, by omega⟩) : ℝ) / 2) -
          (s (π ⟨j.1, by omega⟩) + (l (π ⟨j.1, by omega⟩) : ℝ) / 2)) ≤
      ∑ j : Fin n,
        (|s (π ⟨j.1, by omega⟩) + (l (π ⟨j.1, by omega⟩) : ℝ) / 2 - M| +
          |s (π ⟨2 * n - j.1, by omega⟩) + (l (π ⟨2 * n - j.1, by omega⟩) : ℝ) / 2 - M|) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := neg_le_abs (s (π ⟨j.1, by omega⟩) + (l (π ⟨j.1, by omega⟩) : ℝ) / 2 - M)
    have h2 := le_abs_self
      (s (π ⟨2 * n - j.1, by omega⟩) + (l (π ⟨2 * n - j.1, by omega⟩) : ℝ) / 2 - M)
    linarith
  have hdiff := sum_opposite_midtime_diffs (fun r => (l (π r) : ℝ)) (fun r => s (π r))
  let ρ : Equiv.Perm (Fin (2 * n + 1)) := (rankEquivPos n).trans π
  have hreidx : ∑ r : Fin (2 * n + 1), posWeight n r * (l (π r) : ℝ) =
      ∑ u : Fin (2 * n + 1), rankWeight n u * (l (ρ u) : ℝ) := by
    rw [← Equiv.sum_comp (rankEquivPos n) (fun r => posWeight n r * (l (π r) : ℝ))]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [ρ, rankEquivPos, posWeight_rankToPos]
  have hl_real : StrictMono (fun u : Fin (2 * n + 1) => (l u : ℝ)) :=
    fun a b hab => Nat.cast_lt.mpr (hl hab)
  have hperm := rankWeight_perm_ge hn hl_real ρ
  have hgap_sum_ge : 0 ≤ ∑ t : Fin (2 * n), (((min t.1 (2 * n - 1 - t.1) : ℕ) : ℝ) + 1) *
      (s (π ⟨t.1 + 1, by omega⟩) - (s (π ⟨t.1, by omega⟩) + (l (π ⟨t.1, by omega⟩) : ℝ))) :=
    Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (hgap_nonneg t)
  have hcenter_ge : 0 ≤ |s (π ⟨n, by omega⟩) + (l (π ⟨n, by omega⟩) : ℝ) / 2 - M| := abs_nonneg _
  have hperm1 := hperm.1
  refine ⟨by rw [hcost_eq]; linarith, fun hub => ?_⟩
  rw [hcost_eq] at hub
  have hcenter_eq : s (π ⟨n, by omega⟩) + (l (π ⟨n, by omega⟩) : ℝ) / 2 = M :=
    sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
  have hgap_sum_zero :
      ∑ t : Fin (2 * n), (((min t.1 (2 * n - 1 - t.1) : ℕ) : ℝ) + 1) *
        (s (π ⟨t.1 + 1, by omega⟩) -
          (s (π ⟨t.1, by omega⟩) + (l (π ⟨t.1, by omega⟩) : ℝ))) = 0 := by linarith
  have hgap_zero : ∀ t : Fin (2 * n),
      s (π ⟨t.1, by omega⟩) + (l (π ⟨t.1, by omega⟩) : ℝ) = s (π ⟨t.1 + 1, by omega⟩) := fun t => by
    have ht0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (by positivity) (hgap_nonneg j))).mp hgap_sum_zero t (Finset.mem_univ t)
    have hpos_coeff : (0 : ℝ) < ((min t.1 (2 * n - 1 - t.1) : ℕ) : ℝ) + 1 := by positivity
    linarith [(mul_eq_zero.mp ht0).resolve_left (ne_of_gt hpos_coeff)]
  obtain ⟨hρ0, hρpairs⟩ := hperm.2 (by linarith)
  have hπn : π ⟨n, by omega⟩ = ⟨0, by omega⟩ := by simpa [ρ, rankEquivPos, rankToPos] using hρ0
  refine ⟨hcenter_eq, hgap_zero, hπn, fun i => ?_⟩
  have hpair := hρpairs i
  have h1 : rankToPos n ⟨2 * i.1 + 1, by omega⟩ = ⟨n - 1 - i.1, by omega⟩ := by
    ext
    unfold rankToPos
    have hne : 2 * i.1 + 1 ≠ 0 := by omega
    have hmod : (2 * i.1 + 1) % 2 = 1 := by omega
    have hdiv : (2 * i.1 + 1 - 1) / 2 = i.1 := by omega
    simp only [Fin.val_mk, hne, hmod, hdiv, ↓reduceDIte, ↓reduceIte]
  have h2 : rankToPos n ⟨2 * i.1 + 2, by omega⟩ = ⟨n + 1 + i.1, by omega⟩ := by
    ext
    unfold rankToPos
    have hne : 2 * i.1 + 2 ≠ 0 := by omega
    have hmod : ¬ (2 * i.1 + 2) % 2 = 1 := by omega
    have hdiv : (2 * i.1 + 2 - 1) / 2 = i.1 := by omega
    simp only [Fin.val_mk, hne, hmod, hdiv, ↓reduceDIte, ↓reduceIte]
  simpa only [ρ, Equiv.trans_apply, rankEquivPos, Equiv.coe_fn_mk, h1, h2] using hpair

/-! #### Equivalence between `PartitionFeasible` and `TotalDiscrepancyFeasible` -/

private theorem mkTasks_length (as : List ℕ) : (mkTasks as).length = 2 * as.length + 3 := by
  simp [mkTasks, halfLengths, halfLengthsAux_length]

private theorem mkInstance_wellFormed {as : List ℕ} (hne : as ≠ []) :
    WellFormed (mkInstance as) := by
  refine ⟨by simp [mkInstance, mkTasks], ?_, ?_⟩
  · intro x hx
    simp only [mkInstance, mkTasks, List.mem_append, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | ⟨c, hc, rfl⟩) | rfl
    · omega
    · omega
    · have hge := halfLengthsAux_ge 2 as c hc
      omega
    · omega
  · have hlen : 0 < as.length := List.length_pos_iff.mpr hne
    have hcost := paramsAux_cost 2 0 0 as
    change 0 < (paramsAux 2 0 0 as).2.2
    omega

/-- The middle `2n + 1` lengths `(2, 2c₁, ..., 2c₂ₙ)` of `mkInstance as`. -/
private def midLength (as : List ℕ) (u : Fin (2 * as.length + 1)) : ℕ :=
  if h0 : u.1 = 0 then 2
  else 2 * (halfLengths as)[u.1 - 1]'(by rw [halfLengths, halfLengthsAux_length]; omega)

private theorem midLength_pos (as : List ℕ) (u : Fin (2 * as.length + 1)) : 0 < midLength as u := by
  unfold midLength
  split_ifs with h0
  · omega
  · have hge := halfLengthsAux_ge 2 as _ (List.getElem_mem (l := halfLengthsAux 2 as)
      (n := u.1 - 1) (by rw [halfLengthsAux_length]; omega))
    unfold halfLengths; omega

private theorem midLength_strictMono {as : List ℕ} (hpos : ∀ a ∈ as, 0 < a) :
    StrictMono (midLength as) := by
  intro a b hab
  unfold midLength
  split_ifs with ha hb hb
  · exfalso; exact absurd (Fin.ext (by omega)) (ne_of_lt hab)
  · have hge := halfLengthsAux_ge 2 as _ (List.getElem_mem (l := halfLengthsAux 2 as)
      (n := b.1 - 1) (by rw [halfLengthsAux_length]; omega))
    unfold halfLengths; omega
  · exfalso; have : a.1 < b.1 := hab; omega
  · have hlt := halfLengthsAux_strictMono 2 as hpos
      (p := a.1 - 1) (q := b.1 - 1)
      (by rw [halfLengthsAux_length]; omega)
      (by rw [halfLengthsAux_length]; omega) (by have : a.1 < b.1 := hab; omega)
    exact Nat.mul_lt_mul_of_pos_left hlt (by omega)

/-- The optimal middle-task cost `∑ u, rankWeight n u * midLength as u` equals `targetCost as`. -/
private theorem rankWeight_midLength_eq_targetCost (as : List ℕ) :
    ∑ u : Fin (2 * as.length + 1), rankWeight as.length u * (midLength as u : ℝ) =
      (targetCost as : ℝ) := by
  have hsplit (f : Fin (2 * as.length + 1) → ℝ) :
      ∑ u : Fin (2 * as.length + 1), f u =
        f ⟨0, by omega⟩ +
        ∑ i : Fin as.length,
          (f ⟨2 * i.1 + 1, by omega⟩ + f ⟨2 * i.1 + 2, by omega⟩) := by
    rw [Fin.sum_univ_succ]
    congr 1
    have h2 : ∀ (m : ℕ) (g : Fin (2 * m) → ℝ),
        ∑ u : Fin (2 * m), g u =
          ∑ i : Fin m, (g ⟨2 * i.1, by omega⟩ + g ⟨2 * i.1 + 1, by omega⟩) := by
      intro m g
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        have hstep := ih (fun u => g ⟨u.1, by omega⟩)
        have h1 : ∑ u : Fin (2 * (m + 1)), g u =
            (∑ u : Fin (2 * m + 1), g ⟨u.1, by omega⟩) + g ⟨2 * m + 1, by omega⟩ :=
          Fin.sum_univ_castSucc (n := 2 * m + 1) g
        have h2' : ∑ u : Fin (2 * m + 1), g ⟨u.1, by omega⟩ =
            (∑ u : Fin (2 * m), g ⟨u.1, by omega⟩) + g ⟨2 * m, by omega⟩ :=
          Fin.sum_univ_castSucc (n := 2 * m) (fun u => g ⟨u.1, by omega⟩)
        rw [h1, h2', hstep]
        simp only [Fin.val_castSucc, Fin.val_last]
        ring
    have := h2 as.length (fun u => f u.succ)
    simpa [Fin.succ] using this
  rw [hsplit]
  have hcost := paramsAux_cost 2 0 0 as
  change _ = ((paramsAux 2 0 0 as).2.2 : ℝ)
  rw [hcost]
  push_cast
  have h0 : rankWeight as.length ⟨0, by omega⟩ * (midLength as ⟨0, by omega⟩ : ℝ) =
      2 * (as.length : ℝ) := by
    simp [rankWeight, midLength]; ring
  rw [h0]
  have hpair : ∀ i : Fin as.length,
      rankWeight as.length ⟨2 * i.1 + 1, by omega⟩ *
          (midLength as ⟨2 * i.1 + 1, by omega⟩ : ℝ) +
        rankWeight as.length ⟨2 * i.1 + 2, by omega⟩ *
          (midLength as ⟨2 * i.1 + 2, by omega⟩ : ℝ) =
      (((halfLengthsAux 2 as)[2 * i.1]'(by rw [halfLengthsAux_length]; omega) : ℝ) +
        ((halfLengthsAux 2 as)[2 * i.1 + 1]'(by rw [halfLengthsAux_length]; omega) : ℝ)) *
        ((2 * (as.length - i.1) - 1 : ℕ) : ℝ) := by
    intro i
    have hdiv1 : (2 * i.1 + 1 - 1) / 2 = i.1 := by omega
    have hdiv2 : (2 * i.1 + 2 - 1) / 2 = i.1 := by omega
    have hne1 : 2 * i.1 + 1 ≠ 0 := by omega
    have hne2 : 2 * i.1 + 2 ≠ 0 := by omega
    have hcast : ((2 * (as.length - i.1) - 1 : ℕ) : ℝ) =
        2 * ((as.length - i.1 : ℕ) : ℝ) - 1 := by
      have hpos' : 1 ≤ 2 * (as.length - i.1) := by omega
      rw [Nat.cast_sub hpos']
      push_cast
      rfl
    simp only [rankWeight, midLength, halfLengths, hne1, hne2, hdiv1, hdiv2,
      ↓reduceDIte, ↓reduceIte]
    have hsub1 : 2 * i.1 + 1 - 1 = 2 * i.1 := by omega
    have hsub2 : 2 * i.1 + 2 - 1 = 2 * i.1 + 1 := by omega
    simp only [hsub1, hsub2, hcast, Nat.cast_mul, Nat.cast_ofNat]
    ring
  simp_rw [hpair]
  simp only [mul_zero, zero_add]

private theorem mkInstance_taskLength_mid (as : List ℕ) (u : Fin (2 * as.length + 1)) :
    taskLength (mkInstance as) ⟨u.1 + 1, by rw [mkInstance, mkTasks_length]; omega⟩ =
      midLength as u := by
  rcases u with ⟨_ | k, hu⟩
  · rfl
  · unfold taskLength mkInstance mkTasks midLength
    have hk : k < (halfLengths as).length := by rw [halfLengths, halfLengthsAux_length]; omega
    simp only [List.get_eq_getElem, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte, Nat.add_sub_cancel]
    let rest := ((halfLengths as).map fun c => (2 * c, totalHalfSum as + 3)) ++
      [(2, 2 * totalHalfSum as + 5)]
    have hrest : k < rest.length := by
      simp only [rest, List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega
    change (((2, 1) :: (2, totalHalfSum as + 3) :: rest)[k + 2]'(by simp [hrest])).1 = _
    change (rest[k]'hrest).1 = _
    dsimp only [rest]
    rw [List.getElem_append_left (by simpa using hk), List.getElem_map]

private theorem mkInstance_pref_mid (as : List ℕ) (u : Fin (2 * as.length + 1)) :
    preferredMidtime (mkInstance as) ⟨u.1 + 1, by rw [mkInstance, mkTasks_length]; omega⟩ =
      totalHalfSum as + 3 := by
  rcases u with ⟨_ | k, hu⟩
  · rfl
  · unfold preferredMidtime mkInstance mkTasks
    have hk : k < (halfLengths as).length := by rw [halfLengths, halfLengthsAux_length]; omega
    simp only [List.get_eq_getElem]
    let rest := ((halfLengths as).map fun c => (2 * c, totalHalfSum as + 3)) ++
      [(2, 2 * totalHalfSum as + 5)]
    have hrest : k < rest.length := by
      simp only [rest, List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega
    change (((2, 1) :: (2, totalHalfSum as + 3) :: rest)[k + 2]'(by simp [hrest])).2 = _
    change (rest[k]'hrest).2 = _
    dsimp only [rest]
    rw [List.getElem_append_left (by simpa using hk), List.getElem_map]

private theorem mkInstance_left_blocker (as : List ℕ) :
    taskLength (mkInstance as) ⟨0, by rw [mkInstance, mkTasks_length]; omega⟩ = 2 ∧
    preferredMidtime (mkInstance as) ⟨0, by rw [mkInstance, mkTasks_length]; omega⟩ = 1 :=
  ⟨rfl, rfl⟩

private theorem mkInstance_right_blocker (as : List ℕ) :
    taskLength (mkInstance as) ⟨2 * as.length + 2, by rw [mkInstance, mkTasks_length]; omega⟩ = 2 ∧
    preferredMidtime (mkInstance as)
        ⟨2 * as.length + 2, by rw [mkInstance, mkTasks_length]; omega⟩ =
      2 * totalHalfSum as + 5 := by
  unfold taskLength preferredMidtime mkInstance mkTasks
  have hlen : ((halfLengths as).map fun c => (2 * c, totalHalfSum as + 3)).length =
      2 * as.length := by
    simp [halfLengths, halfLengthsAux_length]
  have hget :
      (((2, 1) :: (2, totalHalfSum as + 3) ::
        (((halfLengths as).map fun c => (2 * c, totalHalfSum as + 3)) ++
          [(2, 2 * totalHalfSum as + 5)]))[2 * as.length + 2]'(by simp [hlen])) =
      (2, 2 * totalHalfSum as + 5) := by
    change ((((halfLengths as).map fun c => (2 * c, totalHalfSum as + 3)) ++
      [(2, 2 * totalHalfSum as + 5)])[2 * as.length]'(by simp [hlen])) = _
    rw [List.getElem_append_right (by omega)]
    simp [hlen]
  simp only [List.get_eq_getElem]
  exact ⟨congrArg Prod.fst hget, congrArg Prod.snd hget⟩

/-- Splitting a sum over all `2n + 3` tasks into left blocker, middle `2n + 1` tasks, and right
blocker. -/
private theorem sum_tasks_split (as : List ℕ) (f : Task (mkInstance as) → ℝ) :
    ∑ t : Task (mkInstance as), f t =
      f ⟨0, by rw [mkInstance, mkTasks_length]; omega⟩ +
      (∑ u : Fin (2 * as.length + 1),
        f ⟨u.1 + 1, by rw [mkInstance, mkTasks_length]; omega⟩) +
      f ⟨2 * as.length + 2, by rw [mkInstance, mkTasks_length]; omega⟩ := by
  have hN : (mkInstance as).1.length = 2 * as.length + 3 := mkTasks_length as
  let e : Task (mkInstance as) ≃ Fin (2 * as.length + 3) := finCongr hN
  rw [← Equiv.sum_comp e.symm f, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : e.symm 0 = ⟨0, by rw [mkInstance, mkTasks_length]; omega⟩ := rfl
  have hmid : ∀ u : Fin (2 * as.length + 1),
      e.symm u.castSucc.succ = ⟨u.1 + 1, by rw [mkInstance, mkTasks_length]; omega⟩ :=
    fun u => Fin.ext rfl
  have hR : e.symm (Fin.last (2 * as.length + 1)).succ =
      ⟨2 * as.length + 2, by rw [mkInstance, mkTasks_length]; omega⟩ :=
    Fin.ext rfl
  simp_rw [h0, hmid, hR]
  ring

private theorem totalHalfSum_decomp (as : List ℕ) :
    totalHalfSum as =
      2 * (∑ i : Fin as.length,
        (halfLengths as)[2 * i.1]'(by rw [halfLengths, halfLengthsAux_length]; omega)) +
      as.sum := by
  have hS : totalHalfSum as = ∑ i : Fin as.length,
      ((halfLengths as)[2 * i.1]'(by rw [halfLengths, halfLengthsAux_length]; omega) +
        (halfLengths as)[2 * i.1 + 1]'(by rw [halfLengths, halfLengthsAux_length]; omega)) := by
    rw [totalHalfSum_eq, halfLengths_sum_pairs]
  have has_sum : as.sum = ∑ i : Fin as.length, as[i.1] := (Fin.sum_univ_getElem as).symm
  rw [hS, has_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hstep := halfLengthsAux_getElem_pair 2 as i.1 i.2
  have h2 : (halfLengths as)[2 * i.1 + 1]'(by rw [halfLengths, halfLengthsAux_length]; omega) =
      (halfLengths as)[2 * i.1]'(by rw [halfLengths, halfLengthsAux_length]; omega) + as[i.1] :=
    hstep
  omega

private theorem pick_sum_eq : ∀ (l : List ℕ) (m : List Bool),
    (SSVerify.pick l m).sum = ∑ i : Fin l.length, if m.getD i.1 false then l[i.1] else 0
  | [], _ => by simp [SSVerify.pick]
  | a :: l, m => by
    change (SSVerify.pick (a :: l) m).sum =
      ∑ i : Fin (l.length + 1), if m.getD i.1 false then (a :: l)[i.1] else 0
    rw [Fin.sum_univ_succ]
    cases m with
    | nil =>
      simp only [SSVerify.pick, List.headD_nil, Bool.false_eq_true, ↓reduceIte,
        List.tail_nil, Fin.val_zero, List.getD_nil, Fin.val_succ]
      simpa using pick_sum_eq l []
    | cons c m =>
      simp only [SSVerify.pick, List.headD_cons, List.tail_cons, Fin.val_zero,
        List.getD_cons_zero, List.getElem_cons_zero, Fin.val_succ, List.getD_cons_succ,
        List.getElem_cons_succ]
      cases c <;> simp [pick_sum_eq l m]

private theorem mkInstance_feasible_mp {as : List ℕ} (hne : as ≠ []) (hpos : ∀ a ∈ as, 0 < a) :
    TotalDiscrepancyFeasible (mkInstance as) → Partition.PartitionFeasible as := by
  set n := as.length
  set S := totalHalfSum as
  set M : ℝ := ((S + 3 : ℕ) : ℝ)
  have hn : 0 < n := List.length_pos_iff.mpr hne
  rintro ⟨s, hs, hcost⟩
  let tL : Task (mkInstance as) := ⟨0, by rw [mkInstance, mkTasks_length]; omega⟩
  let tR : Task (mkInstance as) := ⟨2 * n + 2, by rw [mkInstance, mkTasks_length]; omega⟩
  let tM (u : Fin (2 * n + 1)) : Task (mkInstance as) :=
    ⟨u.1 + 1, by rw [mkInstance, mkTasks_length]; omega⟩
  let sMid : Fin (2 * n + 1) → ℝ := fun u => s (tM u)
  have hsMid : IsSchedule (midLength as) sMid := fun a b hab => by
    have hne' : tM a ≠ tM b := fun h =>
      hab (Fin.ext (by have := congrArg Fin.val h; simp [tM] at this; omega))
    have h := hs (tM a) (tM b) hne'
    rwa [mkInstance_taskLength_mid, mkInstance_taskLength_mid] at h
  rw [sum_tasks_split as] at hcost
  have hL := mkInstance_left_blocker as
  have hR := mkInstance_right_blocker as
  have hmid_eq :
      (∑ u : Fin (2 * n + 1),
        |s (tM u) + (taskLength (mkInstance as) (tM u) : ℝ) / 2 -
          (preferredMidtime (mkInstance as) (tM u) : ℝ)|) =
      ∑ u : Fin (2 * n + 1), |sMid u + (midLength as u : ℝ) / 2 - M| :=
    Finset.sum_congr rfl fun u _ => by rw [mkInstance_taskLength_mid, mkInstance_pref_mid]
  change |s tL + (taskLength (mkInstance as) tL : ℝ) / 2 -
        (preferredMidtime (mkInstance as) tL : ℝ)| +
      (∑ u : Fin (2 * n + 1), |s (tM u) + (taskLength (mkInstance as) (tM u) : ℝ) / 2 -
        (preferredMidtime (mkInstance as) (tM u) : ℝ)|) +
      |s tR + (taskLength (mkInstance as) tR : ℝ) / 2 -
        (preferredMidtime (mkInstance as) tR : ℝ)| ≤ (targetCost as : ℝ) at hcost
  rw [hmid_eq] at hcost
  have hopt := rankWeight_midLength_eq_targetCost as
  have hbound := commonMidtime_bound hn (midLength_pos as) (midLength_strictMono hpos) M hsMid
  have hmid_le : ∑ u : Fin (2 * n + 1), |sMid u + (midLength as u : ℝ) / 2 - M| ≤
      ∑ u : Fin (2 * n + 1), rankWeight n u * (midLength as u : ℝ) := by
    rw [hopt]
    linarith [abs_nonneg (s tL + (taskLength (mkInstance as) tL : ℝ) / 2 -
        (preferredMidtime (mkInstance as) tL : ℝ)),
      abs_nonneg (s tR + (taskLength (mkInstance as) tR : ℝ) / 2 -
        (preferredMidtime (mkInstance as) tR : ℝ))]
  have hL_zero : s tL = 0 := by
    have habs : |s tL + (taskLength (mkInstance as) tL : ℝ) / 2 -
        (preferredMidtime (mkInstance as) tL : ℝ)| = 0 := by
      have := hbound.1; rw [hopt] at this
      linarith [abs_nonneg (s tL + (taskLength (mkInstance as) tL : ℝ) / 2 -
          (preferredMidtime (mkInstance as) tL : ℝ)),
        abs_nonneg (s tR + (taskLength (mkInstance as) tR : ℝ) / 2 -
          (preferredMidtime (mkInstance as) tR : ℝ))]
    have hsub := sub_eq_zero.mp (abs_eq_zero.mp habs)
    rw [hL.1, hL.2] at hsub; norm_num at hsub; linarith
  have hR_zero : s tR = (2 * S + 4 : ℝ) := by
    have habs : |s tR + (taskLength (mkInstance as) tR : ℝ) / 2 -
        (preferredMidtime (mkInstance as) tR : ℝ)| = 0 := by
      have := hbound.1; rw [hopt] at this
      linarith [abs_nonneg (s tL + (taskLength (mkInstance as) tL : ℝ) / 2 -
          (preferredMidtime (mkInstance as) tL : ℝ)),
        abs_nonneg (s tR + (taskLength (mkInstance as) tR : ℝ) / 2 -
          (preferredMidtime (mkInstance as) tR : ℝ))]
    have hsub := sub_eq_zero.mp (abs_eq_zero.mp habs)
    rw [hR.1, hR.2] at hsub; push_cast at hsub; linarith
  obtain ⟨hcenter, hgap, hπn, hpairs⟩ := hbound.2 hmid_le
  set π := Tuple.sort sMid
  have hsn : sMid (π ⟨n, by omega⟩) = (S + 2 : ℝ) := by
    rw [hπn] at hcenter ⊢
    simp only [midLength, ↓reduceDIte, M, Nat.cast_add, Nat.cast_ofNat] at hcenter; linarith
  have hsn_end : sMid (π ⟨n, by omega⟩) + (midLength as (π ⟨n, by omega⟩) : ℝ) = (S + 4 : ℝ) := by
    rw [hsn, hπn]; simp [midLength]; ring
  have hleft_ge2 : ∀ d ≤ n, (2 : ℝ) ≤ sMid (π ⟨n - d, by omega⟩) := by
    intro d hd
    induction d with
    | zero => simp only [Nat.sub_zero, hsn]; linarith [Nat.cast_nonneg (α := ℝ) S]
    | succ d ih =>
      have hprev := ih (by omega)
      have htouch := hgap ⟨n - (d + 1), by omega⟩
      have hidx : n - (d + 1) + 1 = n - d := by omega
      simp only [hidx] at htouch
      have hno := hs tL (tM (π ⟨n - (d + 1), by omega⟩))
        (fun h => by have := congrArg Fin.val h; simp [tL, tM] at this)
      rw [hL_zero, hL.1, mkInstance_taskLength_mid] at hno
      rcases hno with hok | hbad
      · norm_num at hok; exact hok
      · linarith
  have hright_le : ∀ (d : ℕ) (hd : d ≤ n),
      sMid (π ⟨n + d, by omega⟩) + (midLength as (π ⟨n + d, by omega⟩) : ℝ) ≤
        (2 * S + 4 : ℝ) := by
    intro d
    induction d with
    | zero => intro _; simp only [Nat.add_zero, hsn_end]; linarith [Nat.cast_nonneg (α := ℝ) S]
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have htouch := hgap ⟨n + d, by omega⟩
      have hno := hs tR (tM (π ⟨n + d + 1, by omega⟩))
        (fun h => by have := congrArg Fin.val h; simp [tR, tM] at this; omega)
      rw [hR_zero, hR.1, mkInstance_taskLength_mid] at hno
      rcases hno with hbad | hok
      · norm_num at hbad; linarith
      · exact hok
  have hleft_tele : ∀ (d : ℕ) (hd : d ≤ n),
      sMid (π ⟨n - d, by omega⟩) +
        (∑ j : Fin d, (midLength as (π ⟨n - 1 - j.1, by omega⟩) : ℝ)) =
        sMid (π ⟨n, by omega⟩) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (by omega)
      have htouch := hgap ⟨n - (d + 1), by omega⟩
      have hidx1 : n - (d + 1) + 1 = n - d := by omega
      have hidx2 : n - 1 - d = n - (d + 1) := by omega
      simp only [hidx1] at htouch
      simp only [Fin.val_castSucc, Fin.val_last, hidx2]; linarith
  have hright_tele : ∀ (d : ℕ) (hd : d ≤ n),
      sMid (π ⟨n + d, by omega⟩) + (midLength as (π ⟨n + d, by omega⟩) : ℝ) =
        sMid (π ⟨n, by omega⟩) + (midLength as (π ⟨n, by omega⟩) : ℝ) +
          ∑ j : Fin d, (midLength as (π ⟨n + 1 + j.1, by omega⟩) : ℝ) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (by omega)
      have htouch := hgap ⟨n + d, by omega⟩
      simp only [Fin.val_castSucc, Fin.val_last]
      have hidx : n + (d + 1) = n + d + 1 := by omega
      have hidx2 : n + 1 + d = n + d + 1 := by omega
      simp only [hidx, hidx2] at *; linarith
  have hleft_le_S : ∑ i : Fin n, (midLength as (π ⟨n - 1 - i.1, by omega⟩) : ℝ) ≤ (S : ℝ) := by
    have h1 := hleft_ge2 n le_rfl
    have h2 := hleft_tele n le_rfl
    simp only [Nat.sub_self] at h1 h2; linarith
  have hright_le_S : ∑ i : Fin n, (midLength as (π ⟨n + 1 + i.1, by omega⟩) : ℝ) ≤ (S : ℝ) := by
    have h1 := hright_le n le_rfl; have h2 := hright_tele n le_rfl; linarith
  have hpair_sum : ∀ i : Fin n,
      (midLength as (π ⟨n - 1 - i.1, by omega⟩) : ℝ) +
        (midLength as (π ⟨n + 1 + i.1, by omega⟩) : ℝ) =
      2 * (((halfLengths as)[2 * i.1]'(by rw [halfLengths, halfLengthsAux_length]; omega) : ℝ) +
        ((halfLengths as)[2 * i.1 + 1]'(by
          rw [halfLengths, halfLengthsAux_length]; omega) : ℝ)) := by
    intro i
    rcases hpairs i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (
      rw [h1, h2]
      simp only [midLength, Nat.add_eq_zero_iff, one_ne_zero, OfNat.ofNat_ne_zero,
        and_false, ↓reduceDIte, Nat.add_sub_cancel]
      have hsub : 2 * i.1 + 2 - 1 = 2 * i.1 + 1 := by omega
      simp only [hsub, Nat.cast_mul, Nat.cast_ofNat]; ring)
  have htot_eq :
      (∑ i : Fin n, (midLength as (π ⟨n - 1 - i.1, by omega⟩) : ℝ)) +
        (∑ i : Fin n, (midLength as (π ⟨n + 1 + i.1, by omega⟩) : ℝ)) = 2 * (S : ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hpair_sum, ← Finset.mul_sum]
    have hS : S = ∑ i : Fin n,
        ((halfLengths as)[2 * i.1]'(by rw [halfLengths, halfLengthsAux_length]; omega) +
          (halfLengths as)[2 * i.1 + 1]'(by rw [halfLengths, halfLengthsAux_length]; omega)) := by
      rw [show S = totalHalfSum as from rfl, totalHalfSum_eq, halfLengths_sum_pairs]
    rw [hS]; push_cast; rfl
  have hleft_eq_S : ∑ i : Fin n, (midLength as (π ⟨n - 1 - i.1, by omega⟩) : ℝ) = (S : ℝ) := by
    linarith
  let f : Fin n → Bool := fun i => decide (π ⟨n - 1 - i.1, by omega⟩ = ⟨2 * i.1 + 2, by omega⟩)
  let mask : List Bool := List.ofFn f
  refine ⟨SSVerify.pick as mask, SSVerify.pick_sublist as mask, ?_⟩
  have hpick_sum : (SSVerify.pick as mask).sum =
      ∑ i : Fin n, if π ⟨n - 1 - i.1, by omega⟩ = ⟨2 * i.1 + 2, by omega⟩ then as[i.1] else 0 := by
    rw [pick_sum_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hget : mask.getD i.1 false = f i := by
      have hi : i.1 < mask.length := by simp only [mask, List.length_ofFn]; exact i.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      simp [mask]
    rw [hget]
    simp [f]
  have hleft_nat : ∑ i : Fin n, midLength as (π ⟨n - 1 - i.1, by omega⟩) = S := by
    exact_mod_cast hleft_eq_S
  have hleft_decomp :
      ∑ i : Fin n, midLength as (π ⟨n - 1 - i.1, by omega⟩) =
      2 * (∑ i : Fin n,
        (halfLengths as)[2 * i.1]'(by rw [halfLengths, halfLengthsAux_length]; omega)) +
        2 * (SSVerify.pick as mask).sum := by
    rw [hpick_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hstep := halfLengthsAux_getElem_pair 2 as i.1 i.2
    rcases hpairs i with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hne' : π ⟨n - 1 - i.1, by omega⟩ ≠ ⟨2 * i.1 + 2, by omega⟩ := by
        rw [h1]; intro h; have := congrArg Fin.val h; simp only at this; omega
      simp only [hne', ↓reduceIte]
      rw [h1]
      simp [midLength]
    · simp only [h1, ↓reduceIte, midLength, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
        ↓reduceDIte]
      have hsub : 2 * i.1 + 2 - 1 = 2 * i.1 + 1 := by omega
      simp only [hsub, halfLengths, hstep]; ring
  have hS_decomp : S = 2 * (∑ i : Fin n,
      (halfLengths as)[2 * i.1]'(by rw [halfLengths, halfLengthsAux_length]; omega)) + as.sum :=
    totalHalfSum_decomp as
  omega

private theorem mkInstance_feasible_mpr {as : List ℕ} :
    Partition.PartitionFeasible as → TotalDiscrepancyFeasible (mkInstance as) := by
  set n := as.length
  set S := totalHalfSum as
  set M : ℝ := ((S + 3 : ℕ) : ℝ)
  rintro ⟨sub, hsub, hsum⟩
  obtain ⟨w, _, rfl⟩ := SSVerify.exists_pick hsub
  let b : Fin n → Bool := fun i => w.getD i.1 false
  have hpick_sum : (SSVerify.pick as w).sum = ∑ i : Fin n, if b i then as[i.1] else 0 :=
    pick_sum_eq as w
  let π : Equiv.Perm (Fin (2 * n + 1)) := (rankEquivPos n).symm.trans (pairSwap b)
  have hπ_n : π ⟨n, by omega⟩ = ⟨0, by omega⟩ := by
    change pairSwapFun b (posToRank n ⟨n, by omega⟩) = ⟨0, by omega⟩
    simp [posToRank, pairSwapFun]
  have hπ_left (i : Fin n) :
      π ⟨n - 1 - i.1, by omega⟩ =
        if b i then ⟨2 * i.1 + 2, by omega⟩ else ⟨2 * i.1 + 1, by omega⟩ := by
    have hpos_eq : posToRank n ⟨n - 1 - i.1, by omega⟩ = ⟨2 * i.1 + 1, by omega⟩ := by
      ext; unfold posToRank
      have h1 : n - 1 - i.1 ≠ n := by omega
      have h2 : n - 1 - i.1 < n := by omega
      simp only [h1, h2, ↓reduceDIte, ↓reduceIte]; omega
    change pairSwapFun b (posToRank n ⟨n - 1 - i.1, by omega⟩) = _
    rw [hpos_eq]; unfold pairSwapFun
    have hne0 : 2 * i.1 + 1 ≠ 0 := by omega
    have hmod : (2 * i.1 + 1) % 2 = 1 := by omega
    have hidx : (⟨(2 * i.1 + 1 - 1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    simp only [hne0, ↓reduceDIte, hidx, hmod]
  let startPos : Fin (2 * n + 1) → ℝ := fun r =>
    2 + ∑ q ∈ Finset.univ.filter (fun q : Fin (2 * n + 1) => q < r), (midLength as (π q) : ℝ)
  let tL : Task (mkInstance as) := ⟨0, by rw [mkInstance, mkTasks_length]; omega⟩
  let tR : Task (mkInstance as) := ⟨2 * n + 2, by rw [mkInstance, mkTasks_length]; omega⟩
  let tM (u : Fin (2 * n + 1)) : Task (mkInstance as) :=
    ⟨u.1 + 1, by rw [mkInstance, mkTasks_length]; omega⟩
  let s : Task (mkInstance as) → ℝ := fun t =>
    if h0 : t.1 = 0 then 0
    else if hR : t.1 = 2 * n + 2 then (2 * S + 4 : ℝ)
    else startPos (π.symm ⟨t.1 - 1, by
      have ht : t.1 < (mkTasks as).length := t.2
      rw [mkTasks_length] at ht; omega⟩)
  have hleft_sum : ∑ j : Fin n, (midLength as (π ⟨j.1, by omega⟩) : ℝ) = (S : ℝ) := by
    have hre : ∑ j : Fin n, (midLength as (π ⟨j.1, by omega⟩) : ℝ) =
        ∑ i : Fin n, (midLength as (π ⟨n - 1 - i.1, by omega⟩) : ℝ) := by
      refine Finset.sum_nbij (fun j : Fin n => ⟨n - 1 - j.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
      · intro i _; exact ⟨⟨n - 1 - i.1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
      · intro j _; congr 3; exact Fin.ext (by dsimp; omega)
    rw [hre]
    suffices ∑ i : Fin n, midLength as (π ⟨n - 1 - i.1, by omega⟩) = S by exact_mod_cast this
    have hnat :
        ∑ i : Fin n, midLength as (π ⟨n - 1 - i.1, by omega⟩) =
        2 * (∑ i : Fin n,
          (halfLengths as)[2 * i.1]'(by rw [halfLengths, halfLengthsAux_length]; omega)) +
          2 * (SSVerify.pick as w).sum := by
      rw [hpick_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hstep := halfLengthsAux_getElem_pair 2 as i.1 i.2
      rw [hπ_left i]
      cases hb : b i <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · simp [midLength]
      · simp only [midLength, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceDIte]
        have hsub : 2 * i.1 + 2 - 1 = 2 * i.1 + 1 := by omega
        simp only [hsub, halfLengths, hstep]; ring
    have hS_decomp : S = 2 * (∑ i : Fin n,
        (halfLengths as)[2 * i.1]'(by rw [halfLengths, halfLengthsAux_length]; omega)) + as.sum :=
      totalHalfSum_decomp as
    omega
  have hmid_tot : ∑ r : Fin (2 * n + 1), (midLength as (π r) : ℝ) = (2 * S + 2 : ℝ) := by
    rw [Equiv.sum_comp π (fun u => (midLength as u : ℝ)), Fin.sum_univ_succ]
    have h0 : (midLength as 0 : ℝ) = 2 := by simp [midLength]
    rw [h0]
    have hrest : ∑ u : Fin (2 * n), (midLength as u.succ : ℝ) = (2 * S : ℝ) := by
      have hS : S = (halfLengths as).sum := totalHalfSum_eq as
      have hnat : ∑ u : Fin (2 * n), midLength as u.succ = 2 * S := by
        rw [hS, ← Fin.sum_univ_getElem (halfLengths as)]
        have hlen : (halfLengths as).length = 2 * n := halfLengthsAux_length 2 as
        rw [← Equiv.sum_comp (finCongr hlen).symm
          (fun u : Fin (halfLengths as).length => (halfLengths as)[u.1]), Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by simp [midLength, Fin.succ]
      exact_mod_cast hnat
    rw [hrest]; ring
  have hstart_step : ∀ r : Fin (2 * n),
      startPos ⟨r.1, by omega⟩ + (midLength as (π ⟨r.1, by omega⟩) : ℝ) =
        startPos ⟨r.1 + 1, by omega⟩ := fun r => by
    unfold startPos
    have hins : (Finset.univ.filter fun q : Fin (2 * n + 1) => q < ⟨r.1 + 1, by omega⟩) =
        insert ⟨r.1, by omega⟩
          (Finset.univ.filter fun q : Fin (2 * n + 1) => q < ⟨r.1, by omega⟩) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.lt_def]; omega
    have hnm : (⟨r.1, by omega⟩ : Fin (2 * n + 1)) ∉
        Finset.univ.filter (fun q : Fin (2 * n + 1) => q < ⟨r.1, by omega⟩) := by simp
    rw [hins, Finset.sum_insert hnm]; ring
  have hstart_mono : ∀ r₁ r₂ : Fin (2 * n + 1), r₁ < r₂ →
      startPos r₁ + (midLength as (π r₁) : ℝ) ≤ startPos r₂ := fun r₁ r₂ hlt => by
    unfold startPos
    have hsub : insert r₁ (Finset.univ.filter fun q : Fin (2 * n + 1) => q < r₁) ⊆
        Finset.univ.filter fun q : Fin (2 * n + 1) => q < r₂ := fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rcases hq with rfl | hq <;> [exact hlt; exact lt_trans hq hlt]
    have hnm : r₁ ∉ Finset.univ.filter (fun q : Fin (2 * n + 1) => q < r₁) := by simp
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun q => (midLength as (π q) : ℝ)) (fun _ _ _ => Nat.cast_nonneg _)
    rw [Finset.sum_insert hnm] at hsum_le; linarith
  have hstart_bounds : ∀ r : Fin (2 * n + 1),
      2 ≤ startPos r ∧ startPos r + (midLength as (π r) : ℝ) ≤ (2 * S + 4 : ℝ) := fun r => by
    constructor
    · unfold startPos
      linarith [Finset.sum_nonneg (s := Finset.univ.filter fun q : Fin (2 * n + 1) => q < r)
        (f := fun q => (midLength as (π q) : ℝ)) (fun _ _ => Nat.cast_nonneg _)]
    · unfold startPos
      have hnm : r ∉ Finset.univ.filter (fun q : Fin (2 * n + 1) => q < r) := by simp
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ (insert r (Finset.univ.filter fun q : Fin (2 * n + 1) => q < r)))
        (f := fun q => (midLength as (π q) : ℝ)) (fun _ _ _ => Nat.cast_nonneg _)
      rw [Finset.sum_insert hnm, hmid_tot] at hle; linarith
  have hstart_n : startPos ⟨n, by omega⟩ = (S + 2 : ℝ) := by
    unfold startPos
    have hfilt :
        ∑ q ∈ Finset.univ.filter (fun q : Fin (2 * n + 1) => q < ⟨n, by omega⟩),
          (midLength as (π q) : ℝ) =
        ∑ j : Fin n, (midLength as (π ⟨j.1, by omega⟩) : ℝ) := by
      refine (Finset.sum_nbij (fun j : Fin n => (⟨j.1, by omega⟩ : Fin (2 * n + 1)))
        ?_ ?_ ?_ ?_).symm
      · intro j _; simp [Fin.lt_def, j.2]
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro q hq; exact ⟨⟨q.1, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [hfilt, hleft_sum]; ring
  refine ⟨s, ?_, ?_⟩
  · intro a b hab
    have hL := mkInstance_left_blocker as
    have hbounds (t : Task (mkInstance as)) (ht0 : t.1 ≠ 0) (htR : t.1 ≠ 2 * n + 2) :
        2 ≤ s t ∧ s t + (taskLength (mkInstance as) t : ℝ) ≤ 2 * S + 4 := by
      have htlt : t.1 < 2 * n + 3 := by simpa [mkInstance, mkTasks_length] using t.2
      let u : Fin (2 * n + 1) := ⟨t.1 - 1, by omega⟩
      have ht_eq : t = tM u := Fin.ext (by simp [tM, u]; omega)
      have hsl : s t = startPos (π.symm u) := by simp [s, ht0, htR, u]
      have htl : taskLength (mkInstance as) t = midLength as (π (π.symm u)) := by
        rw [Equiv.apply_symm_apply, ht_eq, mkInstance_taskLength_mid]
      rw [hsl, htl]; exact hstart_bounds (π.symm u)
    have h0_le (t : Task (mkInstance as)) (ht0 : t.1 ≠ 0) :
        s tL + (taskLength (mkInstance as) tL : ℝ) ≤ s t := by
      rw [hL.1]; have hs0 : s tL = 0 := by simp [s, tL]
      rw [hs0]
      by_cases htR : t.1 = 2 * n + 2
      · have : s t = 2 * S + 4 := by simp [s, htR]
        rw [this]; norm_num; linarith [Nat.cast_nonneg (α := ℝ) S]
      · have := (hbounds t ht0 htR).1; norm_num; linarith
    have hR_ge (t : Task (mkInstance as)) (htR : t.1 ≠ 2 * n + 2) :
        s t + (taskLength (mkInstance as) t : ℝ) ≤ s tR := by
      have hsR : s tR = 2 * S + 4 := by simp [s, tR]
      rw [hsR]
      by_cases ht0 : t.1 = 0
      · have ht : t = tL := Fin.ext ht0
        rw [ht, hL.1]; have : s tL = 0 := by simp [s, tL]
        rw [this]; norm_num; linarith [Nat.cast_nonneg (α := ℝ) S]
      · exact (hbounds t ht0 htR).2
    by_cases ha0 : a.1 = 0
    · rw [show a = tL from Fin.ext ha0]
      exact Or.inl (h0_le b fun h => hab (Fin.ext (ha0.trans h.symm)))
    · by_cases hb0 : b.1 = 0
      · rw [show b = tL from Fin.ext hb0]; exact Or.inr (h0_le a ha0)
      · by_cases haR : a.1 = 2 * n + 2
        · rw [show a = tR from Fin.ext haR]
          exact Or.inr (hR_ge b fun h => hab (Fin.ext (haR.trans h.symm)))
        · by_cases hbR : b.1 = 2 * n + 2
          · rw [show b = tR from Fin.ext hbR]; exact Or.inl (hR_ge a haR)
          · have halt : a.1 < 2 * n + 3 := by simpa [mkInstance, mkTasks_length] using a.2
            have hblt : b.1 < 2 * n + 3 := by simpa [mkInstance, mkTasks_length] using b.2
            let ua : Fin (2 * n + 1) := ⟨a.1 - 1, by omega⟩
            let ub : Fin (2 * n + 1) := ⟨b.1 - 1, by omega⟩
            have hae : a = tM ua := Fin.ext (by simp [tM, ua]; omega)
            have hbe : b = tM ub := Fin.ext (by simp [tM, ub]; omega)
            have hne_r : π.symm ua ≠ π.symm ub := fun h => hab (Fin.ext (by
              have := congrArg Fin.val (π.symm.injective h); simp [ua, ub] at this; omega))
            have hsa : s a = startPos (π.symm ua) := by simp [s, ha0, haR, ua]
            have hsb : s b = startPos (π.symm ub) := by simp [s, hb0, hbR, ub]
            have hla : taskLength (mkInstance as) a = midLength as (π (π.symm ua)) := by
              rw [Equiv.apply_symm_apply, hae, mkInstance_taskLength_mid]
            have hlb' : taskLength (mkInstance as) b = midLength as (π (π.symm ub)) := by
              rw [Equiv.apply_symm_apply, hbe, mkInstance_taskLength_mid]
            rw [hsa, hsb, hla, hlb']
            rcases lt_or_gt_of_ne hne_r with hlt | hgt
            · exact Or.inl (hstart_mono _ _ hlt)
            · exact Or.inr (hstart_mono _ _ hgt)
  · rw [sum_tasks_split]
    have hL := mkInstance_left_blocker as
    have hR := mkInstance_right_blocker as
    have hL0 : |s tL + (taskLength (mkInstance as) tL : ℝ) / 2 -
        (preferredMidtime (mkInstance as) tL : ℝ)| = 0 := by rw [hL.1, hL.2]; simp [s, tL]
    have hR0 : |s tR + (taskLength (mkInstance as) tR : ℝ) / 2 -
        (preferredMidtime (mkInstance as) tR : ℝ)| = 0 := by
      rw [hR.1, hR.2]; have hsR : s tR = 2 * S + 4 := by simp [s, tR]
      rw [hsR]; push_cast
      rw [show (2 * (S : ℝ) + 4) + 2 / 2 - (2 * (S : ℝ) + 5) = 0 by ring, abs_zero]
    change |s tL + (taskLength (mkInstance as) tL : ℝ) / 2 -
        (preferredMidtime (mkInstance as) tL : ℝ)| +
      (∑ u : Fin (2 * n + 1), |s (tM u) + (taskLength (mkInstance as) (tM u) : ℝ) / 2 -
        (preferredMidtime (mkInstance as) (tM u) : ℝ)|) +
      |s tR + (taskLength (mkInstance as) tR : ℝ) / 2 -
        (preferredMidtime (mkInstance as) tR : ℝ)| ≤ (targetCost as : ℝ)
    rw [hL0, hR0, zero_add, add_zero]
    have hmid_simp :
        (∑ u : Fin (2 * n + 1), |s (tM u) + (taskLength (mkInstance as) (tM u) : ℝ) / 2 -
          (preferredMidtime (mkInstance as) (tM u) : ℝ)|) =
        ∑ r : Fin (2 * n + 1), |startPos r + (midLength as (π r) : ℝ) / 2 - M| := by
      rw [← Equiv.sum_comp π (fun u : Fin (2 * n + 1) =>
        |s (tM u) + (taskLength (mkInstance as) (tM u) : ℝ) / 2 -
          (preferredMidtime (mkInstance as) (tM u) : ℝ)|)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mkInstance_taskLength_mid, mkInstance_pref_mid]
      have hne0 : (π r).1 + 1 ≠ 0 := by omega
      have hneR : (π r).1 + 1 ≠ 2 * n + 2 := by omega
      have hst : s (tM (π r)) = startPos r := by
        simp only [s, tM, hne0, hneR, ↓reduceDIte]; congr 1
        rw [show (⟨(π r).1 + 1 - 1, by omega⟩ : Fin (2 * n + 1)) = π r from Fin.ext (by simp),
          Equiv.symm_apply_apply]
      rw [hst]
    rw [hmid_simp, sum_fin_two_mul_add_one]
    have hcen0 : |startPos ⟨n, by omega⟩ + (midLength as (π ⟨n, by omega⟩) : ℝ) / 2 - M| = 0 := by
      rw [hstart_n, hπ_n]; simp only [midLength, ↓reduceDIte, M, Nat.cast_add, Nat.cast_ofNat]
      rw [show ((S : ℝ) + 2) + (2 : ℝ) / 2 - ((S : ℝ) + 3) = 0 by ring, abs_zero]
    rw [hcen0, zero_add]
    have habs_pair (j : Fin n) :
        |startPos ⟨j.1, by omega⟩ + (midLength as (π ⟨j.1, by omega⟩) : ℝ) / 2 - M| +
          |startPos ⟨2 * n - j.1, by omega⟩ +
            (midLength as (π ⟨2 * n - j.1, by omega⟩) : ℝ) / 2 - M| =
        (startPos ⟨2 * n - j.1, by omega⟩ + (midLength as (π ⟨2 * n - j.1, by omega⟩) : ℝ) / 2) -
        (startPos ⟨j.1, by omega⟩ + (midLength as (π ⟨j.1, by omega⟩) : ℝ) / 2) := by
      have hlt_l := hstart_mono ⟨j.1, by omega⟩ ⟨n, by omega⟩ (show j.1 < n from j.2)
      have hgt_r := hstart_mono ⟨n, by omega⟩ ⟨2 * n - j.1, by omega⟩
        (show n < 2 * n - j.1 by omega)
      have hl1 : (0 : ℝ) ≤ midLength as (π ⟨j.1, by omega⟩) := Nat.cast_nonneg _
      have hl2 : (0 : ℝ) ≤ midLength as (π ⟨2 * n - j.1, by omega⟩) := Nat.cast_nonneg _
      have hleft_le :
          startPos ⟨j.1, by omega⟩ + (midLength as (π ⟨j.1, by omega⟩) : ℝ) / 2 ≤ M := by
        rw [hstart_n] at hlt_l; simp only [M, Nat.cast_add, Nat.cast_ofNat]; linarith
      have hright_ge : M ≤ startPos ⟨2 * n - j.1, by omega⟩ +
          (midLength as (π ⟨2 * n - j.1, by omega⟩) : ℝ) / 2 := by
        rw [hstart_n, hπ_n] at hgt_r
        simp only [midLength, ↓reduceDIte, Nat.cast_ofNat] at hgt_r
        simp only [M, Nat.cast_add, Nat.cast_ofNat]; linarith
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
    simp_rw [habs_pair]
    rw [sum_opposite_midtime_diffs (fun r => (midLength as (π r) : ℝ)) startPos]
    have hgap0 :
        ∑ t : Fin (2 * n), (((min t.1 (2 * n - 1 - t.1) : ℕ) : ℝ) + 1) *
          (startPos ⟨t.1 + 1, by omega⟩ -
            (startPos ⟨t.1, by omega⟩ + (midLength as (π ⟨t.1, by omega⟩) : ℝ))) = 0 :=
      Finset.sum_eq_zero fun t _ => by rw [← hstart_step t, sub_self, mul_zero]
    rw [hgap0, add_zero]
    have hwt_eq : ∑ r : Fin (2 * n + 1), posWeight n r * (midLength as (π r) : ℝ) =
        ∑ u : Fin (2 * n + 1), rankWeight n u * (midLength as u : ℝ) := by
      rw [← Equiv.sum_comp π.symm (fun r => posWeight n r * (midLength as (π r) : ℝ))]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Equiv.apply_symm_apply]; congr 1
      change posWeight n (rankToPos n ((pairSwap b).symm u)) = rankWeight n u
      rw [posWeight_rankToPos]
      exact rankWeight_pairSwap b u
    rw [hwt_eq, rankWeight_midLength_eq_targetCost]

private theorem mkInstance_feasible_iff {as : List ℕ} (hne : as ≠ []) (hpos : ∀ a ∈ as, 0 < a) :
    TotalDiscrepancyFeasible (mkInstance as) ↔ Partition.PartitionFeasible as :=
  ⟨mkInstance_feasible_mp hne hpos, mkInstance_feasible_mpr⟩

/-! ### Section 2: Reusable ripple-carry addition statement and `ParamsMachine` -/

/-- One-label ripple-carry addition on `Bool` stacks, storing the carry bit in the label. -/
private def addStmt {K L : Type} (a b out : K) (c : Bool) (loop : Bool → L) (next : L) :
    TM2.Stmt (fun _ : K => Bool) L Bool :=
  .peek a (fun _ oa => oa.isSome) <| .branch id
    (.pop a (fun _ oa => oa.getD false) <| .branch id
      (.pop b (fun _ ob => ob.getD false) <| .branch id
        (.push out (fun _ => true ^^ true ^^ c) <|
          .goto fun _ => loop (SSVerify.carry true true c))
        (.push out (fun _ => true ^^ false ^^ c) <|
          .goto fun _ => loop (SSVerify.carry true false c)))
      (.pop b (fun _ ob => ob.getD false) <| .branch id
        (.push out (fun _ => false ^^ true ^^ c) <|
          .goto fun _ => loop (SSVerify.carry false true c))
        (.push out (fun _ => false ^^ false ^^ c) <|
          .goto fun _ => loop (SSVerify.carry false false c))))
    (.peek b (fun _ ob => ob.isSome) <| .branch id
      (.pop b (fun _ ob => ob.getD false) <| .branch id
        (.push out (fun _ => false ^^ true ^^ c) <|
          .goto fun _ => loop (SSVerify.carry false true c))
        (.push out (fun _ => false ^^ false ^^ c) <|
          .goto fun _ => loop (SSVerify.carry false false c)))
      (if c then .push out (fun _ => true) <| .goto fun _ => next else .goto fun _ => next))

private theorem addStmt_run {K L : Type} [DecidableEq K]
    {M : L → TM2.Stmt (fun _ : K => Bool) L Bool} {a b out : K} {loop : Bool → L} {next : L}
    (hp : ∀ c, M (loop c) = addStmt a b out c loop next)
    (hab : a ≠ b) (hao : a ≠ out) (hbo : b ≠ out) :
    ∀ (xs ys : List Bool) (c v : Bool) (S : K → List Bool),
      S a = xs → S b = ys →
      ∃ v' S', Run M (max xs.length ys.length + 1) ⟨some (loop c), v, S⟩ ⟨some next, v', S'⟩ ∧
        S' a = [] ∧ S' b = [] ∧ S' out = (SSVerify.addB c xs ys).reverse ++ S out ∧
        ∀ k, k ≠ a → k ≠ b → k ≠ out → S' k = S k := by
  intro xs
  induction xs with
  | nil =>
    intro ys
    induction ys with
    | nil =>
      intro c v S ha hb
      cases c with
      | false =>
        refine ⟨false, S, Run.single ?_, ha, hb, by simp [SSVerify.addB, SSVerify.incB],
          fun _ _ _ _ => rfl⟩
        simp [hp, addStmt, TM2.stepAux, ha, hb]
      | true =>
        refine ⟨false, update S out (true :: S out), Run.single ?_, by simp [hao, ha],
          by simp [hbo, hb], by simp [SSVerify.addB, SSVerify.incB], fun k _ _ hko => by simp [hko]⟩
        simp [hp, addStmt, TM2.stepAux, ha, hb]
    | cons y ys ih =>
      intro c v S ha hb
      let bit := false ^^ y ^^ c
      let c' := SSVerify.carry false y c
      let S₁ := update (update S b ys) out (bit :: S out)
      have h1 : Run M 1 ⟨some (loop c), v, S⟩ ⟨some (loop c'), y, S₁⟩ := by
        apply Run.single
        cases y <;> simp [hp, addStmt, TM2.stepAux, ha, hb, S₁, bit, c', hbo.symm]
      obtain ⟨v', S', h2, ha', hb', ho', hk'⟩ := ih c' y S₁ (by simp [S₁, hab, hao, ha])
        (by simp [S₁, hbo])
      refine ⟨v', S', (h1.trans h2).of_eq (by simp; omega), ha', hb', ?_, fun k hka hkb hko => ?_⟩
      · simpa [S₁, SSVerify.addB, bit, c', List.reverse_cons, List.append_assoc] using ho'
      · rw [hk' k hka hkb hko]; simp [S₁, hkb, hko]
  | cons x xs ih =>
    intro ys c v S ha hb
    cases ys with
    | nil =>
      let bit := x ^^ false ^^ c
      let c' := SSVerify.carry x false c
      let S₁ := update (update S a xs) out (bit :: S out)
      have h1 : Run M 1 ⟨some (loop c), v, S⟩ ⟨some (loop c'), false, S₁⟩ := by
        apply Run.single
        have hup : update (update S a xs) b [] = update S a xs := by
          rw [show ([] : List Bool) = update S a xs b by simp [hab.symm, hb],
            Function.update_eq_self]
        have hout : update S a xs out = S out := by simp [hao.symm]
        cases x <;> simp [hp, addStmt, TM2.stepAux, ha, hb, S₁, bit, c', hab.symm, hup, hout]
      obtain ⟨v', S', h2, ha', hb', ho', hk'⟩ := ih [] c' false S₁
        (by simp [S₁, hao]) (by simp [S₁, hab.symm, hbo, hb])
      refine ⟨v', S', (h1.trans h2).of_eq (by simp; omega), ha', hb', ?_, fun k hka hkb hko => ?_⟩
      · have hinc : SSVerify.addB c (x :: xs) [] = bit :: SSVerify.addB c' xs [] := by
          cases x <;> cases c <;> rfl
        simpa [S₁, hinc, List.reverse_cons, List.append_assoc] using ho'
      · rw [hk' k hka hkb hko]; simp [S₁, hka, hko]
    | cons y ys =>
      let bit := x ^^ y ^^ c
      let c' := SSVerify.carry x y c
      let S₁ := update (update (update S a xs) b ys) out (bit :: S out)
      have h1 : Run M 1 ⟨some (loop c), v, S⟩ ⟨some (loop c'), y, S₁⟩ := by
        apply Run.single
        cases x <;> cases y <;>
          simp [hp, addStmt, TM2.stepAux, ha, hb, S₁, bit, c', hab.symm, hao.symm, hbo.symm]
      obtain ⟨v', S', h2, ha', hb', ho', hk'⟩ := ih ys c' y S₁
        (by simp [S₁, hab, hao]) (by simp [S₁, hbo])
      refine ⟨v', S', (h1.trans h2).of_eq (by simp; omega), ha', hb', ?_, fun k hka hkb hko => ?_⟩
      · simpa [S₁, SSVerify.addB, bit, c', List.reverse_cons, List.append_assoc] using ho'
      · rw [hk' k hka hkb hko]; simp [S₁, hka, hkb, hko]

/-- Combined `addStmt` + `moveB` back into `dst` on arbitrary bit lists. -/
private theorem addTo_run {K L : Type} [DecidableEq K]
    {M : L → TM2.Stmt (fun _ : K => Bool) L Bool} {dst src res : K}
    {loop : Bool → L} {back next : L}
    (hp : ∀ c, M (loop c) = addStmt dst src res c loop back)
    (hb : M back = moveB res dst some id back next)
    (hds : dst ≠ src) (hdr : dst ≠ res) (hsr : src ≠ res)
    (xs ys : List Bool) (v : Bool) (S : K → List Bool)
    (hd : S dst = xs) (hs : S src = ys) (hr : S res = []) :
    ∃ v', Run M (max xs.length ys.length + (SSVerify.addB false xs ys).length + 2)
        ⟨some (loop false), v, S⟩
        ⟨some next, v', update (update S dst (SSVerify.addB false xs ys)) src []⟩ := by
  obtain ⟨v₁, S₁, h1, hd1, hs1, hr1, hk1⟩ := addStmt_run hp hds hdr hsr xs ys false v S hd hs
  rw [hr, List.append_nil] at hr1
  obtain ⟨v₂, S₂, h2, hr2, hd2, hk2⟩ := moveB_run hb hdr.symm (SSVerify.addB false xs ys).reverse
    (SSVerify.addB false xs ys).reverse [] v₁ S₁ (by simpa using hr1)
    (by simp [IsBitBlock]) (by simp [EndsBitBlock])
  have hS : S₂ = update (update S dst (SSVerify.addB false xs ys)) src [] := by
    funext k
    by_cases hks : k = src
    · rw [hks]; simp [hk2 src hsr hds.symm, hs1]
    · by_cases hkd : k = dst
      · subst hkd; simp [hds, hd2, hd1]
      · by_cases hkr : k = res
        · subst hkr; simp [hsr.symm, hdr.symm, hr2, hr]
        · simp [hks, hkd, hk2 k hkr hkd, hk1 k hkd hks hkr]
  rw [hS] at h2
  exact ⟨v₂, (h1.trans h2).of_eq (by simp; omega)⟩

/-- `copyB_run` specialized to pure `Bool` stacks with empty scratch and destination. -/
private theorem copyBool_run {K L : Type} [DecidableEq K]
    {M : L → TM2.Stmt (fun _ : K => Bool) L Bool} {src dst tmp : K} {l1 l2 next : L}
    (h1 : M l1 = moveB src tmp some id l1 l2) (h2 : M l2 = splitB tmp src dst some id id l2 next)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (xs : List Bool) (v : Bool) (S : K → List Bool)
    (hs : S src = xs) (hd : S dst = []) (ht : S tmp = []) :
    Run M (2 * xs.length + 2) ⟨some l1, v, S⟩ ⟨some next, false, update S dst xs⟩ := by
  obtain ⟨S', hr, hsrc, htmp, hdst, hk⟩ := copyB_run h1 h2 hsd hst hdt
    (ga := id) (gb := id) (gt := id) (fun _ => rfl) (fun _ => rfl)
    xs [] v S (by simpa using hs) (by simp [EndsBitBlock]) (by simp [ht, EndsBitBlock])
  have hS : S' = update S dst xs := by
    funext k
    by_cases hkd : k = dst
    · subst hkd; simp [hdst, hd]
    · by_cases hks : k = src
      · subst hks; simp [hsd, hsrc]
      · by_cases hkt : k = tmp
        · subst hkt; simp [hdt.symm, htmp]
        · simp [hkd, hk k hks hkd hkt]
  rwa [hS] at hr

private theorem eq_update2 {K V : Type} [DecidableEq K] {S S' : K → V} {a b : K} {va vb : V}
    (hab : a ≠ b) (ha : S' a = va) (hb : S' b = vb) (hk : ∀ k, k ≠ a → k ≠ b → S' k = S k) :
    S' = update (update S a va) b vb := by
  funext k
  by_cases hkb : k = b
  · subst hkb; simpa using hb
  · by_cases hka : k = a
    · subst hka; simp [hab, ha]
    · simp [hka, hkb, hk k hka hkb]

/-- `moveB_run` specialized to pure `Bool` stacks. -/
private theorem moveBool_run {K L : Type} [DecidableEq K]
    {M : L → TM2.Stmt (fun _ : K => Bool) L Bool} {a b : K} {self next : L}
    (hp : M self = moveB a b some id self next) (hab : a ≠ b)
    (xs : List Bool) (v : Bool) (S : K → List Bool) (ha : S a = xs) :
    ∃ v', Run M (xs.length + 1) ⟨some self, v, S⟩
      ⟨some next, v', update (update S a []) b (xs.reverse ++ S b)⟩ := by
  obtain ⟨v', S', hr, ha', hb', hk⟩ := moveB_run hp hab xs xs [] v S (by simpa using ha)
    (by simp [IsBitBlock]) (by simp [EndsBitBlock])
  rw [eq_update2 hab ha' (by simpa using hb') hk] at hr; exact ⟨v', hr⟩

/-- `emitFrame_run` specialized to pure `Bool` stacks. -/
private theorem emitFrameBool_run {K L : Type} [DecidableEq K]
    {M : L → TM2.Stmt (fun _ : K => Bool) L Bool} {a b : K} {self next : L}
    (hp : M self = emitFrame a b some id self next) (hab : a ≠ b)
    (xs : List Bool) (v : Bool) (S : K → List Bool) (ha : S a = xs) :
    Run M (xs.length + 1) ⟨some self, v, S⟩
      ⟨some next, false, update (update S a []) b ((delimit xs).reverse ++ S b)⟩ := by
  obtain ⟨S', hr, ha', hb', hk⟩ := emitFrame_run hp hab id (fun _ => rfl) xs [] v S
    (by simp [EndsBitBlock]) (by simpa using ha)
  rwa [eq_update2 hab ha' (by simpa using hb') hk] at hr

/-- `FramedCNF.Block.run_delimit` specialized to pure `Bool` stacks. -/
private theorem readBlockBool_run {K L : Type} [DecidableEq K]
    {M : L → TM2.Stmt (fun _ : K => Bool) L Bool} {a b : K} {self good bad : L}
    (hp : M self = FramedCNF.Block.read a b some id self good bad) (hab : a ≠ b)
    (p rest : List Bool) (v : Bool) (S : K → List Bool) (ha : S a = delimit p ++ rest) :
    Run M (p.length + 1) ⟨some self, v, S⟩
      ⟨some good, false, update (update S a rest) b (p.reverse ++ S b)⟩ := by
  obtain ⟨S', hr, ha', hb', hk⟩ := FramedCNF.Block.run_delimit hp hab id (fun _ => rfl) p rest v S
    (by simpa using ha)
  rwa [eq_update2 hab ha' (by simpa using hb') hk] at hr

/-- `FramedCNF.Block.read` on a truncated frame preserves all stacks outside `a` and `b`. -/
private theorem readBlock_none_frame {K L : Type} [DecidableEq K]
    {M : L → TM2.Stmt (fun _ : K => Bool) L Bool} {a b : K} {self good bad : L}
    (hM : M self = FramedCNF.Block.read a b some id self good bad) (hab : a ≠ b) :
    ∀ (input : List Bool) (v : Bool) (S : K → List Bool),
      S a = input → undelimit input = none →
      ∃ v' S', RunLe M (input.length + 1) ⟨some self, v, S⟩ ⟨some bad, v', S'⟩ ∧
        ∀ k, k ≠ a → k ≠ b → S' k = S k
  | [], v, S, hS, _ => by
    refine ⟨false, S, ⟨1, by simp, Run.single ?_⟩, fun _ _ _ => rfl⟩
    simp [hM, FramedCNF.Block.read, TM2.stepAux, isBit, bitOf, hS]
  | false :: _, _, _, _, hn => by simp [undelimit] at hn
  | [true], v, S, hS, _ => by
    refine ⟨false, update S a [], ⟨1, by simp, Run.single ?_⟩, fun k hka _ => by simp [hka]⟩
    simp [hM, FramedCNF.Block.read, TM2.stepAux, isBit, bitOf, hS]
  | true :: d :: input, v, S, hS, hn => by
    let S₁ := update (update S a input) b (d :: S b)
    have h1 : Run M 1 ⟨some self, v, S⟩ ⟨some self, d, S₁⟩ := by
      apply Run.single
      simp [hM, FramedCNF.Block.read, TM2.stepAux, isBit, bitOf, hS, S₁, hab.symm]
    have hn' : undelimit input = none := by simpa [undelimit] using hn
    obtain ⟨v', S', hr, hk⟩ := readBlock_none_frame hM hab input d S₁
      (by simp [S₁, hab]) hn'
    refine ⟨v', S', ((h1.le le_rfl).trans hr).mono (by simp; omega), fun k hka hkb => ?_⟩
    rw [hk k hka hkb]
    simp [S₁, hka, hkb]

private theorem length_addB_max : ∀ (c : Bool) (xs ys : List Bool),
    (SSVerify.addB c xs ys).length ≤ max xs.length ys.length + 1
  | c, xs, [] => by
    have := SSVerify.length_incB c xs
    simp only [SSVerify.addB, List.length_nil]
    omega
  | c, xs, y :: ys => by
    have ih := length_addB_max (SSVerify.carry (xs.headD false) y c) xs.tail ys
    simp only [SSVerify.addB, List.length_cons]
    have ht : xs.tail.length ≤ xs.length - 1 := by cases xs <;> simp
    omega

/-! #### Machine 1: `ParamsMachine` -/

namespace ParamsMachine

private inductive K
  | inp | acc | sum | cost | cs | cur | a | b | res | tmp | out
  deriving DecidableEq

private noncomputable instance instFintypeK : Fintype K :=
  Fintype.ofList [.inp, .acc, .sum, .cost, .cs, .cur, .a, .b, .res, .tmp, .out]
    (fun k => by cases k <;> decide)

private inductive Lab
  | init
  | loop | readA | revCur
  | cost1Cp1 | cost1Cp2 | cost1Add (c : Bool) | cost1Back
  | c1Cp1 | c1Cp2 | c1Emit | c1Cp3 | c1Cp4 | c1AddS (c : Bool) | c1BackS
  | c2AddAcc (c : Bool) | c2BackAcc
  | c2Cp1 | c2Cp2 | c2Emit | c2Cp3 | c2Cp4 | c2AddS (c : Bool) | c2BackS
  | cost2Cp1 | cost2Cp2 | cost2Add (c : Bool) | cost2Back
  | cost2Two | cost2Add2 (c : Bool) | cost2Back2
  | incOne | incAdd (c : Bool) | incBack
  | finCp1 | finCp2 | finThree | finAddM (c : Bool) | finBackM
  | finCp3 | finCp4 | finAdd2S (c : Bool) | finBack2S
  | finFive | finAddMR (c : Bool) | finBackMR
  | finEmitM | finEmitMR | finEmitK | finRevCs1 | finRevCs2 | finOut
  | done
  deriving DecidableEq

private noncomputable instance instFintypeLab : Fintype Lab :=
  Fintype.ofList [.init, .loop, .readA, .revCur, .cost1Cp1, .cost1Cp2, .cost1Add false,
    .cost1Add true, .cost1Back, .c1Cp1, .c1Cp2, .c1Emit, .c1Cp3, .c1Cp4, .c1AddS false,
    .c1AddS true, .c1BackS, .c2AddAcc false, .c2AddAcc true, .c2BackAcc, .c2Cp1, .c2Cp2,
    .c2Emit, .c2Cp3, .c2Cp4, .c2AddS false, .c2AddS true, .c2BackS, .cost2Cp1, .cost2Cp2,
    .cost2Add false, .cost2Add true, .cost2Back, .cost2Two, .cost2Add2 false, .cost2Add2 true,
    .cost2Back2, .incOne, .incAdd false, .incAdd true, .incBack, .finCp1, .finCp2, .finThree,
    .finAddM false, .finAddM true, .finBackM, .finCp3, .finCp4, .finAdd2S false, .finAdd2S true,
    .finBack2S, .finFive, .finAddMR false, .finAddMR true, .finBackMR, .finEmitM, .finEmitMR,
    .finEmitK, .finRevCs1, .finRevCs2, .finOut, .done]
    (fun l => by cases l with
      | cost1Add c | c1AddS c | c2AddAcc c | c2AddS c | cost2Add c | cost2Add2 c | incAdd c
      | finAddM c | finAdd2S c | finAddMR c => cases c <;> decide
      | _ => decide)

private def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .init => emitR .acc (encodeNat 2) .loop
  | .loop => .peek .inp (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .readA) (.goto fun _ => .finCp1)
  | .readA => FramedCNF.Block.read .inp .tmp some id .readA .revCur .done
  | .revCur => moveB .tmp .cur some id .revCur .cost1Cp1
  | .cost1Cp1 => moveB .sum .tmp some id .cost1Cp1 .cost1Cp2
  | .cost1Cp2 => splitB .tmp .sum .b some id id .cost1Cp2 (.cost1Add false)
  | .cost1Add c => addStmt .cost .b .res c .cost1Add .cost1Back
  | .cost1Back => moveB .res .cost some id .cost1Back .c1Cp1
  | .c1Cp1 => moveB .acc .tmp some id .c1Cp1 .c1Cp2
  | .c1Cp2 => splitB .tmp .acc .a some id id .c1Cp2 .c1Emit
  | .c1Emit => emitFrame .a .cs some id .c1Emit .c1Cp3
  | .c1Cp3 => moveB .acc .tmp some id .c1Cp3 .c1Cp4
  | .c1Cp4 => splitB .tmp .acc .b some id id .c1Cp4 (.c1AddS false)
  | .c1AddS c => addStmt .sum .b .res c .c1AddS .c1BackS
  | .c1BackS => moveB .res .sum some id .c1BackS (.c2AddAcc false)
  | .c2AddAcc c => addStmt .acc .cur .res c .c2AddAcc .c2BackAcc
  | .c2BackAcc => moveB .res .acc some id .c2BackAcc .c2Cp1
  | .c2Cp1 => moveB .acc .tmp some id .c2Cp1 .c2Cp2
  | .c2Cp2 => splitB .tmp .acc .a some id id .c2Cp2 .c2Emit
  | .c2Emit => emitFrame .a .cs some id .c2Emit .c2Cp3
  | .c2Cp3 => moveB .acc .tmp some id .c2Cp3 .c2Cp4
  | .c2Cp4 => splitB .tmp .acc .b some id id .c2Cp4 (.c2AddS false)
  | .c2AddS c => addStmt .sum .b .res c .c2AddS .c2BackS
  | .c2BackS => moveB .res .sum some id .c2BackS .cost2Cp1
  | .cost2Cp1 => moveB .sum .tmp some id .cost2Cp1 .cost2Cp2
  | .cost2Cp2 => splitB .tmp .sum .b some id id .cost2Cp2 (.cost2Add false)
  | .cost2Add c => addStmt .cost .b .res c .cost2Add .cost2Back
  | .cost2Back => moveB .res .cost some id .cost2Back .cost2Two
  | .cost2Two => emitR .b (encodeNat 2) (.cost2Add2 false)
  | .cost2Add2 c => addStmt .cost .b .res c .cost2Add2 .cost2Back2
  | .cost2Back2 => moveB .res .cost some id .cost2Back2 .incOne
  | .incOne => emitR .b (encodeNat 1) (.incAdd false)
  | .incAdd c => addStmt .acc .b .res c .incAdd .incBack
  | .incBack => moveB .res .acc some id .incBack .loop
  | .finCp1 => moveB .sum .tmp some id .finCp1 .finCp2
  | .finCp2 => splitB .tmp .sum .a some id id .finCp2 .finThree
  | .finThree => emitR .b (encodeNat 3) (.finAddM false)
  | .finAddM c => addStmt .a .b .res c .finAddM .finBackM
  | .finBackM => moveB .res .a some id .finBackM .finCp3
  | .finCp3 => moveB .sum .tmp some id .finCp3 .finCp4
  | .finCp4 => splitB .tmp .sum .b some id id .finCp4 (.finAdd2S false)
  | .finAdd2S c => addStmt .sum .b .res c .finAdd2S .finBack2S
  | .finBack2S => moveB .res .sum some id .finBack2S .finFive
  | .finFive => emitR .b (encodeNat 5) (.finAddMR false)
  | .finAddMR c => addStmt .sum .b .res c .finAddMR .finBackMR
  | .finBackMR => moveB .res .sum some id .finBackMR .finEmitM
  | .finEmitM => emitFrame .a .res some id .finEmitM .finEmitMR
  | .finEmitMR => emitFrame .sum .res some id .finEmitMR .finEmitK
  | .finEmitK => emitFrame .cost .res some id .finEmitK .finRevCs1
  | .finRevCs1 => moveB .cs .tmp some id .finRevCs1 .finRevCs2
  | .finRevCs2 => moveB .tmp .res some id .finRevCs2 .finOut
  | .finOut => moveB .res .out some id .finOut .done
  | .done => .halt

private def st (inp acc sum cost cs : List Bool) : K → List Bool
  | .inp => inp | .acc => acc | .sum => sum | .cost => cost | .cs => cs
  | _ => []

private abbrev add0 (x y : List Bool) : List Bool := SSVerify.addB false x y

private def evalBits (u s k csRev : List Bool) : List (List Bool) → List Bool
  | [] =>
    let m := add0 s (encodeNat 3)
    let mr := add0 (add0 s s) (encodeNat 5)
    delimit m ++ delimit mr ++ delimit k ++ csRev.reverse
  | a :: ps =>
    let k1 := add0 k s
    let s1 := add0 s u
    let u2 := add0 u a
    let s2 := add0 s1 u2
    let k2 := add0 k1 s2
    let k3 := add0 k2 (encodeNat 2)
    let u3 := add0 u2 (encodeNat 1)
    evalBits u3 s2 k3 ((delimit u2).reverse ++ (delimit u).reverse ++ csRev) ps

private def spec (x : List Bool) : List Bool :=
  match undelimitBlocks x with
  | some ps => evalBits (encodeNat 2) [] [] [] ps
  | none => []

private theorem evalBits_encodeNat (u s k : ℕ) (csRev : List Bool) (as : List ℕ) :
    evalBits (encodeNat u) (encodeNat s) (encodeNat k) csRev (as.map encodeNat) =
      let p := paramsAux u s k as
      delimit (encodeNat (p.2.1 + 3)) ++ delimit (encodeNat (2 * p.2.1 + 5)) ++
        delimit (encodeNat p.2.2) ++
        (csRev.reverse ++ (halfLengthsAux u as).flatMap fun c => delimit (encodeNat c)) := by
  induction as generalizing u s k csRev with
  | nil =>
    simp only [List.map_nil, evalBits, add0, SSVerify.addB_encodeNat, Bool.toNat_false,
      Nat.add_zero, paramsAux, halfLengthsAux, List.flatMap_nil, List.append_nil]
    have h2 : s + s = 2 * s := by omega
    rw [h2]
  | cons a as ih =>
    simp only [List.map_cons, evalBits, add0, SSVerify.addB_encodeNat, Bool.toNat_false,
      Nat.add_zero]
    rw [ih (u + a + 1) (s + u + (u + a)) (k + s + (s + u + (u + a)) + 2)]
    simp only [paramsAux, halfLengthsAux, List.flatMap_cons, List.reverse_append,
      List.reverse_reverse, List.append_assoc]

private def stCur (inp acc sum cost cs cur : List Bool) : K → List Bool
  | .inp => inp | .acc => acc | .sum => sum | .cost => cost | .cs => cs | .cur => cur
  | _ => []

private theorem round_run_1 (a rest u s k cs : List Bool) (v : Bool) :
    let k1 := add0 k s
    let s1 := add0 s u
    ∃ v', RunLe prog (20 * (a.length + u.length + s.length + k.length + 5))
      ⟨some .loop, v, st (delimit a ++ rest) u s k cs⟩
      ⟨some (.c2AddAcc false), v', stCur rest u s1 k1 ((delimit u).reverse ++ cs) a⟩ := by
  intro k1 s1
  let S0 := st (delimit a ++ rest) u s k cs
  have hL : Run prog 1 ⟨some .loop, v, S0⟩ ⟨some .readA, true, S0⟩ := by
    apply Run.single; cases a <;> simp [prog, TM2.stepAux, S0, st, delimit]
  have h1 := readBlockBool_run (M := prog) (a := K.inp) (b := K.tmp) (self := Lab.readA)
    (good := .revCur) (bad := .done) rfl (by decide) a rest true S0 rfl
  let S1 := update (update S0 .inp rest) .tmp (a.reverse ++ S0 .tmp)
  obtain ⟨v2, h2⟩ := moveBool_run (M := prog) (a := K.tmp) (b := K.cur) (self := Lab.revCur)
    (next := .cost1Cp1) rfl (by decide) a.reverse false S1 (by simp [S1, S0, st])
  let S2 := update (update S1 .tmp []) .cur (a.reverse.reverse ++ S1 .cur)
  have h3 := copyBool_run (M := prog) (src := K.sum) (dst := K.b) (tmp := K.tmp)
    (l1 := Lab.cost1Cp1) (l2 := .cost1Cp2) (next := .cost1Add false)
    rfl rfl (by decide) (by decide) (by decide) s v2 S2
    (by simp [S2, S1, S0, st]) (by simp [S2, S1, S0, st]) (by simp [S2])
  let S3 := update S2 .b s
  obtain ⟨v4, h4⟩ := addTo_run (M := prog) (dst := K.cost) (src := K.b) (res := K.res)
    (loop := Lab.cost1Add) (back := .cost1Back) (next := .c1Cp1)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide) k s false S3
    (by simp [S3, S2, S1, S0, st]) (by simp [S3]) (by simp [S3, S2, S1, S0, st])
  let S4 := update (update S3 .cost k1) .b []
  have h5 := copyBool_run (M := prog) (src := K.acc) (dst := K.a) (tmp := K.tmp)
    (l1 := Lab.c1Cp1) (l2 := .c1Cp2) (next := .c1Emit)
    rfl rfl (by decide) (by decide) (by decide) u v4 S4
    (by simp [S4, S3, S2, S1, S0, st]) (by simp [S4, S3, S2, S1, S0, st]) (by simp [S4, S3, S2])
  let S5 := update S4 .a u
  have h6 := emitFrameBool_run (M := prog) (a := K.a) (b := K.cs) (self := Lab.c1Emit)
    (next := .c1Cp3) rfl (by decide) u false S5 (by simp [S5])
  let S6 := update (update S5 .a []) .cs ((delimit u).reverse ++ S5 .cs)
  have h7 := copyBool_run (M := prog) (src := K.acc) (dst := K.b) (tmp := K.tmp)
    (l1 := Lab.c1Cp3) (l2 := .c1Cp4) (next := .c1AddS false)
    rfl rfl (by decide) (by decide) (by decide) u false S6
    (by simp [S6, S5, S4, S3, S2, S1, S0, st]) (by simp [S6, S5, S4]) (by simp [S6, S5, S4, S3, S2])
  let S7 := update S6 .b u
  obtain ⟨v8, h8⟩ := addTo_run (M := prog) (dst := K.sum) (src := K.b) (res := K.res)
    (loop := Lab.c1AddS) (back := .c1BackS) (next := .c2AddAcc false)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide) s u false S7
    (by simp [S7, S6, S5, S4, S3, S2, S1, S0, st]) (by simp [S7])
    (by simp [S7, S6, S5, S4, S3, S2, S1, S0, st])
  have hS8 : update (update S7 .sum s1) .b [] =
      stCur rest u s1 k1 ((delimit u).reverse ++ cs) a := by
    funext x; cases x <;> simp [S7, S6, S5, S4, S3, S2, S1, S0, st, stCur]
  rw [hS8] at h8
  have hrun := (((((((hL.trans h1).trans h2).trans h3).trans h4).trans h5).trans
    h6).trans h7).trans h8
  have hls1 : s1.length ≤ max s.length u.length + 1 := length_addB_max false s u
  have hlk1 : k1.length ≤ max k.length s.length + 1 := length_addB_max false k s
  refine ⟨v8, hrun.le ?_⟩
  simp only [List.length_reverse]
  dsimp only [add0, k1, s1] at *
  omega

private theorem round_run_2 (a rest u s1 k1 cs1 : List Bool) (v : Bool) :
    let u2 := add0 u a
    let s2 := add0 s1 u2
    let k2 := add0 k1 s2
    let k3 := add0 k2 (encodeNat 2)
    let u3 := add0 u2 (encodeNat 1)
    ∃ v', RunLe prog (20 * (a.length + u.length + s1.length + k1.length + 5))
      ⟨some (.c2AddAcc false), v, stCur rest u s1 k1 cs1 a⟩
      ⟨some .loop, v', st rest u3 s2 k3 ((delimit u2).reverse ++ cs1)⟩ := by
  intro u2 s2 k2 k3 u3
  let S8 := stCur rest u s1 k1 cs1 a
  obtain ⟨v9, h9⟩ := addTo_run (M := prog) (dst := K.acc) (src := K.cur) (res := K.res)
    (loop := Lab.c2AddAcc) (back := .c2BackAcc) (next := .c2Cp1)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide) u a v S8 rfl rfl rfl
  let S9 := update (update S8 .acc u2) .cur []
  have h10 := copyBool_run (M := prog) (src := K.acc) (dst := K.a) (tmp := K.tmp)
    (l1 := Lab.c2Cp1) (l2 := .c2Cp2) (next := .c2Emit)
    rfl rfl (by decide) (by decide) (by decide) u2 v9 S9
    (by simp [S9]) (by simp [S9, S8, stCur]) (by simp [S9, S8, stCur])
  let S10 := update S9 .a u2
  have h11 := emitFrameBool_run (M := prog) (a := K.a) (b := K.cs) (self := Lab.c2Emit)
    (next := .c2Cp3) rfl (by decide) u2 false S10 (by simp [S10])
  let S11 := update (update S10 .a []) .cs ((delimit u2).reverse ++ S10 .cs)
  have h12 := copyBool_run (M := prog) (src := K.acc) (dst := K.b) (tmp := K.tmp)
    (l1 := Lab.c2Cp3) (l2 := .c2Cp4) (next := .c2AddS false)
    rfl rfl (by decide) (by decide) (by decide) u2 false S11
    (by simp [S11, S10, S9]) (by simp [S11, S10, S9, S8, stCur]) (by simp [S11, S10, S9, S8, stCur])
  let S12 := update S11 .b u2
  obtain ⟨v13, h13⟩ := addTo_run (M := prog) (dst := K.sum) (src := K.b) (res := K.res)
    (loop := Lab.c2AddS) (back := .c2BackS) (next := .cost2Cp1)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide) s1 u2 false S12
    (by simp [S12, S11, S10, S9, S8, stCur]) (by simp [S12])
    (by simp [S12, S11, S10, S9, S8, stCur])
  let S13 := update (update S12 .sum s2) .b []
  have h14 := copyBool_run (M := prog) (src := K.sum) (dst := K.b) (tmp := K.tmp)
    (l1 := Lab.cost2Cp1) (l2 := .cost2Cp2) (next := .cost2Add false)
    rfl rfl (by decide) (by decide) (by decide) s2 v13 S13
    (by simp [S13]) (by simp [S13]) (by simp [S13, S12, S11, S10, S9, S8, stCur])
  let S14 := update S13 .b s2
  obtain ⟨v15, h15⟩ := addTo_run (M := prog) (dst := K.cost) (src := K.b) (res := K.res)
    (loop := Lab.cost2Add) (back := .cost2Back) (next := .cost2Two)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide) k1 s2 false S14
    (by simp [S14, S13, S12, S11, S10, S9, S8, stCur]) (by simp [S14])
    (by simp [S14, S13, S12, S11, S10, S9, S8, stCur])
  let S15 := update (update S14 .cost k2) .b []
  have h16 := emitR_run (M := prog) (self := Lab.cost2Two) (next := .cost2Add2 false)
    (k := K.b) (ys := encodeNat 2) rfl v15 S15
  let S16 := update S15 .b (encodeNat 2 ++ S15 .b)
  obtain ⟨v17, h17⟩ := addTo_run (M := prog) (dst := K.cost) (src := K.b) (res := K.res)
    (loop := Lab.cost2Add2) (back := .cost2Back2) (next := .incOne)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide) k2 (encodeNat 2) v15 S16
    (by simp [S16, S15]) (by simp [S16, S15])
    (by simp [S16, S15, S14, S13, S12, S11, S10, S9, S8, stCur])
  let S17 := update (update S16 .cost k3) .b []
  have h18 := emitR_run (M := prog) (self := Lab.incOne) (next := .incAdd false)
    (k := K.b) (ys := encodeNat 1) rfl v17 S17
  let S18 := update S17 .b (encodeNat 1 ++ S17 .b)
  obtain ⟨v19, h19⟩ := addTo_run (M := prog) (dst := K.acc) (src := K.b) (res := K.res)
    (loop := Lab.incAdd) (back := .incBack) (next := .loop)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide) u2 (encodeNat 1) v17 S18
    (by simp [S18, S17, S16, S15, S14, S13, S12, S11, S10, S9]) (by simp [S18, S17])
    (by simp [S18, S17, S16, S15, S14, S13, S12, S11, S10, S9, S8, stCur])
  have hS19 : update (update S18 .acc u3) .b [] =
      st rest u3 s2 k3 ((delimit u2).reverse ++ cs1) := by
    funext x; cases x <;> simp [S18, S17, S16, S15, S14, S13, S12, S11, S10, S9, S8, st, stCur]
  rw [hS19] at h19
  have hrun := (((((((((h9.trans h10).trans h11).trans h12).trans h13).trans h14).trans h15).trans
    h16).trans h17).trans h18).trans h19
  have hlu2 : u2.length ≤ max u.length a.length + 1 := length_addB_max false u a
  have hls2 : s2.length ≤ max s1.length u2.length + 1 := length_addB_max false s1 u2
  have hlk2 : k2.length ≤ max k1.length s2.length + 1 := length_addB_max false k1 s2
  have hlk3 : k3.length ≤ max k2.length (encodeNat 2).length + 1 :=
    length_addB_max false k2 (encodeNat 2)
  have hlu3 : u3.length ≤ max u2.length (encodeNat 1).length + 1 :=
    length_addB_max false u2 (encodeNat 1)
  have hl1 : (encodeNat 1).length = 1 := rfl
  have hl2 : (encodeNat 2).length = 2 := rfl
  refine ⟨v19, hrun.le ?_⟩
  dsimp only [add0, u2, s2, k2, k3, u3] at *
  omega

private theorem round_run (a rest u s k cs : List Bool) (v : Bool) :
    let k1 := add0 k s
    let s1 := add0 s u
    let u2 := add0 u a
    let s2 := add0 s1 u2
    let k2 := add0 k1 s2
    let k3 := add0 k2 (encodeNat 2)
    let u3 := add0 u2 (encodeNat 1)
    ∃ v', RunLe prog (60 * (a.length + u.length + s.length + k.length + 10))
      ⟨some .loop, v, st (delimit a ++ rest) u s k cs⟩
      ⟨some .loop, v', st rest u3 s2 k3 ((delimit u2).reverse ++ (delimit u).reverse ++ cs)⟩ := by
  intro k1 s1 u2 s2 k2 k3 u3
  obtain ⟨v1, h1⟩ := round_run_1 a rest u s k cs v
  obtain ⟨v2, h2⟩ := round_run_2 a rest u s1 k1 ((delimit u).reverse ++ cs) v1
  have hls1 : s1.length ≤ max s.length u.length + 1 := length_addB_max false s u
  have hlk1 : k1.length ≤ max k.length s.length + 1 := length_addB_max false k s
  refine ⟨v2, ?_⟩
  simpa only [List.append_assoc] using (h1.trans h2).mono (by omega)

private theorem finish_run (u s k cs : List Bool) (v : Bool) :
    ∃ v' S, RunLe prog (25 * (s.length + k.length + cs.length + 10))
      ⟨some .loop, v, st [] u s k cs⟩ ⟨some .done, v', S⟩ ∧
      S .out = evalBits u s k cs [] := by
  let S0 := st [] u s k cs
  have hL : Run prog 1 ⟨some .loop, v, S0⟩ ⟨some .finCp1, false, S0⟩ :=
    Run.single (by simp [prog, TM2.stepAux, S0, st])
  have h1 := copyBool_run (M := prog) (src := K.sum) (dst := K.a) (tmp := K.tmp)
    (l1 := Lab.finCp1) (l2 := .finCp2) (next := .finThree)
    rfl rfl (by decide) (by decide) (by decide) s false S0 rfl rfl rfl
  let S1 := update S0 .a s
  have h2 := emitR_run (M := prog) (self := Lab.finThree) (next := .finAddM false)
    (k := K.b) (ys := encodeNat 3) rfl false S1
  let S2 := update S1 .b (encodeNat 3 ++ S1 .b)
  obtain ⟨v3, h3⟩ := addTo_run (M := prog) (dst := K.a) (src := K.b) (res := K.res)
    (loop := Lab.finAddM) (back := .finBackM) (next := .finCp3)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide) s (encodeNat 3) false S2
    (by simp [S2, S1]) (by simp [S2, S1, S0, st]) (by simp [S2, S1, S0, st])
  let S3 := update (update S2 .a (add0 s (encodeNat 3))) .b []
  have h4 := copyBool_run (M := prog) (src := K.sum) (dst := K.b) (tmp := K.tmp)
    (l1 := Lab.finCp3) (l2 := .finCp4) (next := .finAdd2S false)
    rfl rfl (by decide) (by decide) (by decide) s v3 S3
    (by simp [S3, S2, S1, S0, st]) (by simp [S3]) (by simp [S3, S2, S1, S0, st])
  let S4 := update S3 .b s
  obtain ⟨v5, h5⟩ := addTo_run (M := prog) (dst := K.sum) (src := K.b) (res := K.res)
    (loop := Lab.finAdd2S) (back := .finBack2S) (next := .finFive)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide) s s false S4
    (by simp [S4, S3, S2, S1, S0, st]) (by simp [S4]) (by simp [S4, S3, S2, S1, S0, st])
  let S5 := update (update S4 .sum (add0 s s)) .b []
  have h6 := emitR_run (M := prog) (self := Lab.finFive) (next := .finAddMR false)
    (k := K.b) (ys := encodeNat 5) rfl v5 S5
  let S6 := update S5 .b (encodeNat 5 ++ S5 .b)
  obtain ⟨v7, h7⟩ := addTo_run (M := prog) (dst := K.sum) (src := K.b) (res := K.res)
    (loop := Lab.finAddMR) (back := .finBackMR) (next := .finEmitM)
    (fun _ => rfl) rfl (by decide) (by decide) (by decide) (add0 s s) (encodeNat 5) v5 S6
    (by simp [S6, S5]) (by simp [S6, S5]) (by simp [S6, S5, S4, S3, S2, S1, S0, st])
  let S7 := update (update S6 .sum (add0 (add0 s s) (encodeNat 5))) .b []
  have h8 := emitFrameBool_run (M := prog) (a := K.a) (b := K.res) (self := Lab.finEmitM)
    (next := .finEmitMR) rfl (by decide) (add0 s (encodeNat 3)) v7 S7
    (by simp [S7, S6, S5, S4, S3])
  let S8 := update (update S7 .a []) .res ((delimit (add0 s (encodeNat 3))).reverse ++ S7 .res)
  have h9 := emitFrameBool_run (M := prog) (a := K.sum) (b := K.res) (self := Lab.finEmitMR)
    (next := .finEmitK) rfl (by decide) (add0 (add0 s s) (encodeNat 5)) false S8
    (by simp [S8, S7])
  let S9 := update (update S8 .sum []) .res
    ((delimit (add0 (add0 s s) (encodeNat 5))).reverse ++ S8 .res)
  have h10 := emitFrameBool_run (M := prog) (a := K.cost) (b := K.res) (self := Lab.finEmitK)
    (next := .finRevCs1) rfl (by decide) k false S9
    (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, S0, st])
  let S10 := update (update S9 .cost []) .res ((delimit k).reverse ++ S9 .res)
  obtain ⟨v11, h11⟩ := moveBool_run (M := prog) (a := K.cs) (b := K.tmp) (self := Lab.finRevCs1)
    (next := .finRevCs2) rfl (by decide) cs false S10
    (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, S0, st])
  let S11 := update (update S10 .cs []) .tmp (cs.reverse ++ S10 .tmp)
  obtain ⟨v12, h12⟩ := moveBool_run (M := prog) (a := K.tmp) (b := K.res) (self := Lab.finRevCs2)
    (next := .finOut) rfl (by decide) cs.reverse v11 S11
    (by simp [S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, S0, st])
  let S12 := update (update S11 .tmp []) .res (cs.reverse.reverse ++ S11 .res)
  have h12r : S12 .res = (evalBits u s k cs []).reverse := by
    simp [S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, S0, st, evalBits,
      List.reverse_append, List.append_assoc]
  obtain ⟨v13, h13⟩ := moveBool_run (M := prog) (a := K.res) (b := K.out) (self := Lab.finOut)
    (next := .done) rfl (by decide) (evalBits u s k cs []).reverse v12 S12 h12r
  have hrun := ((((((((((((hL.trans h1).trans h2).trans h3).trans h4).trans h5).trans
    h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12).trans h13
  have hm : (add0 s (encodeNat 3)).length ≤ max s.length (encodeNat 3).length + 1 :=
    length_addB_max false s (encodeNat 3)
  have h2s : (add0 s s).length ≤ max s.length s.length + 1 := length_addB_max false s s
  have hmr : (add0 (add0 s s) (encodeNat 5)).length ≤
      max (add0 s s).length (encodeNat 5).length + 1 :=
    length_addB_max false (add0 s s) (encodeNat 5)
  have h3l : (encodeNat 3).length = 2 := rfl
  have h5l : (encodeNat 5).length = 3 := rfl
  refine ⟨v13, _, hrun.le ?_, ?_⟩
  · simp only [evalBits, List.length_reverse, List.length_append, length_delimit] at *
    dsimp only [add0] at *
    omega
  · simp [S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, S0, st]

private theorem loop_run : ∀ (fuel : ℕ) (r u s k cs : List Bool) (N : ℕ) (v : Bool),
    r.length ≤ fuel →
    r.length ≤ N →
    u.length ≤ 4 * (N - r.length) + 2 →
    s.length ≤ 4 * (N - r.length) + 2 →
    k.length ≤ 4 * (N - r.length) + 2 →
    cs.length ≤ 18 * (N - r.length) * (N + 2) →
    ∃ v' S,
      RunLe prog (25 * (4 * N + 2 + (4 * N + 2) + 18 * N * (N + 2) + 10) +
          800 * r.length * (N + 5))
        ⟨some .loop, v, st r u s k cs⟩ ⟨some .done, v', S⟩ ∧
      S .out = ((undelimitBlocksAux fuel r).map (evalBits u s k cs)).getD [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro r u s k cs N v hrf hrN hu hs hk hcs
    have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr
    obtain ⟨v', S, hr', ho⟩ := finish_run u s k cs v
    refine ⟨v', S, hr'.mono ?_, ?_⟩
    · simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero] at hs hk hcs ⊢
      omega
    · simpa [undelimitBlocksAux] using ho
  | succ fuel ih =>
    intro r u s k cs N v hrf hrN hu hs hk hcs
    cases r with
    | nil =>
      obtain ⟨v', S, hr', ho⟩ := finish_run u s k cs v
      refine ⟨v', S, hr'.mono ?_, ?_⟩
      · simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero] at hs hk hcs ⊢
        omega
      · simpa [undelimitBlocksAux] using ho
    | cons b bs =>
      generalize hr : b :: bs = r at *
      have hL : Run prog 1 ⟨some .loop, v, st r u s k cs⟩ ⟨some .readA, true, st r u s k cs⟩ :=
        Run.single (by rw [← hr]; simp [prog, TM2.stepAux, st])
      have hAux : undelimitBlocksAux (fuel + 1) r =
          (undelimit r).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·) := by
        rw [← hr]; rfl
      cases hd : undelimit r with
      | none =>
        obtain ⟨v', S', hbad, hframe⟩ := readBlock_none_frame (M := prog)
          (a := K.inp) (b := K.tmp) (self := Lab.readA) (good := .revCur) (bad := .done)
          rfl (by decide) r true (st r u s k cs) rfl hd
        have hout : S' .out = [] := hframe .out (by decide) (by decide)
        refine ⟨v', S', ((hL.le le_rfl).trans hbad).mono ?_, ?_⟩
        · have hrpos : 1 ≤ r.length := by rw [← hr]; simp
          have hm : 800 * r.length * 1 ≤ 800 * r.length * (N + 5) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        · simp [hAux, hd, hout]
      | some pr =>
        obtain ⟨a, r'⟩ := pr
        have heq := (Cslib.CookLevin.undelimit_eq_some_iff r a r').mp hd
        have hlen : r.length = 2 * a.length + 1 + r'.length := by
          rw [heq, List.length_append, length_delimit]
        have hstep_r := round_run a r' u s k cs v
        rw [← heq] at hstep_r
        obtain ⟨v₁, h1⟩ := hstep_r
        let k1 := add0 k s
        let s1 := add0 s u
        let u2 := add0 u a
        let s2 := add0 s1 u2
        let k2 := add0 k1 s2
        let k3 := add0 k2 (encodeNat 2)
        let u3 := add0 u2 (encodeNat 1)
        have hlu2 : u2.length ≤ max u.length a.length + 1 := length_addB_max false u a
        have hls1 : s1.length ≤ max s.length u.length + 1 := length_addB_max false s u
        have hls2 : s2.length ≤ max s1.length u2.length + 1 := length_addB_max false s1 u2
        have hlk1 : k1.length ≤ max k.length s.length + 1 := length_addB_max false k s
        have hlk2 : k2.length ≤ max k1.length s2.length + 1 := length_addB_max false k1 s2
        have hlk3 : k3.length ≤ max k2.length (encodeNat 2).length + 1 :=
          length_addB_max false k2 (encodeNat 2)
        have hlu3 : u3.length ≤ max u2.length (encodeNat 1).length + 1 :=
          length_addB_max false u2 (encodeNat 1)
        have hl1 : (encodeNat 1).length = 1 := rfl
        have hl2 : (encodeNat 2).length = 2 := rfl
        have hdiff : N - r'.length = (N - r.length) + (2 * a.length + 1) := by omega
        have hu3_le : u3.length ≤ 4 * (N - r'.length) + 2 := by omega
        have hs2_le : s2.length ≤ 4 * (N - r'.length) + 2 := by omega
        have hk3_le : k3.length ≤ 4 * (N - r'.length) + 2 := by omega
        have hcs'_le : ((delimit u2).reverse ++ (delimit u).reverse ++ cs).length ≤
            18 * (N - r'.length) * (N + 2) := by
          simp only [List.length_append, List.length_reverse, length_delimit]
          have h1' : 2 * u2.length + 1 + (2 * u.length + 1) ≤ 18 * (N + 2) := by omega
          have h2' : 18 * (N - r.length) * (N + 2) + 18 * (N + 2) ≤
              18 * (N - r'.length) * (N + 2) := by
            have hstep : 18 * (N - r.length + 1) ≤ 18 * (N - r'.length) := by omega
            have hm := Nat.mul_le_mul_right (N + 2) hstep
            linarith
          omega
        obtain ⟨v₂, S₂, h2, ho⟩ := ih r' u3 s2 k3
          ((delimit u2).reverse ++ (delimit u).reverse ++ cs) N v₁
          (by omega) (by omega) hu3_le hs2_le hk3_le hcs'_le
        refine ⟨v₂, S₂, (h1.trans h2).mono ?_, ?_⟩
        · have hb1 : 60 * (a.length + u.length + s.length + k.length + 10) ≤ 800 * (N + 5) := by
            omega
          have hb2 : 800 * (N + 5) ≤ 800 * (2 * a.length + 1) * (N + 5) :=
            Nat.mul_le_mul_right (N + 5) (by omega)
          have hmul : 800 * r.length * (N + 5) =
              800 * (2 * a.length + 1) * (N + 5) + 800 * r'.length * (N + 5) := by
            rw [hlen]; ring
          omega
        · rw [ho, hAux, hd]
          cases h : undelimitBlocksAux fuel r' <;> simp [h, evalBits, u3, s2, k3, u2, s1, k2, k1]

private theorem run (x : List Bool) :
    ∃ v S, RunLe prog (1400 * (x.length + 5) ^ 2)
      ⟨some .init, false, update (fun _ => []) .inp x⟩ ⟨some .done, v, S⟩ ∧
      S .out = spec x := by
  have hinit : update (fun _ => []) K.inp x = st x [] [] [] [] := by
    funext k; cases k <;> rfl
  rw [hinit]
  have h0 := emitR_run (M := prog) (self := Lab.init) (next := .loop)
    (k := K.acc) (ys := encodeNat 2) rfl false (st x [] [] [] [])
  have hst : update (st x [] [] [] []) K.acc (encodeNat 2 ++ st x [] [] [] [] K.acc) =
      st x (encodeNat 2) [] [] [] := by
    funext k; cases k <;> simp [st]
  rw [hst] at h0
  obtain ⟨v', S, hr, ho⟩ := loop_run x.length x (encodeNat 2) [] [] [] x.length false
    le_rfl le_rfl (by change 2 ≤ _; omega) (by simp) (by simp) (by simp)
  refine ⟨v', S, ((h0.le le_rfl).trans hr).mono ?_, ?_⟩
  · have hsq : 1400 * (x.length + 5) ^ 2 =
        1400 * (x.length * x.length) + 14000 * x.length + 35000 := by ring
    have hL : 1 + (25 * (4 * x.length + 2 + (4 * x.length + 2) +
          18 * x.length * (x.length + 2) + 10) + 800 * x.length * (x.length + 5)) =
        1250 * (x.length * x.length) + 5100 * x.length + 351 := by ring
    rw [hsq, hL]; omega
  · rw [ho, spec, undelimitBlocks]
    cases undelimitBlocksAux x.length x <;> rfl

private noncomputable def comp : Host.Comp where
  K := K
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks := fun k => Finset.mem_toList.mpr (Finset.mem_univ k)

private theorem isPolyTime_spec : IsPolyTime spec :=
  Host.isPolyTime_reduction (c := comp) (cX := .inp) (cO := .out) (gX := id)
    (start := .init) (done := .done) (Equiv.refl Bool)
    spec (Polynomial.C 1400 * (Polynomial.X + 5) ^ 2) rfl fun x => by
      obtain ⟨v, S, hr, ho⟩ := run x
      refine ⟨v, S, ?_, ?_⟩
      · change RunLe prog _ ⟨some .init, false, update (fun _ => []) .inp (x.map id)⟩ _
        rw [List.map_id]
        exact hr.mono (by simp)
      · change S .out = (spec x).map id
        rwa [List.map_id]

private theorem spec_encode (as : List ℕ) :
    spec (as.flatMap fun a => delimit (encodeNat a)) =
      delimit (encodeNat (totalHalfSum as + 3)) ++
        delimit (encodeNat (2 * totalHalfSum as + 5)) ++
        delimit (encodeNat (targetCost as)) ++
        (halfLengths as).flatMap fun c => delimit (encodeNat c) := by
  have hb : undelimitBlocks (as.flatMap fun a => delimit (encodeNat a)) =
      some (as.map encodeNat) := by
    simpa only [List.flatMap_def, List.map_map, Function.comp_def] using
      undelimitBlocks_flatten_delimit (as.map encodeNat)
  rw [spec, hb]
  simpa [totalHalfSum, targetCost, halfLengths, MetaMathlibExt.TM2Recursive.encodeNat_zero,
    List.reverse_nil, List.nil_append, List.append_assoc] using evalBits_encodeNat 2 0 0 [] as

end ParamsMachine

/-! ### Section 3: Machine 2 (`PairMachine`), pairing every half-length with `M` -/

namespace PairMachine

private inductive K
  | inp | mid | c | m | pair | acc | tmp | out
  deriving DecidableEq

private noncomputable instance instFintypeK : Fintype K :=
  Fintype.ofList [.inp, .mid, .c, .m, .pair, .acc, .tmp, .out]
    (fun k => by cases k <;> decide)

private inductive Lab
  | readMid | revMid | loop | readC | revC | prepend0 | emitC
  | cpMid1 | cpMid2 | emitM | revPair | emitPair | doneRev | done
  deriving DecidableEq

private noncomputable instance instFintypeLab : Fintype Lab :=
  Fintype.ofList [.readMid, .revMid, .loop, .readC, .revC, .prepend0, .emitC,
    .cpMid1, .cpMid2, .emitM, .revPair, .emitPair, .doneRev, .done]
    (fun l => by cases l <;> decide)

private def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .readMid => FramedCNF.Block.read .inp .tmp some id .readMid .revMid .done
  | .revMid => moveB .tmp .mid some id .revMid .loop
  | .loop => .peek .inp (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .readC) (.goto fun _ => .doneRev)
  | .readC => FramedCNF.Block.read .inp .tmp some id .readC .revC .done
  | .revC => moveB .tmp .c some id .revC .prepend0
  | .prepend0 => .push .c (fun _ => false) <| .goto fun _ => .emitC
  | .emitC => emitFrame .c .pair some id .emitC .cpMid1
  | .cpMid1 => moveB .mid .tmp some id .cpMid1 .cpMid2
  | .cpMid2 => splitB .tmp .mid .m some id id .cpMid2 .emitM
  | .emitM => moveB .m .pair some id .emitM .revPair
  | .revPair => moveB .pair .tmp some id .revPair .emitPair
  | .emitPair => emitFrame .tmp .acc some id .emitPair .loop
  | .doneRev => moveB .acc .out some id .doneRev .done
  | .done => .halt

private def st (inp mid acc : List Bool) : K → List Bool
  | .inp => inp | .mid => mid | .acc => acc | _ => []

private def pairFrame (mid c : List Bool) : List Bool :=
  delimit (delimit (false :: c) ++ mid)

private def spec (x : List Bool) : List Bool :=
  match undelimit x with
  | none => []
  | some (mid, rest) =>
    match undelimitBlocks rest with
    | none => []
    | some cs => cs.flatMap (pairFrame mid)

private theorem round_run (mid c rest acc : List Bool) (v : Bool) :
    ∃ v', RunLe prog (20 * (c.length + mid.length + 5))
      ⟨some .loop, v, st (delimit c ++ rest) mid acc⟩
      ⟨some .loop, v', st rest mid ((pairFrame mid c).reverse ++ acc)⟩ := by
  let S0 := st (delimit c ++ rest) mid acc
  have hL : Run prog 1 ⟨some .loop, v, S0⟩ ⟨some .readC, true, S0⟩ := by
    apply Run.single; cases c <;> simp [prog, TM2.stepAux, S0, st, delimit]
  have h1 := readBlockBool_run (M := prog) (a := K.inp) (b := K.tmp) (self := Lab.readC)
    (good := .revC) (bad := .done) rfl (by decide) c rest true S0 rfl
  let S1 := update (update S0 .inp rest) .tmp (c.reverse ++ S0 .tmp)
  obtain ⟨v2, h2⟩ := moveBool_run (M := prog) (a := K.tmp) (b := K.c) (self := Lab.revC)
    (next := .prepend0) rfl (by decide) c.reverse false S1 (by simp [S1, S0, st])
  let S2 := update (update S1 .tmp []) .c (c.reverse.reverse ++ S1 .c)
  have h3 : Run prog 1 ⟨some .prepend0, v2, S2⟩ ⟨some .emitC, v2, update S2 .c (false :: S2 .c)⟩ :=
    Run.single (by simp [prog, TM2.stepAux])
  let S3 := update S2 .c (false :: S2 .c)
  have h4 := emitFrameBool_run (M := prog) (a := K.c) (b := K.pair) (self := Lab.emitC)
    (next := .cpMid1) rfl (by decide) (false :: c) v2 S3 (by simp [S3, S2, S1, S0, st])
  let S4 := update (update S3 .c []) .pair ((delimit (false :: c)).reverse ++ S3 .pair)
  have h5 := copyBool_run (M := prog) (src := K.mid) (dst := K.m) (tmp := K.tmp)
    (l1 := Lab.cpMid1) (l2 := .cpMid2) (next := .emitM)
    rfl rfl (by decide) (by decide) (by decide) mid false S4
    (by simp [S4, S3, S2, S1, S0, st]) (by simp [S4, S3, S2, S1, S0, st]) (by simp [S4, S3, S2])
  let S5 := update S4 .m mid
  obtain ⟨v6, h6⟩ := moveBool_run (M := prog) (a := K.m) (b := K.pair) (self := Lab.emitM)
    (next := .revPair) rfl (by decide) mid false S5 (by simp [S5])
  let S6 := update (update S5 .m []) .pair (mid.reverse ++ S5 .pair)
  have h6p : S6 .pair = (delimit (false :: c) ++ mid).reverse := by
    simp [S6, S5, S4, S3, S2, S1, S0, st, List.reverse_append]
  obtain ⟨v7, h7⟩ := moveBool_run (M := prog) (a := K.pair) (b := K.tmp) (self := Lab.revPair)
    (next := .emitPair) rfl (by decide) (delimit (false :: c) ++ mid).reverse v6 S6 h6p
  let S7 := update (update S6 .pair []) .tmp
    ((delimit (false :: c) ++ mid).reverse.reverse ++ S6 .tmp)
  have h8 := emitFrameBool_run (M := prog) (a := K.tmp) (b := K.acc) (self := Lab.emitPair)
    (next := .loop) rfl (by decide) (delimit (false :: c) ++ mid) v7 S7
    (by simp [S7, S6, S5, S4, S3, S2])
  have hS8 : update (update S7 .tmp []) .acc
      ((delimit (delimit (false :: c) ++ mid)).reverse ++ S7 .acc) =
      st rest mid ((pairFrame mid c).reverse ++ acc) := by
    funext x; cases x <;> simp [S7, S6, S5, S4, S3, S2, S1, S0, st, pairFrame]
  rw [hS8] at h8
  have hrun := (((((((hL.trans h1).trans h2).trans h3).trans h4).trans h5).trans
    h6).trans h7).trans h8
  refine ⟨false, hrun.le ?_⟩
  simp only [List.length_reverse, List.length_append, length_delimit, List.length_cons]
  omega

private theorem loop_run (mid : List Bool) : ∀ (fuel : ℕ) (r acc : List Bool) (v : Bool),
    r.length ≤ fuel →
    ∃ v' S, RunLe prog (acc.length + 30 * (r.length + 1) * (mid.length + 5))
      ⟨some .loop, v, st r mid acc⟩ ⟨some .done, v', S⟩ ∧
      S .out = ((undelimitBlocksAux fuel r).map
        fun cs => acc.reverse ++ cs.flatMap (pairFrame mid)).getD [] := by
  have hnil (acc : List Bool) (v : Bool) :
      ∃ v' S, RunLe prog (acc.length + 2) ⟨some .loop, v, st [] mid acc⟩ ⟨some .done, v', S⟩ ∧
        S .out = acc.reverse := by
    have hL : Run prog 1 ⟨some .loop, v, st [] mid acc⟩ ⟨some .doneRev, false, st [] mid acc⟩ :=
      Run.single (by simp [prog, TM2.stepAux, st])
    obtain ⟨v', hrev⟩ := moveBool_run (M := prog) (a := K.acc) (b := K.out) (self := Lab.doneRev)
      (next := .done) rfl (by decide) acc false (st [] mid acc) rfl
    exact ⟨v', _, (hL.trans hrev).le (by omega), by simp [st]⟩
  intro fuel
  induction fuel with
  | zero =>
    intro r acc v hrf
    have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr
    obtain ⟨v', S, hr', ho⟩ := hnil acc v
    exact ⟨v', S, hr'.mono (by nlinarith), by simpa [undelimitBlocksAux] using ho⟩
  | succ fuel ih =>
    intro r acc v hrf
    cases r with
    | nil =>
      obtain ⟨v', S, hr', ho⟩ := hnil acc v
      exact ⟨v', S, hr'.mono (by nlinarith), by simpa [undelimitBlocksAux] using ho⟩
    | cons b bs =>
      generalize hr : b :: bs = r at *
      have hL : Run prog 1 ⟨some .loop, v, st r mid acc⟩ ⟨some .readC, true, st r mid acc⟩ :=
        Run.single (by rw [← hr]; simp [prog, TM2.stepAux, st])
      have hAux : undelimitBlocksAux (fuel + 1) r =
          (undelimit r).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·) := by
        rw [← hr]; rfl
      cases hd : undelimit r with
      | none =>
        obtain ⟨v', S', hbad, hframe⟩ := readBlock_none_frame (M := prog)
          (a := K.inp) (b := K.tmp) (self := Lab.readC) (good := .revC) (bad := .done)
          rfl (by decide) r true (st r mid acc) rfl hd
        have hout : S' .out = [] := hframe .out (by decide) (by decide)
        exact ⟨v', S', ((hL.le le_rfl).trans hbad).mono (by nlinarith), by simp [hAux, hd, hout]⟩
      | some pr =>
        obtain ⟨c, r'⟩ := pr
        have heq := (Cslib.CookLevin.undelimit_eq_some_iff r c r').mp hd
        have hlen : r.length = 2 * c.length + 1 + r'.length := by
          rw [heq, List.length_append, length_delimit]
        have h1' := round_run mid c r' acc v
        rw [← heq] at h1'
        obtain ⟨v₁, h1⟩ := h1'
        obtain ⟨v₂, S₂, h2, ho⟩ := ih r' ((pairFrame mid c).reverse ++ acc) v₁ (by omega)
        have hpf : (pairFrame mid c).length = 4 * c.length + 2 * mid.length + 7 := by
          simp [pairFrame, length_delimit]; omega
        refine ⟨v₂, S₂, (h1.trans h2).mono ?_, ?_⟩
        · simp only [List.length_append, List.length_reverse, hpf]; nlinarith
        · rw [ho, hAux, hd]
          cases h : undelimitBlocksAux fuel r' <;> simp [h, List.reverse_append, List.append_assoc]

private theorem run (x : List Bool) :
    ∃ v S, RunLe prog (40 * (x.length + 5) ^ 2)
      ⟨some .readMid, false, update (fun _ => []) .inp x⟩ ⟨some .done, v, S⟩ ∧
      S .out = spec x := by
  have hinit : update (fun _ => []) K.inp x = st x [] [] := by funext k; cases k <;> rfl
  rw [hinit]
  cases hd : undelimit x with
  | none =>
    obtain ⟨v', S', hbad, hframe⟩ := readBlock_none_frame (M := prog)
      (a := K.inp) (b := K.tmp) (self := Lab.readMid) (good := .revMid) (bad := .done)
      rfl (by decide) x false (st x [] []) rfl hd
    have hout : S' .out = [] := hframe .out (by decide) (by decide)
    exact ⟨v', S', hbad.mono (by nlinarith), by simp [spec, hd, hout]⟩
  | some pr =>
    obtain ⟨mid, rest⟩ := pr
    have heq := (Cslib.CookLevin.undelimit_eq_some_iff x mid rest).mp hd
    have h1 := readBlockBool_run (M := prog) (a := K.inp) (b := K.tmp) (self := Lab.readMid)
      (good := .revMid) (bad := .done) rfl (by decide) mid rest false (st x [] [])
      (by simp [st, heq])
    let S1 := update (update (st x [] []) .inp rest) .tmp (mid.reverse ++ st x [] [] .tmp)
    obtain ⟨v2, h2⟩ := moveBool_run (M := prog) (a := K.tmp) (b := K.mid) (self := Lab.revMid)
      (next := .loop) rfl (by decide) mid.reverse false S1 (by simp [S1, st])
    have hS2 : update (update S1 .tmp []) .mid (mid.reverse.reverse ++ S1 .mid) =
        st rest mid [] := by
      funext k; cases k <;> simp [S1, st]
    rw [hS2] at h2
    obtain ⟨v3, S3, h3, ho⟩ := loop_run mid rest.length rest [] v2 le_rfl
    have hlen : x.length = 2 * mid.length + 1 + rest.length := by
      rw [heq, List.length_append, length_delimit]
    refine ⟨v3, S3, (((h1.trans h2).le le_rfl).trans h3).mono ?_, ?_⟩
    · simp only [List.length_reverse, List.length_nil, Nat.zero_add]; nlinarith
    · rw [ho, spec, hd]; simp only [undelimitBlocks, List.reverse_nil, List.nil_append]
      cases undelimitBlocksAux rest.length rest <;> rfl

private noncomputable def comp : Host.Comp where
  K := K
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks := fun k => Finset.mem_toList.mpr (Finset.mem_univ k)

private theorem isPolyTime_spec : IsPolyTime spec :=
  Host.isPolyTime_reduction (c := comp) (cX := .inp) (cO := .out) (gX := id)
    (start := .readMid) (done := .done) (Equiv.refl Bool)
    spec (Polynomial.C 40 * (Polynomial.X + 5) ^ 2) rfl fun x => by
      obtain ⟨v, S, hr, ho⟩ := run x
      refine ⟨v, S, ?_, ?_⟩
      · change RunLe prog _ ⟨some .readMid, false, update (fun _ => []) .inp (x.map id)⟩ _
        rw [List.map_id]
        exact hr.mono (by simp)
      · change S .out = (spec x).map id
        rwa [List.map_id]

private theorem spec_encode (M : ℕ) (cs : List ℕ) (hpos : ∀ c ∈ cs, 0 < c) :
    spec (delimit (encodeNat M) ++ cs.flatMap fun c => delimit (encodeNat c)) =
      bitEncode (cs.map fun c => (2 * c, M)) := by
  have hb : undelimitBlocks (cs.flatMap fun c => delimit (encodeNat c)) =
      some (cs.map encodeNat) := by
    simpa only [List.flatMap_def, List.map_map, Function.comp_def] using
      undelimitBlocks_flatten_delimit (cs.map encodeNat)
  have hu : undelimit (delimit (encodeNat M) ++ cs.flatMap fun c => delimit (encodeNat c)) =
      some (encodeNat M, cs.flatMap fun c => delimit (encodeNat c)) :=
    (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr rfl
  rw [spec, hu]
  dsimp only
  rw [hb]
  change (cs.map encodeNat).flatMap (pairFrame (encodeNat M)) =
    ((cs.map fun c => (2 * c, M)).map bitEncode |>.map delimit).flatten
  rw [List.flatten_eq_flatMap, List.flatMap_map, List.map_map, List.map_map]
  simp only [List.flatMap_map, Function.comp_def]
  clear hb hu
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hcpos : 0 < c := hpos c List.mem_cons_self
    have h2c : encodeNat (2 * c) = false :: encodeNat c := by
      rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons (by omega : 2 * c ≠ 0)]
      simp
    simp only [List.flatMap_cons]
    rw [ih (fun d hd => hpos d (List.mem_cons_of_mem c hd))]
    simp only [pairFrame, bitEncode, ← h2c]
    rfl

end PairMachine

/-! ### Section 4: Top-level reduction from PARTITION and proof of the wanted theorem -/

/-- Four-state scan turning `(as.map (· * 2)).flatMap (delimit ∘ encodeNat)` into
`(as.filter (· ≠ 0)).flatMap (delimit ∘ encodeNat)`. -/
private def stripStep : Fin 4 → Bool → Fin 4 × List Bool
  | 0, false => (0, [])
  | 0, true => (1, [])
  | 1, _ => (2, [])
  | 2, true => (3, [true])
  | 2, false => (0, [false])
  | 3, b => (2, [b])

private def stripZerosAndHalve : List Bool → List Bool :=
  scan stripStep (fun _ => []) 0

private theorem isPolyTime_stripZerosAndHalve : IsPolyTime stripZerosAndHalve :=
  polyScan stripStep (fun _ => []) 0

private theorem strip_delimit (p rest : List Bool) :
    scan stripStep (fun _ => []) 2 (delimit p ++ rest) =
      delimit p ++ stripZerosAndHalve rest := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    simp [delimit, scan, stripStep, ih]

private theorem stripZerosAndHalve_doubled (as : List ℕ) :
    stripZerosAndHalve ((as.map (· * 2)).flatMap fun d => delimit (encodeNat d)) =
      (as.filter fun a => decide (a ≠ 0)).flatMap fun a => delimit (encodeNat a) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    by_cases ha : a = 0
    · subst ha
      simpa [stripZerosAndHalve, scan, stripStep, delimit,
        MetaMathlibExt.TM2Recursive.encodeNat_zero] using ih
    · have h2 : encodeNat (a * 2) = false :: encodeNat a := by
        rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons (by omega : a * 2 ≠ 0)]
        simp
      simp only [List.map_cons, List.flatMap_cons, List.filter_cons, ha, ne_eq, not_false_eq_true,
        decide_true, ↓reduceIte, h2, delimit, List.cons_append]
      change scan stripStep (fun _ => []) 2 (delimit (encodeNat a) ++
          ((as.map (· * 2)).flatMap fun d => delimit (encodeNat d))) = _
      rw [strip_delimit, ih]

private theorem partitionFeasible_filter_ne_zero (as : List ℕ) :
    Partition.PartitionFeasible (as.filter fun a => decide (a ≠ 0)) ↔
      Partition.PartitionFeasible as := by
  have hsum_filter : ∀ l : List ℕ, (l.filter fun a => decide (a ≠ 0)).sum = l.sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : a = 0
      · subst ha; simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.sum_cons, Nat.zero_add, ih]
      · simp only [List.filter_cons, ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte,
          List.sum_cons, ih]
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨s, hs.trans (List.filter_sublist), by rwa [hsum_filter as] at he⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨s.filter fun a => decide (a ≠ 0), hs.filter _, by rw [hsum_filter s, hsum_filter as, he]⟩

private def yesInstBits : List Bool :=
  bitEncode (([(1, 1)], 1) : TotalDiscrepancyInstance)

private def buildFromPositive (psBits : List Bool) : List Bool :=
  let P := ParamsMachine.spec psBits
  let M := field true false P
  let r1 := field false true P
  let MR := field true false r1
  let r2 := field false true r1
  let K := field true false r2
  let cs := field false true r2
  let leftTask := delimit (delimit (encodeNat 2) ++ encodeNat 1)
  let midTask0 := delimit (delimit (encodeNat 2) ++ M)
  let midTasks := PairMachine.spec (delimit M ++ cs)
  let rightTask := delimit (delimit (encodeNat 2) ++ MR)
  delimit (leftTask ++ (midTask0 ++ (midTasks ++ rightTask))) ++ K

private def reduceFromPartition (x : List Bool) : List Bool :=
  let y := Partition.reduceToSubsetSum x
  let t := field true false y
  let psBits := stripZerosAndHalve (field false true y)
  if psBits.isEmpty then
    if t.isEmpty then yesInstBits else []
  else
    buildFromPositive psBits

private theorem isPolyTime_buildFromPositive : IsPolyTime buildFromPositive := by
  have hP := ParamsMachine.isPolyTime_spec
  have hM := hP.comp (polyField true false)
  have hr1 := hP.comp (polyField false true)
  have hMR := hr1.comp (polyField true false)
  have hr2 := hr1.comp (polyField false true)
  have hK := hr2.comp (polyField true false)
  have hcs := hr2.comp (polyField false true)
  have hT0 := (polyAppend (polyConst (delimit (encodeNat 2))) hM).comp polyDelimit
  have hMid := (polyAppend (hM.comp polyDelimit) hcs).comp PairMachine.isPolyTime_spec
  have hR := (polyAppend (polyConst (delimit (encodeNat 2))) hMR).comp polyDelimit
  exact polyAppend
    ((polyAppend (polyConst _) (polyAppend hT0 (polyAppend hMid hR))).comp polyDelimit) hK

private theorem isPolyTime_reduceFromPartition : IsPolyTime reduceFromPartition := by
  have hy := Partition.MembershipMachine.isPolyTime_reduceToSubsetSum
  have ht := hy.comp (polyField true false)
  have hps := (hy.comp (polyField false true)).comp isPolyTime_stripZerosAndHalve
  exact polyIte (hps.comp polyIsEmpty)
    (polyIte (ht.comp polyIsEmpty) (polyConst yesInstBits) (polyConst []))
    (hps.comp isPolyTime_buildFromPositive)

private theorem buildFromPositive_encode (ps : List ℕ) :
    buildFromPositive (ps.flatMap fun a => delimit (encodeNat a)) = bitEncode (mkInstance ps) := by
  set p := ParamsMachine.spec (ps.flatMap fun a => delimit (encodeNat a))
  have hP := ParamsMachine.spec_encode ps
  have hpos_c : ∀ c ∈ halfLengths ps, 0 < c := fun c hc =>
    lt_of_lt_of_le (by omega) (halfLengthsAux_ge 2 ps c hc)
  have hM : field true false p = encodeNat (totalHalfSum ps + 3) := by
    rw [show p = _ from hP, List.append_assoc, List.append_assoc, field_delimit]; simp
  have hr1 : field false true p = delimit (encodeNat (2 * totalHalfSum ps + 5)) ++
      delimit (encodeNat (targetCost ps)) ++
        (halfLengths ps).flatMap fun c => delimit (encodeNat c) := by
    rw [show p = _ from hP, List.append_assoc, List.append_assoc, field_delimit]
    simp [List.append_assoc]
  have hMR : field true false (field false true p) = encodeNat (2 * totalHalfSum ps + 5) := by
    rw [hr1, List.append_assoc, field_delimit]; simp
  have hr2 : field false true (field false true p) = delimit (encodeNat (targetCost ps)) ++
      (halfLengths ps).flatMap fun c => delimit (encodeNat c) := by
    rw [hr1, List.append_assoc, field_delimit]; simp
  have hK : field true false (field false true (field false true p)) =
      encodeNat (targetCost ps) := by
    rw [hr2, field_delimit]; simp
  have hcs : field false true (field false true (field false true p)) =
      (halfLengths ps).flatMap fun c => delimit (encodeNat c) := by
    rw [hr2, field_delimit]; simp
  have hmid := PairMachine.spec_encode (totalHalfSum ps + 3) (halfLengths ps) hpos_c
  unfold buildFromPositive
  change delimit (delimit (delimit (encodeNat 2) ++ encodeNat 1) ++
      (delimit (delimit (encodeNat 2) ++ field true false p) ++
        (PairMachine.spec (delimit (field true false p) ++
            field false true (field false true (field false true p))) ++
          delimit (delimit (encodeNat 2) ++ field true false (field false true p))))) ++
      field true false (field false true (field false true p)) = _
  rw [hM, hMR, hK, hcs, hmid]
  change delimit (delimit (delimit (encodeNat 2) ++ encodeNat 1) ++
      (delimit (delimit (encodeNat 2) ++ encodeNat (totalHalfSum ps + 3)) ++
        (bitEncode ((halfLengths ps).map fun c => (2 * c, totalHalfSum ps + 3)) ++
          delimit (delimit (encodeNat 2) ++ encodeNat (2 * totalHalfSum ps + 5))))) ++
      encodeNat (targetCost ps) =
    delimit (((mkTasks ps).map bitEncode |>.map delimit).flatten) ++ encodeNat (targetCost ps)
  congr 2
  have henc (a b : ℕ) : bitEncode (a, b) = delimit (encodeNat a) ++ encodeNat b := rfl
  simp only [mkTasks, List.map_cons, List.map_append, List.flatten_cons, List.flatten_append,
    List.map_nil, List.flatten_nil, List.append_nil, henc, List.append_assoc]
  rfl

private theorem totalDiscrepancyDec_yes : totalDiscrepancyDec yesInstBits = true := by
  classical
  unfold totalDiscrepancyDec yesInstBits
  rw [bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp, by simp, by omega⟩, fun _ => (1 : ℝ) / 2, ?_, ?_⟩
  · intro a b hab
    exact absurd (Fin.ext (by have ha : a.1 < 1 := a.2; have hb : b.1 < 1 := b.2; omega)) hab
  · simp [taskLength, preferredMidtime]; norm_num

private theorem totalDiscrepancyDec_nil : totalDiscrepancyDec [] = false := by
  have h : bitDecode (α := TotalDiscrepancyInstance) [] = none := rfl
  simp [totalDiscrepancyDec, h]

private theorem reduceFromPartition_correct (x : List Bool) :
    Partition.partitionDec x = totalDiscrepancyDec (reduceFromPartition x) := by
  classical
  cases hd : bitDecode (α := Partition.PartitionInstance) x with
  | none =>
    have hy : Partition.reduceToSubsetSum x = noSS := by simp [Partition.reduceToSubsetSum, hd]
    have h1 : encodeNat 1 = [true] := rfl
    have ht : field true false (Partition.reduceToSubsetSum x) = [true] := by
      rw [hy, noSS, encodeSS, h1, List.flatMap_nil]; simpa using field_delimit true false [true] []
    have hps : stripZerosAndHalve (field false true (Partition.reduceToSubsetSum x)) = [] := by
      rw [hy, noSS, encodeSS, h1, List.flatMap_nil]
      rw [show field false true (delimit [true] ++ []) = [] from by
        simpa using field_delimit false true [true] []]; rfl
    simp [Partition.partitionDec, hd, reduceFromPartition, ht, hps, totalDiscrepancyDec_nil]
  | some as =>
    have hy : Partition.reduceToSubsetSum x = encodeSS (as.map (· * 2)) as.sum := by
      simp [Partition.reduceToSubsetSum, hd]
    have ht : field true false (Partition.reduceToSubsetSum x) = encodeNat as.sum := by
      rw [hy, encodeSS, field_delimit]; simp
    let ps := as.filter fun a => decide (a ≠ 0)
    have hps : stripZerosAndHalve (field false true (Partition.reduceToSubsetSum x)) =
        ps.flatMap fun a => delimit (encodeNat a) := by
      rw [hy, encodeSS, field_delimit]; simpa [ps] using stripZerosAndHalve_doubled as
    by_cases hnil : ps = []
    · have hsum0 : as.sum = 0 := List.sum_eq_zero fun a ha => by
        by_contra hne
        have : a ∈ ps := List.mem_filter.mpr ⟨ha, by simp [hne]⟩
        rw [hnil] at this; cases this
      have hfeas : Partition.PartitionFeasible as := ⟨[], List.nil_sublist as, by simp [hsum0]⟩
      have hps_nil : (ps.flatMap fun a => delimit (encodeNat a)) = [] := by simp [hnil]
      simp [Partition.partitionDec, hd, hfeas, reduceFromPartition, ht, hps, hsum0,
        MetaMathlibExt.TM2Recursive.encodeNat_zero, hps_nil, totalDiscrepancyDec_yes]
    · have hps_ne : (ps.flatMap fun a => delimit (encodeNat a)) ≠ [] := by
        cases h : ps with
        | nil => exact absurd h hnil
        | cons a tl =>
          simp only [List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
          exact fun h1 _ => SSVerify.delimit_ne_nil _ h1
      have hisEmpty : (ps.flatMap fun a => delimit (encodeNat a)).isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr hps_ne
      have hpos : ∀ a ∈ ps, 0 < a := fun a ha => by
        have : a ≠ 0 := by simpa [ps] using (List.mem_filter.mp ha).2
        omega
      have hred : reduceFromPartition x = bitEncode (mkInstance ps) := by
        unfold reduceFromPartition; dsimp only; rw [hps, hisEmpty]
        exact buildFromPositive_encode ps
      rw [hred, Partition.partitionDec, hd, totalDiscrepancyDec, bitDecode_bitEncode,
        Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
        and_iff_right (mkInstance_wellFormed hnil),
        mkInstance_feasible_iff hnil hpos, partitionFeasible_filter_ne_zero]

/-- **SAT reduces to TOTAL DISCREPANCY.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey, Tarjan, and Wilfong (1988), Section 2.1. -/
public theorem satDec_polyManyOneRed_totalDiscrepancy :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec totalDiscrepancyDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 Cslib.CookLevin.satDec
      Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨reduceFromPartition, isPolyTime_reduceFromPartition, reduceFromPartition_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TotalDiscrepancy
