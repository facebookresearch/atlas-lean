/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Prepare
import Mathlib.Data.Finset.Powerset

/-!
# SAT reduces to PARALLEL BATCHING `1|prec;p_i=1;p-batch;b<n|ΣC_i`

CLIQUE reduces to `1|prec;p_i=1;p-batch;b<n|ΣC_i` in polynomial time by adapting the three-slot
unit-time precedence reduction from CLIQUE due to Lenstra and Rinnooy Kan (1978) (not read;
unverified), as presented for `P|prec;p_j=1|C_max` in Lawler and Lenstra (1981), Section 5,
pp. 13-15, Figure 4: given an `n`-vertex, `e`-edge graph `G` and target clique size `k` (with
`k ≤ n` and `k.choose 2 ≤ e`), choose batch capacity `b = n + e + 3`, total job count `N = 3 * b`,
and total-completion bound `K = 6 * b`. Any schedule of `3 * b` unit jobs with capacity `b` has
total completion time at least `6 * b`, with equality iff all jobs start in `{0, 1, 2}` and each
slot holds exactly `b` jobs. Three disjoint length-3 anchor gadgets pin `b - k`,
`b - (n - k + k.choose 2)` and `b - (e - k.choose 2)` jobs to slots `0`, `1` and `2`, leaving `k`
free slots at time `0` for clique vertices and forcing at least `k.choose 2` edge jobs into time
`1`. Composing with `Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec` gives the reduction
from SAT. Derived here are the anchor gadgets that pin the dummy jobs, the choice `b = n + e + 3`,
and the total-completion form of the bound.

The `TM2` reduction reuses `CliquePrepare`, `CliqueWalk.revPairsPrefix`, `EmitEdge`, and
`UnaryNat` from `CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness` and
`CSLibExt.Computability.Complexity.PolynomialEncoding`. The private helpers `markedEdges_sublist`,
`markedEdges_append`, the reversal step of `revEdges_eq_reverse`, `encodePairList_length_le`, and
the `Host.isPolyTime_reduction` assembly pattern adapt the corresponding private helpers of
`CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Certificate`,
`CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Walk`, and
`CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction`.

Source:
E. L. Lawler and J. K. Lenstra, *Machine scheduling with precedence constraints*, Report BW 148/81,
Mathematisch Centrum, Amsterdam, September 1981, Section 5, pp. 13-15, Figure 4;
J. K. Lenstra and A. H. G. Rinnooy Kan, *Complexity of scheduling under precedence constraints*,
Operations Research 26 (1978), 22-35, doi:10.1287/opre.26.1.22 (not read; unverified);
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück,
class of parallel batching problems (`1|prec;p_i=1;p-batch;b<n|ΣC_i`) (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletion

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingInstance Task taskLength Prec running)
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletion
  (PrecedenceConstrainedSchedulingTotalCompletionFeasible)
open MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespan (WellFormed)
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal (markedEdges)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)

/-! ### Pure reduction from CLIQUE and combinatorial correctness -/

private def anchorPrec : List (ℕ × ℕ) := [(0, 1), (2, 3), (4, 5)]

private def edgePrecList : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [], acc => acc
  | c, (u, v) :: es, acc => edgePrecList (c + 1) es ((6 + v, c) :: (6 + u, c) :: acc)

private def dummyPrec0 : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, acc => acc
  | m + 1, c, acc => dummyPrec0 m (c + 1) ((c, 1) :: (c, 0) :: acc)

private def dummyPrec1 : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, acc => acc
  | m + 1, c, acc => dummyPrec1 m (c + 1) ((c, 3) :: (2, c) :: acc)

private def dummyPrec2 : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, acc => acc
  | m + 1, c, acc => dummyPrec2 m (c + 1) ((5, c) :: (4, c) :: acc)

private def revEdgesOfBits (n : ℕ) (bits : List Bool) : List (ℕ × ℕ) :=
  markedEdges (pairs n).reverse bits.reverse

private def schedB (n e : ℕ) : ℕ := n + e + 3
private def schedL0 (k n e : ℕ) : ℕ := (n - k) + e + 1
private def schedL1 (k e : ℕ) : ℕ := (e - k.choose 2) + k + 1
private def schedL2 (k n : ℕ) : ℕ := n + k.choose 2 + 1
private def schedBase0 (n e : ℕ) : ℕ := 6 + n + e
private def schedBase1 (k n e : ℕ) : ℕ := schedBase0 n e + schedL0 k n e
private def schedBase2 (k n e : ℕ) : ℕ := schedBase1 k n e + schedL1 k e

private def schedPrec (k n : ℕ) (bits : List Bool) : List (ℕ × ℕ) :=
  let revEs := revEdgesOfBits n bits
  let e := revEs.length
  dummyPrec2 (schedL2 k n) (schedBase2 k n e)
    (dummyPrec1 (schedL1 k e) (schedBase1 k n e)
      (dummyPrec0 (schedL0 k n e) (schedBase0 n e)
        (edgePrecList (6 + n) revEs anchorPrec)))

private def schedInstance (k n : ℕ) (bits : List Bool) :
    PrecedenceConstrainedSchedulingInstance :=
  let e := (revEdgesOfBits n bits).length
  let b := schedB n e
  (List.replicate (3 * b) 1, b, schedPrec k n bits, 6 * b)

private def cliqueToSched (x : List Bool) : List Bool :=
  match decodeKG x with
  | some (k, n, bits) =>
    if bits.length = (pairs n).length ∧ k ≤ n ∧ k.choose 2 ≤ bits.count true then
      bitEncode (schedInstance k n bits)
    else
      []
  | none => []

private theorem markedEdges_cons_true (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) (bs : List Bool) :
    markedEdges (p :: ps) (true :: bs) = p :: markedEdges ps bs := rfl

private theorem markedEdges_cons_false (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) (bs : List Bool) :
    markedEdges (p :: ps) (false :: bs) = markedEdges ps bs := rfl

private theorem markedEdges_length_eq_count {ps : List (ℕ × ℕ)} {bs : List Bool}
    (h : ps.length = bs.length) : (markedEdges ps bs).length = bs.count true := by
  induction ps generalizing bs with
  | nil =>
    obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using h.symm)
    rfl
  | cons p ps ih =>
    rcases bs with _ | ⟨b, bs⟩
    · simp at h
    · have ht : ps.length = bs.length := Nat.succ.inj h
      cases b
      · rw [markedEdges_cons_false, ih ht, List.count_cons_of_ne (by decide)]
      · rw [markedEdges_cons_true, List.length_cons, ih ht, List.count_cons_self]

private theorem markedEdges_append {a b : List (ℕ × ℕ)} {x y : List Bool}
    (ha : a.length = x.length) :
    markedEdges (a ++ b) (x ++ y) = markedEdges a x ++ markedEdges b y := by
  induction a generalizing x with
  | nil =>
    obtain rfl : x = [] := List.eq_nil_of_length_eq_zero (by simpa using ha.symm)
    rfl
  | cons q a ih =>
    rcases x with _ | ⟨c, x⟩
    · simp at ha
    · have ht : a.length = x.length := Nat.succ.inj ha
      cases c
      · rw [List.cons_append, List.cons_append, markedEdges_cons_false, markedEdges_cons_false,
          ih ht]
      · rw [List.cons_append, List.cons_append, markedEdges_cons_true, markedEdges_cons_true,
          List.cons_append, ih ht]

private theorem revEdges_eq_reverse {n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) :
    revEdgesOfBits n bits = (edgesOfBits n bits).reverse := by
  have aux : ∀ {ps : List (ℕ × ℕ)} {xs : List Bool}, ps.length = xs.length →
      markedEdges ps.reverse xs.reverse = (markedEdges ps xs).reverse := by
    intro ps
    induction ps with
    | nil =>
      intro xs h
      obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using h.symm)
      rfl
    | cons p ps ih =>
      intro xs h
      rcases xs with _ | ⟨b, xs⟩
      · simp at h
      · have ht : ps.length = xs.length := Nat.succ.inj h
        rw [List.reverse_cons, List.reverse_cons, markedEdges_append (by simpa using ht), ih ht]
        cases b
        · rw [markedEdges_cons_false]; simp [markedEdges]
        · rw [markedEdges_cons_true, markedEdges_cons_true, List.reverse_cons]; rfl
  exact aux hb.symm

private theorem revEdges_length {n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) :
    (revEdgesOfBits n bits).length = bits.count true := by
  rw [revEdgesOfBits, markedEdges_length_eq_count (by simpa using hb.symm), List.count_reverse]

private theorem markedEdges_sublist (ps : List (ℕ × ℕ)) (bs : List Bool) :
    (markedEdges ps bs).Sublist ps := by
  induction ps generalizing bs with
  | nil => simp [markedEdges]
  | cons p ps ih =>
    rcases bs with _ | ⟨b, bs⟩
    · simp [markedEdges]
    · cases b
      · rw [markedEdges_cons_false]; exact (ih bs).cons p
      · rw [markedEdges_cons_true]; exact (ih bs).cons_cons p

private theorem revEdges_sublist_pairs_reverse (n : ℕ) (bits : List Bool) :
    (revEdgesOfBits n bits).Sublist (pairs n).reverse :=
  markedEdges_sublist (pairs n).reverse bits.reverse

private theorem revEdges_nodup (n : ℕ) (bits : List Bool) :
    (revEdgesOfBits n bits).Nodup :=
  (List.nodup_reverse.mpr (pairs_nodup n)).sublist (revEdges_sublist_pairs_reverse n bits)

private theorem edgesOfBits_nodup (n : ℕ) (bits : List Bool) :
    (edgesOfBits n bits).Nodup :=
  (pairs_nodup n).sublist (markedEdges_sublist (pairs n) bits)

private theorem revEdges_bounds {n : ℕ} {bits : List Bool} {e : ℕ × ℕ}
    (he : e ∈ revEdgesOfBits n bits) : e.1 < e.2 ∧ e.2 < n := by
  have hm : e ∈ pairs n := List.mem_reverse.mp ((revEdges_sublist_pairs_reverse n bits).subset he)
  exact mem_pairs.mp hm

private theorem mem_edgePrecList (c : ℕ) (es acc : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    p ∈ edgePrecList c es acc ↔ p ∈ acc ∨
      ∃ (t : ℕ) (ht : t < es.length),
        p.2 = c + t ∧ (p.1 = 6 + es[t].1 ∨ p.1 = 6 + es[t].2) := by
  induction es generalizing c acc with
  | nil => simp [edgePrecList]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    rw [edgePrecList, ih]
    simp only [List.mem_cons]
    constructor
    · rintro ((rfl | rfl | hacc) | ⟨t, ht, hq, hp⟩)
      · exact Or.inr ⟨0, by simp, by simp, Or.inr rfl⟩
      · exact Or.inr ⟨0, by simp, by simp, Or.inl rfl⟩
      · exact Or.inl hacc
      · exact Or.inr ⟨t + 1, by simp [ht], by omega, hp⟩
    · rintro (hacc | ⟨t, ht, hq, hp⟩)
      · exact Or.inl (Or.inr (Or.inr hacc))
      · cases t with
        | zero =>
          rcases hp with hp | hp
          · exact Or.inl (Or.inr (Or.inl (Prod.ext hp hq)))
          · exact Or.inl (Or.inl (Prod.ext hp hq))
        | succ t =>
          exact Or.inr ⟨t, by simpa using ht, by omega, hp⟩

private theorem mem_dummyPrec0 (m c : ℕ) (acc : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    p ∈ dummyPrec0 m c acc ↔ p ∈ acc ∨ (c ≤ p.1 ∧ p.1 < c + m ∧ (p.2 = 0 ∨ p.2 = 1)) := by
  induction m generalizing c acc with
  | zero =>
    simp only [dummyPrec0, Nat.add_zero, iff_self_or]
    intro ⟨h1, h2, _⟩; omega
  | succ m ih =>
    rw [dummyPrec0, ih]
    simp only [List.mem_cons]
    constructor
    · rintro ((rfl | rfl | hacc) | ⟨h1, h2, h3⟩)
      · exact Or.inr ⟨le_rfl, by omega, Or.inr rfl⟩
      · exact Or.inr ⟨le_rfl, by omega, Or.inl rfl⟩
      · exact Or.inl hacc
      · exact Or.inr ⟨by omega, by omega, h3⟩
    · rintro (hacc | ⟨h1, h2, h3⟩)
      · exact Or.inl (Or.inr (Or.inr hacc))
      · by_cases heq : p.1 = c
        · rcases h3 with h3 | h3
          · exact Or.inl (Or.inr (Or.inl (Prod.ext heq h3)))
          · exact Or.inl (Or.inl (Prod.ext heq h3))
        · exact Or.inr ⟨by omega, by omega, h3⟩

private theorem mem_dummyPrec1 (m c : ℕ) (acc : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    p ∈ dummyPrec1 m c acc ↔ p ∈ acc ∨
      (p.1 = 2 ∧ c ≤ p.2 ∧ p.2 < c + m) ∨ (c ≤ p.1 ∧ p.1 < c + m ∧ p.2 = 3) := by
  induction m generalizing c acc with
  | zero =>
    simp only [dummyPrec1, Nat.add_zero, iff_self_or]
    rintro (⟨_, h1, h2⟩ | ⟨h1, h2, _⟩) <;> omega
  | succ m ih =>
    rw [dummyPrec1, ih]
    simp only [List.mem_cons]
    constructor
    · rintro ((rfl | rfl | hacc) | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inr ⟨le_rfl, by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, le_rfl, by omega⟩)
      · exact Or.inl hacc
      · exact Or.inr (Or.inl ⟨h1, by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega, h3⟩)
    · rintro (hacc | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inl (Or.inr (Or.inr hacc))
      · by_cases heq : p.2 = c
        · exact Or.inl (Or.inr (Or.inl (Prod.ext h1 heq)))
        · exact Or.inr (Or.inl ⟨h1, by omega, by omega⟩)
      · by_cases heq : p.1 = c
        · exact Or.inl (Or.inl (Prod.ext heq h3))
        · exact Or.inr (Or.inr ⟨by omega, by omega, h3⟩)

private theorem mem_dummyPrec2 (m c : ℕ) (acc : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    p ∈ dummyPrec2 m c acc ↔ p ∈ acc ∨ ((p.1 = 4 ∨ p.1 = 5) ∧ c ≤ p.2 ∧ p.2 < c + m) := by
  induction m generalizing c acc with
  | zero =>
    simp only [dummyPrec2, Nat.add_zero, iff_self_or]
    intro ⟨_, h1, h2⟩; omega
  | succ m ih =>
    rw [dummyPrec2, ih]
    simp only [List.mem_cons]
    constructor
    · rintro ((rfl | rfl | hacc) | ⟨h1, h2, h3⟩)
      · exact Or.inr ⟨Or.inr rfl, le_rfl, by omega⟩
      · exact Or.inr ⟨Or.inl rfl, le_rfl, by omega⟩
      · exact Or.inl hacc
      · exact Or.inr ⟨h1, by omega, by omega⟩
    · rintro (hacc | ⟨h1, h2, h3⟩)
      · exact Or.inl (Or.inr (Or.inr hacc))
      · by_cases heq : p.2 = c
        · rcases h1 with h1 | h1
          · exact Or.inl (Or.inr (Or.inl (Prod.ext h1 heq)))
          · exact Or.inl (Or.inl (Prod.ext h1 heq))
        · exact Or.inr ⟨h1, by omega, by omega⟩

private theorem sched_total_eq {k n e : ℕ} (hk : k ≤ n) (hkp : k.choose 2 ≤ e) :
    schedBase2 k n e + schedL2 k n = 3 * schedB n e := by
  simp only [schedBase2, schedBase1, schedBase0, schedL0, schedL1, schedL2, schedB]
  omega

private theorem mem_schedPrec {k n : ℕ} {bits : List Bool} (p : ℕ × ℕ) :
    p ∈ schedPrec k n bits ↔
      p = (0, 1) ∨ p = (2, 3) ∨ p = (4, 5) ∨
      (∃ (t : ℕ) (ht : t < (revEdgesOfBits n bits).length),
        p.2 = 6 + n + t ∧
          (p.1 = 6 + (revEdgesOfBits n bits)[t].1 ∨ p.1 = 6 + (revEdgesOfBits n bits)[t].2)) ∨
      (schedBase0 n (revEdgesOfBits n bits).length ≤ p.1 ∧
        p.1 < schedBase1 k n (revEdgesOfBits n bits).length ∧ (p.2 = 0 ∨ p.2 = 1)) ∨
      (p.1 = 2 ∧ schedBase1 k n (revEdgesOfBits n bits).length ≤ p.2 ∧
        p.2 < schedBase2 k n (revEdgesOfBits n bits).length) ∨
      (schedBase1 k n (revEdgesOfBits n bits).length ≤ p.1 ∧
        p.1 < schedBase2 k n (revEdgesOfBits n bits).length ∧ p.2 = 3) ∨
      ((p.1 = 4 ∨ p.1 = 5) ∧ schedBase2 k n (revEdgesOfBits n bits).length ≤ p.2 ∧
        p.2 < schedBase2 k n (revEdgesOfBits n bits).length + schedL2 k n) := by
  unfold schedPrec
  dsimp only
  rw [mem_dummyPrec2, mem_dummyPrec1, mem_dummyPrec0, mem_edgePrecList]
  simp only [anchorPrec, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
  rfl

private theorem schedPrec_bounds {k n : ℕ} {bits : List Bool}
    (hk : k ≤ n) (hkp : k.choose 2 ≤ (revEdgesOfBits n bits).length)
    {p : ℕ × ℕ} (hp : p ∈ schedPrec k n bits) :
    p.1 < 3 * schedB n (revEdgesOfBits n bits).length ∧
      p.2 < 3 * schedB n (revEdgesOfBits n bits).length ∧ p.1 ≠ p.2 := by
  have hN := sched_total_eq hk hkp
  rw [mem_schedPrec] at hp
  simp only [schedBase2, schedBase1, schedBase0, schedL0, schedL1, schedL2, schedB] at hp hN ⊢
  rcases hp with rfl | rfl | rfl | ⟨t, ht, hq, hp⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨by omega, by omega, by decide⟩
  · exact ⟨by omega, by omega, by decide⟩
  · exact ⟨by omega, by omega, by decide⟩
  · have hb := revEdges_bounds (List.getElem_mem ht)
    exact ⟨by omega, by omega, by omega⟩
  · rcases h3 with h3 | h3 <;> exact ⟨by omega, by omega, by omega⟩
  · exact ⟨by omega, by omega, by omega⟩
  · exact ⟨by omega, by omega, by omega⟩
  · rcases h1 with h1 | h1 <;> exact ⟨by omega, by omega, by omega⟩

private theorem schedPrec_trans {k n : ℕ} {bits : List Bool}
    {a b c : ℕ} (h1 : (a, b) ∈ schedPrec k n bits) (h2 : (b, c) ∈ schedPrec k n bits) :
    (a, c) ∈ schedPrec k n bits := by
  set e := (revEdgesOfBits n bits).length
  have hle0 : 6 + n + e = schedBase0 n e := rfl
  have h01 : schedBase0 n e < schedBase1 k n e := by
    simp only [schedBase1, schedL0]; omega
  have h12 : schedBase1 k n e < schedBase2 k n e := by
    simp only [schedBase2, schedL1]; omega
  have h0_ge : 6 ≤ schedBase0 n e := by simp only [schedBase0]; omega
  have hfirst_cases : (b = 1 ∧ a = 0) ∨ (b = 3 ∧ a = 2) ∨ (b = 5 ∧ a = 4) ∨
      (6 + n ≤ b ∧ b < schedBase0 n e) ∨
      (schedBase0 n e ≤ a ∧ a < schedBase1 k n e ∧ (b = 0 ∨ b = 1)) ∨
      (a = 2 ∧ schedBase1 k n e ≤ b ∧ b < schedBase2 k n e) ∨
      (b = 3 ∧ schedBase1 k n e ≤ a ∧ a < schedBase2 k n e) ∨
      ((a = 4 ∨ a = 5) ∧ schedBase2 k n e ≤ b) := by
    rw [mem_schedPrec] at h1
    rcases h1 with h | h | h | ⟨t, ht, hq, _⟩ | ⟨ha, hb, hc'⟩ | ⟨ha, hb, hc'⟩ |
        ⟨ha, hb, hc'⟩ | ⟨ha, hb, _⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb, hc'⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb, hc'⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc', ha, hb⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb⟩))))))
  have hsecond_cases : (b = 0 ∧ c = 1) ∨ (b = 2 ∧ c = 3) ∨ (b = 4 ∧ c = 5) ∨
      (6 ≤ b ∧ b < 6 + n) ∨
      (schedBase0 n e ≤ b ∧ b < schedBase1 k n e) ∨
      (b = 2 ∧ schedBase1 k n e ≤ c ∧ c < schedBase2 k n e) ∨
      (schedBase1 k n e ≤ b ∧ b < schedBase2 k n e ∧ c = 3) ∨
      ((b = 4 ∨ b = 5) ∧ schedBase2 k n e ≤ c ∧ c < schedBase2 k n e + schedL2 k n) := by
    rw [mem_schedPrec] at h2
    rcases h2 with h | h | h | ⟨t, ht, _, hp⟩ | ⟨hb, hc', _⟩ | ⟨hb, hc', hd⟩ |
        ⟨hb, hc', hd⟩ | ⟨hb, hc', hd⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · have hbd := revEdges_bounds (List.getElem_mem ht)
      exact Or.inr (Or.inr (Or.inr (Or.inl (by rcases hp with hp | hp <;> omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, hc'⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, hc', hd⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, hc', hd⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, hc', hd⟩))))))
  rw [mem_schedPrec]
  rcases hfirst_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hb1, hb2⟩ |
      ⟨ha1, ha2, hb01⟩ | ⟨rfl, hb1, hb2⟩ | ⟨rfl, ha1, ha2⟩ | ⟨ha45, hb1⟩
  · rcases hsecond_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h | h, _⟩ <;> omega
  · rcases hsecond_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h | h, _⟩ <;> omega
  · rcases hsecond_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨_, hc1, hc2⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, hc1, hc2⟩))))))
  · rcases hsecond_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h | h, _⟩ <;> omega
  · rcases hsecond_cases with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h | h, _⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, ha2, Or.inr rfl⟩))))
    · rcases hb01 with hb | hb <;> omega
    · rcases hb01 with hb | hb <;> omega
    · rcases hb01 with hb | hb <;> omega
    · rcases hb01 with hb | hb <;> omega
    · rcases hb01 with hb | hb <;> omega
    · rcases hb01 with hb | hb <;> omega
    · rcases hb01 with hb | hb <;> omega
    · rcases hb01 with hb | hb <;> omega
  · rcases hsecond_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ |
        ⟨_, _, rfl⟩ | ⟨h | h, _⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact Or.inr (Or.inl rfl)
    · omega
    · omega
  · rcases hsecond_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h | h, _⟩ <;> omega
  · rcases hsecond_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ |
        ⟨_, h, _⟩ | ⟨h | h, _⟩ <;> omega

private theorem wellFormed_schedInstance {k n : ℕ} {bits : List Bool}
    (hk : k ≤ n) (hkp : k.choose 2 ≤ (revEdgesOfBits n bits).length) :
    WellFormed (schedInstance k n bits) := by
  set b := schedB n (revEdgesOfBits n bits).length
  refine ⟨⟨?_, by change 0 < b; simp only [b, schedB]; omega, ?_, { irrefl := ?_, trans := ?_ },
      by change 0 < 6 * b; simp only [b, schedB]; omega⟩, ?_⟩
  · intro l hl
    exact List.eq_of_mem_replicate hl
  · intro p hp
    have := schedPrec_bounds hk hkp hp
    change p.1 < (List.replicate (3 * b) 1).length ∧ p.2 < (List.replicate (3 * b) 1).length
    rw [List.length_replicate]
    exact ⟨this.1, this.2.1⟩
  · intro t ht
    exact (schedPrec_bounds hk hkp ht).2.2 rfl
  · intro t₁ t₂ t₃ h₁ h₂
    exact schedPrec_trans h₁ h₂
  · change b < (List.replicate (3 * b) 1).length
    rw [List.length_replicate]
    simp only [b, schedB]
    omega

/-- Any schedule of `3 * b` unit jobs with capacity `b` and total completion time at most `6 * b`
starts every job in `{0, 1, 2}` and places exactly `b` jobs in each of those three slots. -/
private theorem three_slot_tight {b : ℕ} {σ : Fin (3 * b) → ℕ}
    (hcap : ∀ u, (Finset.univ.filter fun t => σ t = u).card ≤ b)
    (hsum : (∑ t : Fin (3 * b), (σ t + 1)) ≤ 6 * b) :
    (∀ t, σ t ≤ 2) ∧
      (Finset.univ.filter fun t => σ t = 0).card = b ∧
      (Finset.univ.filter fun t => σ t = 1).card = b ∧
      (Finset.univ.filter fun t => σ t = 2).card = b := by
  let s0 := Finset.univ.filter fun t : Fin (3 * b) => σ t = 0
  let s1 := Finset.univ.filter fun t : Fin (3 * b) => σ t = 1
  let s2 := Finset.univ.filter fun t : Fin (3 * b) => σ t = 2
  let g : Fin (3 * b) → ℕ := fun t =>
    if σ t = 0 then 3 else if σ t = 1 then 2 else if σ t = 2 then 1 else 0
  have hpoint : ∀ t : Fin (3 * b), 4 ≤ (σ t + 1) + g t := by
    intro t
    dsimp only [g]
    split_ifs <;> omega
  have hge : 12 * b ≤ (∑ t : Fin (3 * b), (σ t + 1)) + ∑ t : Fin (3 * b), g t := by
    rw [← Finset.sum_add_distrib]
    calc 12 * b = ∑ _t : Fin (3 * b), 4 := by simp; omega
      _ ≤ ∑ t : Fin (3 * b), ((σ t + 1) + g t) := Finset.sum_le_sum fun t _ => hpoint t
  have hg : (∑ t : Fin (3 * b), g t) = 3 * s0.card + 2 * s1.card + s2.card := by
    have hsplit : ∀ t : Fin (3 * b),
        g t = (if σ t = 0 then 3 else 0) + (if σ t = 1 then 2 else 0) +
          (if σ t = 2 then 1 else 0) := by
      intro t
      dsimp only [g]
      split_ifs <;> omega
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul]
    ring
  have hc0 : s0.card ≤ b := hcap 0
  have hc1 : s1.card ≤ b := hcap 1
  have hc2 : s2.card ≤ b := hcap 2
  have heq0 : s0.card = b := by omega
  have heq1 : s1.card = b := by omega
  have heq2 : s2.card = b := by omega
  have hd01 : Disjoint s0 s1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
  have hd012 : Disjoint (s0 ∪ s1) s2 := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h0 h2 => by omega,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
  have hcard : (s0 ∪ s1 ∪ s2).card = (Finset.univ : Finset (Fin (3 * b))).card := by
    rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      heq0, heq1, heq2, Finset.card_univ, Fintype.card_fin]
    omega
  have huniv : s0 ∪ s1 ∪ s2 = Finset.univ := Finset.eq_univ_of_card _ hcard
  refine ⟨fun t => ?_, heq0, heq1, heq2⟩
  have ht : t ∈ s0 ∪ s1 ∪ s2 := huniv.symm ▸ Finset.mem_univ t
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, s0, s1, s2] at ht
  omega

private theorem running_eq_filter_eq {i : PrecedenceConstrainedSchedulingInstance}
    (h1 : ∀ l ∈ i.1, l = 1) (σ : Task i → ℕ) (u : ℕ) :
    running i σ u = Finset.univ.filter fun t => σ t = u := by
  ext t
  have hl : taskLength i t = 1 := h1 _ (List.get_mem _ _)
  simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, hl]
  omega

private theorem taskLength_schedInstance {k n : ℕ} {bits : List Bool}
    (t : Task (schedInstance k n bits)) :
    taskLength (schedInstance k n bits) t = 1 :=
  List.eq_of_mem_replicate (List.get_mem _ _)

private theorem pin_tight_schedule {k n : ℕ} {bits : List Bool}
    (hk : k ≤ n) (hkp : k.choose 2 ≤ (revEdgesOfBits n bits).length)
    {σ' : Fin (3 * schedB n (revEdgesOfBits n bits).length) → ℕ}
    (hle2 : ∀ t, σ' t ≤ 2)
    (hprec' : ∀ (u v : Fin (3 * schedB n (revEdgesOfBits n bits).length)),
      ((u : ℕ), (v : ℕ)) ∈ schedPrec k n bits → σ' u + 1 ≤ σ' v) :
    let e := (revEdgesOfBits n bits).length
    let b := schedB n e
    let base0 := schedBase0 n e
    let base1 := schedBase1 k n e
    let base2 := schedBase2 k n e
    (∀ t : Fin (3 * b), t.1 = 0 → σ' t = 1) ∧
    (∀ t : Fin (3 * b), t.1 = 1 → σ' t = 2) ∧
    (∀ t : Fin (3 * b), t.1 = 2 → σ' t = 0) ∧
    (∀ t : Fin (3 * b), t.1 = 3 → σ' t = 2) ∧
    (∀ t : Fin (3 * b), t.1 = 4 → σ' t = 0) ∧
    (∀ t : Fin (3 * b), t.1 = 5 → σ' t = 1) ∧
    (∀ t : Fin (3 * b), base0 ≤ t.1 → t.1 < base1 → σ' t = 0) ∧
    (∀ t : Fin (3 * b), base1 ≤ t.1 → t.1 < base2 → σ' t = 1) ∧
    (∀ t : Fin (3 * b), base2 ≤ t.1 → σ' t = 2) ∧
    (∀ t : Fin (3 * b), 6 + n ≤ t.1 → t.1 < base0 → 1 ≤ σ' t) := by
  dsimp only
  have hN := sched_total_eq hk hkp
  have hB : schedB n (revEdgesOfBits n bits).length = n + (revEdgesOfBits n bits).length + 3 := rfl
  have hL0 : schedL0 k n (revEdgesOfBits n bits).length =
      (n - k) + (revEdgesOfBits n bits).length + 1 := rfl
  have hL1 : schedL1 k (revEdgesOfBits n bits).length =
      ((revEdgesOfBits n bits).length - k.choose 2) + k + 1 := rfl
  have hL2 : schedL2 k n = n + k.choose 2 + 1 := rfl
  have hB0 : schedBase0 n (revEdgesOfBits n bits).length =
      6 + n + (revEdgesOfBits n bits).length := rfl
  have hB1 : schedBase1 k n (revEdgesOfBits n bits).length =
      schedBase0 n (revEdgesOfBits n bits).length +
        schedL0 k n (revEdgesOfBits n bits).length := rfl
  have hB2 : schedBase2 k n (revEdgesOfBits n bits).length =
      schedBase1 k n (revEdgesOfBits n bits).length +
        schedL1 k (revEdgesOfBits n bits).length := rfl
  have hbase01 : schedBase0 n (revEdgesOfBits n bits).length <
      schedBase1 k n (revEdgesOfBits n bits).length := by omega
  have hbase12 : schedBase1 k n (revEdgesOfBits n bits).length <
      schedBase2 k n (revEdgesOfBits n bits).length := by omega
  have hbase2N : schedBase2 k n (revEdgesOfBits n bits).length <
      schedBase2 k n (revEdgesOfBits n bits).length + schedL2 k n := by omega
  have hr0_prec : (schedBase0 n (revEdgesOfBits n bits).length, 0) ∈ schedPrec k n bits := by
    rw [mem_schedPrec]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_rfl, hbase01, Or.inl rfl⟩))))
  have h01_prec : (0, 1) ∈ schedPrec k n bits := by rw [mem_schedPrec]; exact Or.inl rfl
  have hs0_prec1 : (2, schedBase1 k n (revEdgesOfBits n bits).length) ∈ schedPrec k n bits := by
    rw [mem_schedPrec]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, le_rfl, hbase12⟩)))))
  have hs0_prec2 : (schedBase1 k n (revEdgesOfBits n bits).length, 3) ∈ schedPrec k n bits := by
    rw [mem_schedPrec]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_rfl, hbase12, rfl⟩))))))
  have h45_prec : (4, 5) ∈ schedPrec k n bits := by
    rw [mem_schedPrec]; exact Or.inr (Or.inr (Or.inl rfl))
  have hw0_prec : (5, schedBase2 k n (revEdgesOfBits n bits).length) ∈ schedPrec k n bits := by
    rw [mem_schedPrec]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨Or.inr rfl, le_rfl, hbase2N⟩))))))
  have hσ0 : σ' ⟨0, by omega⟩ = 1 := by
    have := hprec' ⟨schedBase0 n (revEdgesOfBits n bits).length, by omega⟩ ⟨0, by omega⟩ hr0_prec
    have := hprec' ⟨0, by omega⟩ ⟨1, by omega⟩ h01_prec
    have := hle2 ⟨1, by omega⟩
    omega
  have hσ1 : σ' ⟨1, by omega⟩ = 2 := by
    have := hprec' ⟨0, by omega⟩ ⟨1, by omega⟩ h01_prec
    have := hle2 ⟨1, by omega⟩
    omega
  have hσ2 : σ' ⟨2, by omega⟩ = 0 := by
    have := hprec' ⟨2, by omega⟩ ⟨schedBase1 k n (revEdgesOfBits n bits).length, by omega⟩ hs0_prec1
    have := hprec' ⟨schedBase1 k n (revEdgesOfBits n bits).length, by omega⟩ ⟨3, by omega⟩ hs0_prec2
    have := hle2 ⟨3, by omega⟩
    omega
  have hσ3 : σ' ⟨3, by omega⟩ = 2 := by
    have := hprec' ⟨2, by omega⟩ ⟨schedBase1 k n (revEdgesOfBits n bits).length, by omega⟩ hs0_prec1
    have := hprec' ⟨schedBase1 k n (revEdgesOfBits n bits).length, by omega⟩ ⟨3, by omega⟩ hs0_prec2
    have := hle2 ⟨3, by omega⟩
    omega
  have hσ4 : σ' ⟨4, by omega⟩ = 0 := by
    have := hprec' ⟨4, by omega⟩ ⟨5, by omega⟩ h45_prec
    have := hprec' ⟨5, by omega⟩ ⟨schedBase2 k n (revEdgesOfBits n bits).length, by omega⟩ hw0_prec
    have := hle2 ⟨schedBase2 k n (revEdgesOfBits n bits).length, by omega⟩
    omega
  have hσ5 : σ' ⟨5, by omega⟩ = 1 := by
    have := hprec' ⟨4, by omega⟩ ⟨5, by omega⟩ h45_prec
    have := hprec' ⟨5, by omega⟩ ⟨schedBase2 k n (revEdgesOfBits n bits).length, by omega⟩ hw0_prec
    have := hle2 ⟨schedBase2 k n (revEdgesOfBits n bits).length, by omega⟩
    omega
  refine ⟨fun t ht => by rw [show t = ⟨0, by omega⟩ from Fin.ext ht]; exact hσ0,
    fun t ht => by rw [show t = ⟨1, by omega⟩ from Fin.ext ht]; exact hσ1,
    fun t ht => by rw [show t = ⟨2, by omega⟩ from Fin.ext ht]; exact hσ2,
    fun t ht => by rw [show t = ⟨3, by omega⟩ from Fin.ext ht]; exact hσ3,
    fun t ht => by rw [show t = ⟨4, by omega⟩ from Fin.ext ht]; exact hσ4,
    fun t ht => by rw [show t = ⟨5, by omega⟩ from Fin.ext ht]; exact hσ5, ?_, ?_, ?_, ?_⟩
  · intro t h1 h2
    have hp : (t.1, 0) ∈ schedPrec k n bits := by
      rw [mem_schedPrec]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inl rfl⟩))))
    have := hprec' t ⟨0, by omega⟩ hp
    omega
  · intro t h1 h2
    have hp1 : (2, t.1) ∈ schedPrec k n bits := by
      rw [mem_schedPrec]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩)))))
    have hp2 : (t.1, 3) ∈ schedPrec k n bits := by
      rw [mem_schedPrec]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩))))))
    have := hprec' ⟨2, by omega⟩ t hp1
    have := hprec' t ⟨3, by omega⟩ hp2
    omega
  · intro t h1
    have htlt : t.1 < schedBase2 k n (revEdgesOfBits n bits).length + schedL2 k n := by omega
    have hp : (5, t.1) ∈ schedPrec k n bits := by
      rw [mem_schedPrec]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨Or.inr rfl, h1, htlt⟩))))))
    have := hprec' ⟨5, by omega⟩ t hp
    have := hle2 t
    omega
  · intro t h1 h2
    have hidx : t.1 - (6 + n) < (revEdgesOfBits n bits).length := by omega
    have hbd := revEdges_bounds (List.getElem_mem hidx)
    have hp : (6 + (revEdgesOfBits n bits)[t.1 - (6 + n)].1, t.1) ∈ schedPrec k n bits := by
      rw [mem_schedPrec]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t.1 - (6 + n), hidx, by omega, Or.inl rfl⟩)))
    have := hprec' ⟨6 + (revEdgesOfBits n bits)[t.1 - (6 + n)].1, by omega⟩ t hp
    omega

private theorem feasible_schedInstance_mp {k n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length)
    (hk : k ≤ n) (hkp : k.choose 2 ≤ (revEdgesOfBits n bits).length)
    (hfeas : PrecedenceConstrainedSchedulingTotalCompletionFeasible (schedInstance k n bits)) :
    MetaMathlibExt.Complexity.NPComplete.DensestKSubgraph.DensestKSubgraphFeasible
      (n, edgesOfBits n bits, k, k.choose 2) := by
  classical
  set e := (revEdgesOfBits n bits).length
  set b := schedB n e
  set l0 := schedL0 k n e
  set l1 := schedL1 k e
  set l2 := schedL2 k n
  set base0 := schedBase0 n e
  set base1 := schedBase1 k n e
  set base2 := schedBase2 k n e
  have hN : base2 + l2 = 3 * b := sched_total_eq hk hkp
  have hb_eq : b = n + e + 3 := rfl
  have hl0_eq : l0 = (n - k) + e + 1 := rfl
  have hl1_eq : l1 = (e - k.choose 2) + k + 1 := rfl
  have hl2_eq : l2 = n + k.choose 2 + 1 := rfl
  have hb0_eq : base0 = 6 + n + e := rfl
  have hb1_eq : base1 = base0 + l0 := rfl
  have hb2_eq : base2 = base1 + l1 := rfl
  have hlen : (schedInstance k n bits).1.length = 3 * b := List.length_replicate
  obtain ⟨σ, hcap, hprec, hsum⟩ := hfeas
  let σ' : Fin (3 * b) → ℕ := fun t => σ (t.cast hlen.symm)
  have h1 : ∀ l ∈ (schedInstance k n bits).1, l = 1 := fun _ hl => List.eq_of_mem_replicate hl
  have hcap' : ∀ u, (Finset.univ.filter fun t : Fin (3 * b) => σ' t = u).card ≤ b := by
    intro u
    have heq : (Finset.univ.filter fun t : Fin (3 * b) => σ' t = u).card =
        (running (schedInstance k n bits) σ u).card := by
      rw [running_eq_filter_eq h1]
      refine Finset.card_bij (fun t _ => t.cast hlen.symm) ?_ ?_ ?_
      · intro t ht; simpa [σ'] using ht
      · intro t₁ _ t₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro t ht; exact ⟨t.cast hlen, by simpa [σ'] using ht, by ext; rfl⟩
    rw [heq]
    exact hcap u
  have hsum' : (∑ t : Fin (3 * b), (σ' t + 1)) ≤ 6 * b := by
    have heq : (∑ t : Fin (3 * b), (σ' t + 1)) =
        ∑ t : Task (schedInstance k n bits),
          (σ t + taskLength (schedInstance k n bits) t) := by
      refine Finset.sum_bij (fun t _ => t.cast hlen.symm) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro t₁ _ t₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro t _; exact ⟨t.cast hlen, Finset.mem_univ _, by ext; rfl⟩
      · intro t _; rw [taskLength_schedInstance]
    rw [heq]
    exact hsum
  obtain ⟨hle2, hc0, hc1, hc2⟩ := three_slot_tight hcap' hsum'
  have hprec' : ∀ (u v : Fin (3 * b)),
      ((u : ℕ), (v : ℕ)) ∈ schedPrec k n bits → σ' u + 1 ≤ σ' v := by
    intro u v huv
    have hp := hprec (u.cast hlen.symm) (v.cast hlen.symm) huv
    rw [taskLength_schedInstance] at hp
    exact hp
  obtain ⟨hσ0, hσ1, hσ2, hσ3, hσ4, hσ5, hσr, hσs, hσw, hσe_ge1⟩ :=
    pin_tight_schedule hk hkp hle2 hprec'
  have hσr' : ∀ t : Fin (3 * b), base0 ≤ t.1 → t.1 < base1 → σ' t = 0 := hσr
  have hσs' : ∀ t : Fin (3 * b), base1 ≤ t.1 → t.1 < base2 → σ' t = 1 := hσs
  have hσw' : ∀ t : Fin (3 * b), base2 ≤ t.1 → σ' t = 2 := hσw
  have hσe_ge1' : ∀ t : Fin (3 * b), 6 + n ≤ t.1 → t.1 < base0 → 1 ≤ σ' t := hσe_ge1
  let V0 := Finset.univ.filter fun t : Fin (3 * b) => 6 ≤ t.1 ∧ t.1 < 6 + n ∧ σ' t = 0
  let P0 := Finset.univ.filter fun t : Fin (3 * b) =>
    t.1 = 2 ∨ t.1 = 4 ∨ (base0 ≤ t.1 ∧ t.1 < base1)
  have hslot0_eq : (Finset.univ.filter fun t : Fin (3 * b) => σ' t = 0) = V0 ∪ P0 := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, V0, P0]
    constructor
    · intro h0
      by_cases hlt6 : t.1 < 6
      · have : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 := by omega
        rcases this with h | h | h | h | h | h
        · have := hσ0 t h; omega
        · have := hσ1 t h; omega
        · exact Or.inr (Or.inl h)
        · have := hσ3 t h; omega
        · exact Or.inr (Or.inr (Or.inl h))
        · have := hσ5 t h; omega
      · by_cases hv : t.1 < 6 + n
        · exact Or.inl ⟨by omega, hv, h0⟩
        · by_cases he : t.1 < base0
          · have := hσe_ge1' t (by omega) he; omega
          · by_cases hr : t.1 < base1
            · exact Or.inr (Or.inr (Or.inr ⟨by omega, hr⟩))
            · by_cases hs : t.1 < base2
              · have := hσs' t (by omega) hs; omega
              · have := hσw' t (by omega); omega
    · rintro (⟨_, _, h0⟩ | h2 | h4 | ⟨h1, h2⟩)
      · exact h0
      · exact hσ2 t h2
      · exact hσ4 t h4
      · exact hσr' t h1 h2
  have hP0_card : P0.card = 2 + l0 := by
    have heq : P0.card = ({2, 4} ∪ Finset.Ico base0 base1 : Finset ℕ).card := by
      refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
      · intro t ht
        simp only [P0, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico]
        rcases ht with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · intro t₁ _ t₂ _ h; exact Fin.ext h
      · intro x hx
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Ico] at hx
        refine ⟨⟨x, by omega⟩, ?_, rfl⟩
        simp only [P0, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    rw [heq, Finset.card_union_of_disjoint]
    · rw [Finset.card_pair (by decide), Nat.card_Ico]; omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      simp only [Finset.mem_Ico] at hx2
      omega
  have hdisj0 : Disjoint V0 P0 := Finset.disjoint_filter.mpr fun t _ h1 h2 => by omega
  have hV0_card : V0.card = k := by
    rw [hslot0_eq, Finset.card_union_of_disjoint hdisj0, hP0_card] at hc0
    omega
  let E2 := Finset.univ.filter fun t : Fin (3 * b) => 6 + n ≤ t.1 ∧ t.1 < base0 ∧ σ' t = 2
  let P2 := Finset.univ.filter fun t : Fin (3 * b) =>
    t.1 = 1 ∨ t.1 = 3 ∨ base2 ≤ t.1
  have hsub2 : E2 ∪ P2 ⊆ Finset.univ.filter fun t : Fin (3 * b) => σ' t = 2 := by
    intro t ht
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, E2, P2] at ht ⊢
    rcases ht with ⟨_, _, h2⟩ | h1 | h3 | hw
    · exact h2
    · exact hσ1 t h1
    · exact hσ3 t h3
    · exact hσw' t hw
  have hP2_card : P2.card = 2 + l2 := by
    have heq : P2.card = ({1, 3} ∪ Finset.Ico base2 (3 * b) : Finset ℕ).card := by
      refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
      · intro t ht
        simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico]
        rcases ht with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨h, t.2⟩
      · intro t₁ _ t₂ _ h; exact Fin.ext h
      · intro x hx
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Ico] at hx
        refine ⟨⟨x, by omega⟩, ?_, rfl⟩
        simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with (h | h) | ⟨h1, _⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h1)
    rw [heq, Finset.card_union_of_disjoint]
    · rw [Finset.card_pair (by decide), Nat.card_Ico]; omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      simp only [Finset.mem_Ico] at hx2
      omega
  have hdisj2 : Disjoint E2 P2 := Finset.disjoint_filter.mpr fun t _ h1 h2 => by omega
  have hE2_le : E2.card ≤ e - k.choose 2 := by
    have := Finset.card_le_card hsub2
    rw [Finset.card_union_of_disjoint hdisj2, hP2_card, hc2] at this
    omega
  let E1 := Finset.univ.filter fun t : Fin (3 * b) => 6 + n ≤ t.1 ∧ t.1 < base0 ∧ σ' t = 1
  have hE12_card : E1.card + E2.card = e := by
    have hdisj : Disjoint E1 E2 := Finset.disjoint_filter.mpr fun t _ h1 h2 => by omega
    rw [← Finset.card_union_of_disjoint hdisj]
    have heq : (E1 ∪ E2).card = (Finset.Ico (6 + n) base0).card := by
      refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, E1, E2] at ht
        simp only [Finset.mem_Ico]
        rcases ht with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact ⟨h1, h2⟩
      · intro t₁ _ t₂ _ h; exact Fin.ext h
      · intro x hx
        simp only [Finset.mem_Ico] at hx
        have hge1 := hσe_ge1' ⟨x, by omega⟩ hx.1 hx.2
        have hle := hle2 ⟨x, by omega⟩
        refine ⟨⟨x, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, E1, E2]
        by_cases h1 : σ' ⟨x, by omega⟩ = 1
        · exact Or.inl ⟨hx.1, hx.2, h1⟩
        · exact Or.inr ⟨hx.1, hx.2, by omega⟩
    rw [heq, Nat.card_Ico]
    omega
  have hE1_ge : k.choose 2 ≤ E1.card := by omega
  let S : Finset ℕ := V0.image fun t => t.1 - 6
  have hS_lt : ∀ v ∈ S, v < n := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
    simp only [V0, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    omega
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injOn, hV0_card]
    intro t₁ ht₁ t₂ ht₂ h
    simp only [Finset.mem_coe, V0, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    dsimp only at h
    exact Fin.ext (by omega)
  let es' := (edgesOfBits n bits).filter fun p => p.1 ∈ S && p.2 ∈ S
  refine ⟨S, hS_lt, hS_card, es', List.filter_sublist, ?_, ?_⟩
  · have hnd : es'.Nodup := (edgesOfBits_nodup n bits).sublist List.filter_sublist
    rw [← List.toFinset_card_of_nodup hnd]
    refine hE1_ge.trans ?_
    refine Finset.card_le_card_of_injOn
      (fun t => if h : t.1 - (6 + n) < (revEdgesOfBits n bits).length
        then (revEdgesOfBits n bits)[t.1 - (6 + n)] else (0, 0))
      ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, E1, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hidx : t.1 - (6 + n) < (revEdgesOfBits n bits).length := by omega
      dsimp only
      rw [dite_eq_left hidx, Finset.mem_coe, List.mem_toFinset]
      have hmem_rev := List.getElem_mem hidx
      have hbd := revEdges_bounds hmem_rev
      have hmem_ed : (revEdgesOfBits n bits)[t.1 - (6 + n)] ∈ edgesOfBits n bits :=
        List.mem_reverse.mp (revEdges_eq_reverse hb ▸ hmem_rev)
      set u := (revEdgesOfBits n bits)[t.1 - (6 + n)].1
      set v := (revEdgesOfBits n bits)[t.1 - (6 + n)].2
      have hp1 : (6 + u, t.1) ∈ schedPrec k n bits := by
        rw [mem_schedPrec]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t.1 - (6 + n), hidx, by omega, Or.inl rfl⟩)))
      have hp2 : (6 + v, t.1) ∈ schedPrec k n bits := by
        rw [mem_schedPrec]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t.1 - (6 + n), hidx, by omega, Or.inr rfl⟩)))
      have hu_lt : 6 + u < 3 * b := by omega
      have hv_lt : 6 + v < 3 * b := by omega
      have hs1 : σ' ⟨6 + u, hu_lt⟩ = 0 := by
        have := hprec' ⟨6 + u, hu_lt⟩ t hp1; omega
      have hs2 : σ' ⟨6 + v, hv_lt⟩ = 0 := by
        have := hprec' ⟨6 + v, hv_lt⟩ t hp2; omega
      have hv1 : u ∈ S :=
        Finset.mem_image.mpr ⟨⟨6 + u, hu_lt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨show 6 ≤ 6 + u by omega, show 6 + u < 6 + n by omega, hs1⟩⟩,
          show 6 + u - 6 = u by omega⟩
      have hv2 : v ∈ S :=
        Finset.mem_image.mpr ⟨⟨6 + v, hv_lt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨show 6 ≤ 6 + v by omega, show 6 + v < 6 + n by omega, hs2⟩⟩,
          show 6 + v - 6 = v by omega⟩
      exact List.mem_filter.mpr ⟨hmem_ed, by simp [u, v, hv1, hv2]⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe, E1, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      have h1 : t₁.1 - (6 + n) < (revEdgesOfBits n bits).length := by omega
      have h2 : t₂.1 - (6 + n) < (revEdgesOfBits n bits).length := by omega
      dsimp only at heq
      rw [dite_eq_left h1, dite_eq_left h2] at heq
      have hidx_eq := (List.Nodup.getElem_inj_iff (revEdges_nodup n bits)).mp heq
      exact Fin.ext (by omega)
  · intro p hp
    simpa [es'] using (List.mem_filter.mp hp).2

/-- Explicit 3-slot schedule from a clique vertex set `S` on `revEs`. -/
private def cliqueSchedRaw (k n : ℕ) (revEs : List (ℕ × ℕ)) (S : Finset ℕ) (x : ℕ) : ℕ :=
  let e := revEs.length
  if x = 0 then 1
  else if x = 1 then 2
  else if x = 2 then 0
  else if x = 3 then 2
  else if x = 4 then 0
  else if x = 5 then 1
  else if hv : x < 6 + n then if (x - 6) ∈ S then 0 else 1
  else if he : x < schedBase0 n e then
    let p := revEs[x - (6 + n)]'(by simp only [schedBase0] at he; omega)
    if p.1 ∈ S ∧ p.2 ∈ S then 1 else 2
  else if x < schedBase1 k n e then 0
  else if x < schedBase2 k n e then 1
  else 2

private theorem cliqueSchedRaw_le2 (k n : ℕ) (revEs : List (ℕ × ℕ)) (S : Finset ℕ) (x : ℕ) :
    cliqueSchedRaw k n revEs S x ≤ 2 := by
  unfold cliqueSchedRaw
  dsimp only
  split_ifs <;> omega

private theorem cliqueSchedRaw_v (k n : ℕ) (revEs : List (ℕ × ℕ)) (S : Finset ℕ) {x : ℕ}
    (h1 : 6 ≤ x) (h2 : x < 6 + n) :
    cliqueSchedRaw k n revEs S x = if (x - 6) ∈ S then 0 else 1 := by
  unfold cliqueSchedRaw
  dsimp only
  split_ifs <;> omega

private theorem cliqueSchedRaw_e (k n : ℕ) (revEs : List (ℕ × ℕ)) (S : Finset ℕ) {x : ℕ}
    (h1 : 6 + n ≤ x) (h2 : x < schedBase0 n revEs.length) :
    cliqueSchedRaw k n revEs S x =
      if ∃ h : x - (6 + n) < revEs.length,
          (revEs[x - (6 + n)]'h).1 ∈ S ∧ (revEs[x - (6 + n)]'h).2 ∈ S
      then 1 else 2 := by
  have hidx : x - (6 + n) < revEs.length := by simp only [schedBase0] at h2; omega
  unfold cliqueSchedRaw
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left h2]
  by_cases hES : (revEs[x - (6 + n)]'hidx).1 ∈ S ∧ (revEs[x - (6 + n)]'hidx).2 ∈ S
  · rw [ite_eq_left hES, ite_eq_left ⟨hidx, hES⟩]
  · rw [ite_eq_right hES, ite_eq_right fun ⟨_, h⟩ => hES h]

private theorem cliqueSchedRaw_r (k n : ℕ) (revEs : List (ℕ × ℕ)) (S : Finset ℕ) {x : ℕ}
    (h1 : schedBase0 n revEs.length ≤ x) (h2 : x < schedBase1 k n revEs.length) :
    cliqueSchedRaw k n revEs S x = 0 := by
  have hge : 6 + n ≤ x := by simp only [schedBase0] at h1; omega
  unfold cliqueSchedRaw
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left h2]

private theorem cliqueSchedRaw_s (k n : ℕ) (revEs : List (ℕ × ℕ)) (S : Finset ℕ) {x : ℕ}
    (h1 : schedBase1 k n revEs.length ≤ x) (h2 : x < schedBase2 k n revEs.length) :
    cliqueSchedRaw k n revEs S x = 1 := by
  have hge0 : schedBase0 n revEs.length ≤ x := by simp only [schedBase1] at h1; omega
  have hge : 6 + n ≤ x := by simp only [schedBase0] at hge0; omega
  unfold cliqueSchedRaw
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

private theorem cliqueSchedRaw_w (k n : ℕ) (revEs : List (ℕ × ℕ)) (S : Finset ℕ) {x : ℕ}
    (h1 : schedBase2 k n revEs.length ≤ x) :
    cliqueSchedRaw k n revEs S x = 2 := by
  have hge1 : schedBase1 k n revEs.length ≤ x := by simp only [schedBase2] at h1; omega
  have hge0 : schedBase0 n revEs.length ≤ x := by simp only [schedBase1] at hge1; omega
  have hge : 6 + n ≤ x := by simp only [schedBase0] at hge0; omega
  unfold cliqueSchedRaw
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

private theorem cliqueSchedRaw_slot_cards {k n : ℕ} {revEs : List (ℕ × ℕ)} {S : Finset ℕ}
    (hk : k ≤ n) (hkp : k.choose 2 ≤ revEs.length)
    (hV_in : ((Finset.Ico 6 (6 + n)).filter fun x => (x - 6) ∈ S).card = k)
    (hE_in : ((Finset.Ico (6 + n) (schedBase0 n revEs.length)).filter fun x =>
      ∃ h : x - (6 + n) < revEs.length,
        (revEs[x - (6 + n)]'h).1 ∈ S ∧ (revEs[x - (6 + n)]'h).2 ∈ S).card = k.choose 2) :
    let b := schedB n revEs.length
    ((Finset.range (3 * b)).filter fun x => cliqueSchedRaw k n revEs S x = 0).card = b ∧
    ((Finset.range (3 * b)).filter fun x => cliqueSchedRaw k n revEs S x = 1).card = b ∧
    ((Finset.range (3 * b)).filter fun x => cliqueSchedRaw k n revEs S x = 2).card = b := by
  classical
  set e := revEs.length
  set b := schedB n e
  set l0 := schedL0 k n e
  set l1 := schedL1 k e
  set l2 := schedL2 k n
  set base0 := schedBase0 n e
  set base1 := schedBase1 k n e
  set base2 := schedBase2 k n e
  have hN : base2 + l2 = 3 * b := sched_total_eq hk hkp
  have hb_eq : b = n + e + 3 := rfl
  have hl0_eq : l0 = (n - k) + e + 1 := rfl
  have hl1_eq : l1 = (e - k.choose 2) + k + 1 := rfl
  have hl2_eq : l2 = n + k.choose 2 + 1 := rfl
  have hb0_eq : base0 = 6 + n + e := rfl
  have hb1_eq : base1 = base0 + l0 := rfl
  have hb2_eq : base2 = base1 + l1 := rfl
  let edgeIn : ℕ → Prop := fun x =>
    ∃ h : x - (6 + n) < revEs.length, (revEs[x - (6 + n)]'h).1 ∈ S ∧ (revEs[x - (6 + n)]'h).2 ∈ S
  have hV_out : ((Finset.Ico 6 (6 + n)).filter fun x => (x - 6) ∉ S).card = n - k := by
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.Ico 6 (6 + n))
      (fun x => (x - 6) ∈ S)
    rw [hV_in, Nat.card_Ico] at htot
    omega
  have hE_out : ((Finset.Ico (6 + n) base0).filter fun x => ¬ edgeIn x).card = e - k.choose 2 := by
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.Ico (6 + n) base0) edgeIn
    rw [hE_in, Nat.card_Ico] at htot
    omega
  let σRaw := cliqueSchedRaw k n revEs S
  have hσ0_val : σRaw 0 = 1 := rfl
  have hσ1_val : σRaw 1 = 2 := rfl
  have hσ2_val : σRaw 2 = 0 := rfl
  have hσ3_val : σRaw 3 = 2 := rfl
  have hσ4_val : σRaw 4 = 0 := rfl
  have hσ5_val : σRaw 5 = 1 := rfl
  have hσ_v : ∀ x, 6 ≤ x → x < 6 + n → σRaw x = if (x - 6) ∈ S then 0 else 1 :=
    fun _ h1 h2 => cliqueSchedRaw_v k n revEs S h1 h2
  have hσ_e : ∀ x, 6 + n ≤ x → x < base0 → σRaw x = if edgeIn x then 1 else 2 :=
    fun _ h1 h2 => cliqueSchedRaw_e k n revEs S h1 h2
  have hσ_r : ∀ x, base0 ≤ x → x < base1 → σRaw x = 0 :=
    fun _ h1 h2 => cliqueSchedRaw_r k n revEs S h1 h2
  have hσ_s : ∀ x, base1 ≤ x → x < base2 → σRaw x = 1 :=
    fun _ h1 h2 => cliqueSchedRaw_s k n revEs S h1 h2
  have hσ_w : ∀ x, base2 ≤ x → σRaw x = 2 :=
    fun _ h1 => cliqueSchedRaw_w k n revEs S h1
  refine ⟨?_, ?_, ?_⟩
  · have hset : ((Finset.range (3 * b)).filter fun x => σRaw x = 0) =
        ({2, 4} ∪ ((Finset.Ico 6 (6 + n)).filter fun x => (x - 6) ∈ S)) ∪
          Finset.Ico base0 base1 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Ico]
      constructor
      · rintro ⟨hx, h0⟩
        by_cases hlt6 : x < 6
        · have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · exact Or.inl (Or.inl (Or.inl rfl))
          · omega
          · exact Or.inl (Or.inl (Or.inr rfl))
          · omega
        · by_cases hv : x < 6 + n
          · rw [hσ_v x (by omega) hv] at h0
            split_ifs at h0 with hS'
            exact Or.inl (Or.inr ⟨⟨by omega, hv⟩, hS'⟩)
          · by_cases he : x < base0
            · rw [hσ_e x (by omega) he] at h0; split_ifs at h0
            · by_cases hr : x < base1
              · exact Or.inr ⟨by omega, hr⟩
              · by_cases hs : x < base2
                · rw [hσ_s x (by omega) hs] at h0; omega
                · rw [hσ_w x (by omega)] at h0; omega
      · rintro (((rfl | rfl) | ⟨⟨h1, h2⟩, hS'⟩) | ⟨h1, h2⟩)
        · exact ⟨by omega, hσ2_val⟩
        · exact ⟨by omega, hσ4_val⟩
        · exact ⟨by omega, by rw [hσ_v x h1 h2, ite_eq_left hS']⟩
        · exact ⟨by omega, hσ_r x h1 h2⟩
    rw [hset, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_pair (by decide), hV_in, Nat.card_Ico]
    · omega
    · rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      simp only [Finset.mem_filter, Finset.mem_Ico] at h2; omega
    · rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_Ico] at h1 h2; omega
  · let E1s := (Finset.Ico (6 + n) base0).filter edgeIn
    let V1s := (Finset.Ico 6 (6 + n)).filter fun x => (x - 6) ∉ S
    have hset : ((Finset.range (3 * b)).filter fun x => σRaw x = 1) =
        (({0, 5} ∪ V1s) ∪ E1s) ∪ Finset.Ico base1 base2 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Ico, V1s, E1s]
      constructor
      · rintro ⟨hx, h1⟩
        by_cases hlt6 : x < 6
        · have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
          · omega
          · omega
          · omega
          · omega
          · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
        · by_cases hv : x < 6 + n
          · rw [hσ_v x (by omega) hv] at h1
            split_ifs at h1 with hS'
            exact Or.inl (Or.inl (Or.inr ⟨⟨by omega, hv⟩, hS'⟩))
          · by_cases he : x < base0
            · rw [hσ_e x (by omega) he] at h1
              by_cases hES : edgeIn x
              · exact Or.inl (Or.inr ⟨⟨by omega, he⟩, hES⟩)
              · rw [ite_eq_right hES] at h1; omega
            · by_cases hr : x < base1
              · rw [hσ_r x (by omega) hr] at h1; omega
              · by_cases hs : x < base2
                · exact Or.inr ⟨by omega, hs⟩
                · rw [hσ_w x (by omega)] at h1; omega
      · rintro ((((rfl | rfl) | ⟨⟨h1, h2⟩, hS'⟩) | ⟨⟨h1, h2⟩, hES⟩) | ⟨h1, h2⟩)
        · exact ⟨by omega, hσ0_val⟩
        · exact ⟨by omega, hσ5_val⟩
        · exact ⟨by omega, by rw [hσ_v x h1 h2, ite_eq_right hS']⟩
        · exact ⟨by omega, by rw [hσ_e x h1 h2, ite_eq_left hES]⟩
        · exact ⟨by omega, hσ_s x h1 h2⟩
    have hd1 : Disjoint ({0, 5} : Finset ℕ) V1s := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1; omega
    have hd2 : Disjoint ({0, 5} ∪ V1s) E1s := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have h2' := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
      rcases Finset.mem_union.mp h1 with h1 | h1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1; omega
      · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2; omega
    have hd3 : Disjoint (({0, 5} ∪ V1s) ∪ E1s) (Finset.Ico base1 base2) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have h2' := (Finset.mem_Ico.mp h2).1
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_union.mp h1 with h1 | h1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1; omega
        · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2; omega
      · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2; omega
    rw [hset, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, Finset.card_pair (by decide), hV_out, hE_in, Nat.card_Ico]
    omega
  · let E2s := (Finset.Ico (6 + n) base0).filter fun x => ¬ edgeIn x
    have hset : ((Finset.range (3 * b)).filter fun x => σRaw x = 2) =
        ({1, 3} ∪ E2s) ∪ Finset.Ico base2 (3 * b) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Ico, E2s]
      constructor
      · rintro ⟨hx, h2⟩
        by_cases hlt6 : x < 6
        · have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · exact Or.inl (Or.inl (Or.inl rfl))
          · omega
          · exact Or.inl (Or.inl (Or.inr rfl))
          · omega
          · omega
        · by_cases hv : x < 6 + n
          · rw [hσ_v x (by omega) hv] at h2; split_ifs at h2; omega
          · by_cases he : x < base0
            · rw [hσ_e x (by omega) he] at h2
              by_cases hES : edgeIn x
              · rw [ite_eq_left hES] at h2; omega
              · exact Or.inl (Or.inr ⟨⟨by omega, he⟩, hES⟩)
            · by_cases hr : x < base1
              · rw [hσ_r x (by omega) hr] at h2; omega
              · by_cases hs : x < base2
                · rw [hσ_s x (by omega) hs] at h2; omega
                · exact Or.inr ⟨by omega, hx⟩
      · rintro (((rfl | rfl) | ⟨⟨h1, h2⟩, hnot⟩) | ⟨h1, h2⟩)
        · exact ⟨by omega, hσ1_val⟩
        · exact ⟨by omega, hσ3_val⟩
        · exact ⟨by omega, by rw [hσ_e x h1 h2, ite_eq_right hnot]⟩
        · exact ⟨by omega, hσ_w x h1⟩
    have hd1 : Disjoint ({1, 3} : Finset ℕ) E2s := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1; omega
    have hd2 : Disjoint ({1, 3} ∪ E2s) (Finset.Ico base2 (3 * b)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have h2' := (Finset.mem_Ico.mp h2).1
      rcases Finset.mem_union.mp h1 with h1 | h1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1; omega
      · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2; omega
    rw [hset, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_pair (by decide), hE_out, Nat.card_Ico]
    omega

private theorem feasible_schedInstance_mpr {k n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length)
    (hk : k ≤ n) (hkp : k.choose 2 ≤ (revEdgesOfBits n bits).length)
    (hdk : MetaMathlibExt.Complexity.NPComplete.DensestKSubgraph.DensestKSubgraphFeasible
      (n, edgesOfBits n bits, k, k.choose 2)) :
    PrecedenceConstrainedSchedulingTotalCompletionFeasible (schedInstance k n bits) := by
  classical
  set revEs := revEdgesOfBits n bits
  set e := revEs.length
  set b := schedB n e
  set l0 := schedL0 k n e
  set l1 := schedL1 k e
  set l2 := schedL2 k n
  set base0 := schedBase0 n e
  set base1 := schedBase1 k n e
  set base2 := schedBase2 k n e
  have hN : base2 + l2 = 3 * b := sched_total_eq hk hkp
  have hb_eq : b = n + e + 3 := rfl
  have hl0_eq : l0 = (n - k) + e + 1 := rfl
  have hl1_eq : l1 = (e - k.choose 2) + k + 1 := rfl
  have hl2_eq : l2 = n + k.choose 2 + 1 := rfl
  have hb0_eq : base0 = 6 + n + e := rfl
  have hb1_eq : base1 = base0 + l0 := rfl
  have hb2_eq : base2 = base1 + l1 := rfl
  have hlen : (schedInstance k n bits).1.length = 3 * b := List.length_replicate
  obtain ⟨S, hSn, hSc, es', hsub, hkp_le, hS⟩ := hdk
  let induced := revEs.filter fun p => p.1 ∈ S && p.2 ∈ S
  have hind_nodup : induced.Nodup := (revEdges_nodup n bits).sublist List.filter_sublist
  have hind_ge : k.choose 2 ≤ induced.length := by
    have hsub_to : es'.toFinset ⊆ induced.toFinset := by
      intro p hp
      have hp' : p ∈ es' := List.mem_toFinset.mp hp
      have hm : p ∈ revEs := by
        change p ∈ revEdgesOfBits n bits
        rw [revEdges_eq_reverse hb, List.mem_reverse]
        exact hsub.subset hp'
      have hps := hS p hp'
      simp [induced, hm, hps.1, hps.2]
    have hnd_es' : es'.Nodup := (edgesOfBits_nodup n bits).sublist hsub
    calc k.choose 2 ≤ es'.length := hkp_le
      _ = es'.toFinset.card := (List.toFinset_card_of_nodup hnd_es').symm
      _ ≤ induced.toFinset.card := Finset.card_le_card hsub_to
      _ = induced.length := List.toFinset_card_of_nodup hind_nodup
  have hind_le : induced.length ≤ k.choose 2 := by
    let f : ℕ × ℕ → Finset ℕ := fun p => {p.1, p.2}
    have hinj : Set.InjOn f (induced.toFinset : Set (ℕ × ℕ)) := by
      intro a ha b hb' hab
      have hia := revEdges_bounds (List.filter_sublist.subset (List.mem_toFinset.mp ha))
      have hib := revEdges_bounds (List.filter_sublist.subset (List.mem_toFinset.mp hb'))
      have h1 : a.1 = b.1 ∨ a.1 = b.2 := by
        have : a.1 ∈ f b := hab ▸ by simp [f]
        simpa [f] using this
      have h2 : a.2 = b.1 ∨ a.2 = b.2 := by
        have : a.2 ∈ f b := hab ▸ by simp [f]
        simpa [f] using this
      exact Prod.ext (by omega) (by omega)
    have hsub_p : induced.toFinset.image f ⊆ S.powersetCard 2 := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have hpm := List.mem_filter.mp (List.mem_toFinset.mp hp)
      have hbd := revEdges_bounds hpm.1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpm
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_eq_two.mpr ⟨p.1, p.2, by omega, rfl⟩⟩
      simp [f, Finset.insert_subset_iff, hpm.2.1, hpm.2.2]
    calc induced.length = induced.toFinset.card := (List.toFinset_card_of_nodup hind_nodup).symm
      _ = (induced.toFinset.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (S.powersetCard 2).card := Finset.card_le_card hsub_p
      _ = k.choose 2 := by rw [Finset.card_powersetCard, hSc]
  have hind_eq : induced.length = k.choose 2 := le_antisymm hind_le hind_ge
  let σRaw := cliqueSchedRaw k n revEs S
  let σ : Task (schedInstance k n bits) → ℕ := fun t => σRaw t.1
  have h1 : ∀ l ∈ (schedInstance k n bits).1, l = 1 := fun _ hl => List.eq_of_mem_replicate hl
  have hslot_card (u : ℕ) :
      (running (schedInstance k n bits) σ u).card =
        ((Finset.range (3 * b)).filter fun x => σRaw x = u).card := by
    rw [running_eq_filter_eq h1]
    refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlen ▸ t.2), ht⟩
    · intro t₁ _ t₂ _ h; exact Fin.ext h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      exact ⟨⟨x, hlen.symm ▸ hx.1⟩, by simpa [σ] using hx.2, rfl⟩
  have hV_in : ((Finset.Ico 6 (6 + n)).filter fun x => (x - 6) ∈ S).card = k := by
    have heq : ((Finset.Ico 6 (6 + n)).filter fun x => (x - 6) ∈ S).card = S.card := by
      refine Finset.card_bij (fun x _ => x - 6) ?_ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro x₁ hx₁ x₂ hx₂ h
        have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx₁).1).1
        have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx₂).1).1
        omega
      · intro v hv
        exact ⟨v + 6, Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by have := hSn v hv; omega⟩, by simpa using hv⟩,
          by omega⟩
    rw [heq, hSc]
  have hV_out : ((Finset.Ico 6 (6 + n)).filter fun x => (x - 6) ∉ S).card = n - k := by
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.Ico 6 (6 + n))
      (fun x => (x - 6) ∈ S)
    rw [hV_in, Nat.card_Ico] at htot
    omega
  let edgeIn : ℕ → Prop := fun x =>
    ∃ h : x - (6 + n) < revEs.length, (revEs[x - (6 + n)]'h).1 ∈ S ∧ (revEs[x - (6 + n)]'h).2 ∈ S
  have hE_in : ((Finset.Ico (6 + n) base0).filter edgeIn).card = k.choose 2 := by
    have heq : ((Finset.Ico (6 + n) base0).filter edgeIn).card = induced.toFinset.card := by
      refine Finset.card_bij
        (fun x _ => if h : x - (6 + n) < revEs.length then revEs[x - (6 + n)] else (0, 0))
        ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_Ico, edgeIn] at hx
        obtain ⟨⟨hx1, hx2⟩, ⟨hidx, h1, h2⟩⟩ := hx
        rw [dite_eq_left hidx, List.mem_toFinset]
        exact List.mem_filter.mpr ⟨List.getElem_mem hidx, by simp [h1, h2]⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
        have h1 : x₁ - (6 + n) < revEs.length := by omega
        have h2 : x₂ - (6 + n) < revEs.length := by omega
        rw [dite_eq_left h1, dite_eq_left h2] at heq
        have := (List.Nodup.getElem_inj_iff (revEdges_nodup n bits)).mp heq
        omega
      · intro p hp
        have hpm := List.mem_filter.mp (List.mem_toFinset.mp hp)
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hpm.1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpm
        refine ⟨6 + n + idx, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Ico, edgeIn]
          exact ⟨⟨by omega, by omega⟩, ⟨by simpa using hidx, by simpa using hpm.2⟩⟩
        · rw [dite_eq_left (by simpa using hidx)]
          simp
    rw [heq, List.toFinset_card_of_nodup hind_nodup, hind_eq]
  have hσ0_val : σRaw 0 = 1 := rfl
  have hσ1_val : σRaw 1 = 2 := rfl
  have hσ2_val : σRaw 2 = 0 := rfl
  have hσ3_val : σRaw 3 = 2 := rfl
  have hσ4_val : σRaw 4 = 0 := rfl
  have hσ5_val : σRaw 5 = 1 := rfl
  have hσ_v : ∀ x, 6 ≤ x → x < 6 + n → σRaw x = if (x - 6) ∈ S then 0 else 1 :=
    fun _ h1 h2 => cliqueSchedRaw_v k n revEs S h1 h2
  have hσ_e : ∀ x, 6 + n ≤ x → x < base0 → σRaw x = if edgeIn x then 1 else 2 :=
    fun _ h1 h2 => cliqueSchedRaw_e k n revEs S h1 h2
  have hσ_r : ∀ x, base0 ≤ x → x < base1 → σRaw x = 0 :=
    fun _ h1 h2 => cliqueSchedRaw_r k n revEs S h1 h2
  have hσ_s : ∀ x, base1 ≤ x → x < base2 → σRaw x = 1 :=
    fun _ h1 h2 => cliqueSchedRaw_s k n revEs S h1 h2
  have hσ_w : ∀ x, base2 ≤ x → σRaw x = 2 :=
    fun _ h1 => cliqueSchedRaw_w k n revEs S h1
  obtain ⟨hc0, hc1, hc2⟩ := cliqueSchedRaw_slot_cards hk hkp hV_in hE_in
  have hσ_le2 : ∀ x, σRaw x ≤ 2 := cliqueSchedRaw_le2 k n revEs S
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro u
    rw [hslot_card u]
    change _ ≤ b
    rcases u with _ | _ | _ | u
    · exact hc0.le
    · exact hc1.le
    · exact hc2.le
    · rw [Finset.filter_false_of_mem fun x _ => by have := hσ_le2 x; omega]
      simp
  · intro t₁ t₂ hprec
    rw [taskLength_schedInstance]
    change ((t₁ : ℕ), (t₂ : ℕ)) ∈ schedPrec k n bits at hprec
    rw [mem_schedPrec] at hprec
    rcases hprec with h | h | h | ⟨idx, hidx, hq, hp⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      change σRaw t₁.1 + 1 ≤ σRaw t₂.1; rw [h1, h2, hσ0_val, hσ1_val]
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      change σRaw t₁.1 + 1 ≤ σRaw t₂.1; rw [h1, h2, hσ2_val, hσ3_val]; omega
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      change σRaw t₁.1 + 1 ≤ σRaw t₂.1; rw [h1, h2, hσ4_val, hσ5_val]
    · have hbd := revEdges_bounds (List.getElem_mem hidx)
      have hidx' : idx < e := hidx
      have hv_lt : (t₁ : ℕ) < 6 + n := by rcases hp with hp | hp <;> omega
      have hv_ge : 6 ≤ (t₁ : ℕ) := by rcases hp with hp | hp <;> omega
      change σRaw t₁.1 + 1 ≤ σRaw t₂.1
      rw [hσ_v t₁.1 hv_ge hv_lt, hσ_e t₂.1 (by omega) (by omega)]
      by_cases hS1 : (t₁.1 - 6) ∈ S
      · rw [ite_eq_left hS1]; by_cases hES : edgeIn t₂.1
        · rw [ite_eq_left hES]
        · rw [ite_eq_right hES]; omega
      · rw [ite_eq_right hS1]; by_cases hES : edgeIn t₂.1
        · exfalso
          obtain ⟨_, hE1, hE2⟩ := hES
          have hidx_eq : t₂.1 - (6 + n) = idx := by omega
          rcases hp with hp | hp
          · exact hS1 (by dsimp only at hp; rw [hp]; simpa [hidx_eq] using hE1)
          · exact hS1 (by dsimp only at hp; rw [hp]; simpa [hidx_eq] using hE2)
        · rw [ite_eq_right hES]
    · dsimp only at h1 h2 h3
      change σRaw t₁.1 + 1 ≤ σRaw t₂.1
      rw [hσ_r t₁.1 h1 h2]
      rcases h3 with h3 | h3
      · rw [h3, hσ0_val]
      · rw [h3, hσ1_val]; omega
    · dsimp only at h1 h2 h3
      change σRaw t₁.1 + 1 ≤ σRaw t₂.1
      rw [h1, hσ2_val, hσ_s t₂.1 h2 h3]
    · dsimp only at h1 h2 h3
      change σRaw t₁.1 + 1 ≤ σRaw t₂.1
      rw [hσ_s t₁.1 h1 h2, h3, hσ3_val]
    · dsimp only at h1 h2 h3
      change σRaw t₁.1 + 1 ≤ σRaw t₂.1
      rw [hσ_w t₂.1 h2]
      rcases h1 with h1 | h1
      · rw [h1, hσ4_val]; omega
      · rw [h1, hσ5_val]
  · have hsum_eq : (∑ t : Task (schedInstance k n bits),
        (σ t + taskLength (schedInstance k n bits) t)) =
        ∑ x ∈ Finset.range (3 * b), (σRaw x + 1) := by
      refine Finset.sum_bij (fun t _ => t.1) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_range.mpr (hlen ▸ t.2)
      · intro t₁ _ t₂ _ h; exact Fin.ext h
      · intro x hx
        exact ⟨⟨x, hlen.symm ▸ Finset.mem_range.mp hx⟩, Finset.mem_univ _, rfl⟩
      · intro t _; rw [taskLength_schedInstance]
    rw [hsum_eq]
    have hpart : ∀ x, σRaw x + 1 =
        (if σRaw x = 0 then 1 else 0) + (if σRaw x = 1 then 2 else 0) +
        (if σRaw x = 2 then 3 else 0) := by
      intro x; have := hσ_le2 x; split_ifs <;> omega
    simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul]
    rw [hc0, hc1, hc2]
    change b * 1 + b * 2 + b * 3 ≤ 6 * b
    omega

private theorem feasible_schedInstance_iff {k n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length)
    (hk : k ≤ n) (hkp : k.choose 2 ≤ (revEdgesOfBits n bits).length) :
    PrecedenceConstrainedSchedulingTotalCompletionFeasible (schedInstance k n bits) ↔
      ∃ s, (toGraph n bits).IsNClique k s := by
  rw [← Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.feasible_edges_iff hb]
  exact ⟨feasible_schedInstance_mp hb hk hkp, feasible_schedInstance_mpr hb hk hkp⟩

private theorem cliqueDec_eq_schedDec (x : List Bool) :
    cliqueDec x = unitPrecedenceParallelBatchingTotalCompletionDec (cliqueToSched x) := by
  classical
  have hfalse : unitPrecedenceParallelBatchingTotalCompletionDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    rw [cliqueToSched, hx, hfalse]
    exact kgDec_of_decodeKG_eq_none hx
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    rw [cliqueToSched, hx]
    rw [decodeKG_eq_some_iff] at hx
    subst x
    apply Bool.eq_iff_iff.mpr
    change kgDec _ _ = true ↔ _
    rw [kgDec_encodeKG_eq_true]
    by_cases hvalid : bits.length = (pairs n).length ∧ k ≤ n ∧ k.choose 2 ≤ bits.count true
    · obtain ⟨hb, hk, hkp⟩ := hvalid
      have hkp' : k.choose 2 ≤ (revEdgesOfBits n bits).length := by
        rwa [revEdges_length hb]
      simp only [hb, hk, hkp, and_self, ite_true,
        unitPrecedenceParallelBatchingTotalCompletionDec, bitDecode_bitEncode,
        decide_eq_true_eq, true_and]
      exact (feasible_schedInstance_iff hb hk hkp').symm.trans
        (and_iff_right (wellFormed_schedInstance hk hkp')).symm
    · simp only [hvalid, ite_false, hfalse, Bool.false_eq_true, iff_false]
      rintro ⟨hb, s, hs⟩
      apply hvalid
      refine ⟨hb, ?_, ?_⟩
      · have := hs.card_eq ▸ Finset.card_le_univ s
        simpa using this
      · obtain ⟨_, _, _, es', hsub, hkp_le, _⟩ :=
          (Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.feasible_edges_iff hb).mpr
            ⟨s, hs⟩
        have hlen_ed : (edgesOfBits n bits).length = bits.count true := by
          rw [← List.length_reverse, ← revEdges_eq_reverse hb, revEdges_length hb]
        exact hkp_le.trans (hsub.length_le.trans hlen_ed.le)

/-! ### Concrete polynomial-time TM2 machine for `cliqueToSched` -/

section Machine

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.SatVerifier (Sym)
open Computability (encodeNat)

private inductive MK
  | prep (k : CliquePrepare.K)
  | edge (k : EmitEdge.K)
  | matTmp | cntE | diffNK | diffEK | b | cur | l0 | l1 | l2 | rowJ | rowLeft | walkD | t1 | t2
  deriving DecidableEq

private instance instFintypeMK : Fintype MK where
  elems := {MK.matTmp, .cntE, .diffNK, .diffEK, .b, .cur, .l0, .l1, .l2,
      .rowJ, .rowLeft, .walkD, .t1, .t2} ∪
    Finset.univ.image MK.prep ∪ Finset.univ.image MK.edge
  complete k := by cases k <;> simp

@[reducible] private def MΓ : MK → Type
  | .prep k => CliquePrepare.Γ k
  | .edge k => EmitEdge.Γ k
  | .matTmp => Bool
  | _ => Sym

private instance instFintypeMΓ (k : MK) : Fintype (MΓ k) := by
  cases k with
  | prep p => cases p <;> infer_instance
  | edge e =>
    cases e with
    | «local» l => cases l <;> infer_instance
    | _ => infer_instance
  | _ => infer_instance

private inductive MRet | edgeU | edgeV | dum0a | dum0b | dum1a | dum1b | dum2a | dum2b
  deriving DecidableEq

private instance instFintypeMRet : Fintype MRet :=
  Fintype.ofList [.edgeU, .edgeV, .dum0a, .dum0b, .dum1a, .dum1b, .dum2a, .dum2b]
    (by intro r; cases r <;> decide)

private inductive MLab
  | prep (l : CliquePrepare.Lab)
  | countE | restoreMat
  | cmpKN | cmpKN_lt1 | cmpKN_lt2 | cmpKN_r1 | cmpKN_r2
  | cmpKPE | cmpKPE_lt1 | cmpKPE_lt2 | cmpKPE_r1 | cmpKPE_r2
  | addN | restN | addE | addK | addKP | addDNK | addDEK | addConsts | emitAnchors
  | walkHead | walkCpJ1 | walkCpJ2 | walkIncJ | walkCpD1 | walkCpD2 | walkReset | walkIncD
  | rowHead | rowBit
  | rowEmitU1 | rowEmitU2 | rowEmitU3 | rowEmitU4 | rowEmitU5
  | rowEmitV1 | rowEmitV2 | rowEmitV3 | rowEmitV4 | rowEmitV5
  | rowIncCur | rowNextJ
  | dum0Head | dum0a1 | dum0a2 | dum0b1 | dum0b2 | dum0b3 | dum0Inc
  | dum1Head | dum1a1 | dum1a2 | dum1a3 | dum1b1 | dum1b2 | dum1b3 | dum1Inc
  | dum2Head | dum2a1 | dum2a2 | dum2a3 | dum2b1 | dum2b2 | dum2b3 | dum2Inc
  | emit (r : MRet) (l : EmitEdge.Lab)
  | asmK1 | asmK2 | asmK3 | asmK4
  | code (framed : Bool) (l : UnaryNat.Lab)
  | asmPrecFrame | asmPrecMove | asmB | asmLsEnd | asmLs
  | done
  deriving DecidableEq

private def fixedMLabs : List MLab :=
  [.countE, .restoreMat, .cmpKN, .cmpKN_lt1, .cmpKN_lt2, .cmpKN_r1, .cmpKN_r2,
    .cmpKPE, .cmpKPE_lt1, .cmpKPE_lt2, .cmpKPE_r1, .cmpKPE_r2,
    .addN, .restN, .addE, .addK, .addKP, .addDNK, .addDEK, .addConsts, .emitAnchors,
    .walkHead, .walkCpJ1, .walkCpJ2, .walkIncJ, .walkCpD1, .walkCpD2, .walkReset, .walkIncD,
    .rowHead, .rowBit, .rowEmitU1, .rowEmitU2, .rowEmitU3, .rowEmitU4, .rowEmitU5,
    .rowEmitV1, .rowEmitV2, .rowEmitV3, .rowEmitV4, .rowEmitV5, .rowIncCur, .rowNextJ,
    .dum0Head, .dum0a1, .dum0a2, .dum0b1, .dum0b2, .dum0b3, .dum0Inc,
    .dum1Head, .dum1a1, .dum1a2, .dum1a3, .dum1b1, .dum1b2, .dum1b3, .dum1Inc,
    .dum2Head, .dum2a1, .dum2a2, .dum2a3, .dum2b1, .dum2b2, .dum2b3, .dum2Inc,
    .asmK1, .asmK2, .asmK3, .asmK4, .asmPrecFrame, .asmPrecMove, .asmB, .asmLsEnd, .asmLs,
    .done]

private instance instFintypeMLab : Fintype MLab where
  elems := fixedMLabs.toFinset ∪
    Finset.univ.image MLab.prep ∪
    Finset.univ.image (fun p : MRet × EmitEdge.Lab => MLab.emit p.1 p.2) ∪
    Finset.univ.image (fun p : Bool × UnaryNat.Lab => MLab.code p.1 p.2)
  complete l := by
    cases l with
    | prep l =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩)))
    | emit r l =>
      exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(r, l), Finset.mem_univ _, rfl⟩))
    | code f l =>
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(f, l), Finset.mem_univ _, rfl⟩)
    | _ =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (List.mem_toFinset.mpr (by decide))))

private def prepEmb : SEmb CliquePrepare.Γ MΓ where
  e := MK.prep
  inj _ _ h := MK.prep.inj h
  ι _ := Equiv.refl _

private def edgeEmb : SEmb EmitEdge.Γ MΓ where
  e := MK.edge
  inj _ _ h := MK.edge.inj h
  ι _ := Equiv.refl _

private def codeEmb : SEmb EmitSS.Γ MΓ where
  e k := MK.edge (.local k)
  inj _ _ h := EmitEdge.K.local.inj (MK.edge.inj h)
  ι _ := Equiv.refl _

private def prepLabel : CliquePrepare.Lab → MLab
  | .good => .countE
  | .bad => .done
  | l => .prep l

private def retLabel : MRet → MLab
  | .edgeU => .rowEmitV1
  | .edgeV => .rowIncCur
  | .dum0a => .dum0b1
  | .dum0b => .dum0Inc
  | .dum1a => .dum1b1
  | .dum1b => .dum1Inc
  | .dum2a => .dum2b1
  | .dum2b => .dum2Inc

private def emitLabel (r : MRet) : EmitEdge.Lab → MLab
  | .done => retLabel r
  | l => .emit r l

private def codeLabel (framed : Bool) : UnaryNat.Lab → MLab
  | .done => if framed then .asmLsEnd else .asmPrecFrame
  | l => .code framed l

private def MProg : MLab → TM2.Stmt MΓ MLab Bool
  | .prep l => mapS prepEmb prepLabel (CliquePrepare.prog l)
  | .countE =>
    .peek (.prep .matrix) (fun _ o => o.isSome) <| .branch id
      (.pop (.prep .matrix) (fun _ o => o.getD false) <| .branch id
        (.push .matTmp (fun _ => true) <| .push .cntE (fun _ => EmitSS.U) <|
          .goto fun _ => .countE)
        (.push .matTmp (fun _ => false) <| .goto fun _ => .countE))
      (.goto fun _ => .restoreMat)
  | .restoreMat => moveB .matTmp (.prep .matrix) some id .restoreMat .cmpKN
  | .cmpKN =>
    cmpStep (.prep .sizeK) (.prep .n) .t1 .t2 EmitSS.U EmitSS.U
      .cmpKN .cmpKN_lt1 .cmpKN_r1 .done
  | .cmpKN_lt1 => xfer (.prep .n) [⟨.diffNK, EmitSS.U⟩, ⟨.t2, EmitSS.U⟩] .cmpKN_lt1 .cmpKN_lt2
  | .cmpKN_lt2 => incr .diffNK EmitSS.U .cmpKN_r1
  | .cmpKN_r1 => xfer .t1 [⟨.prep .sizeK, EmitSS.U⟩] .cmpKN_r1 .cmpKN_r2
  | .cmpKN_r2 => xfer .t2 [⟨.prep .n, EmitSS.U⟩] .cmpKN_r2 .cmpKPE
  | .cmpKPE =>
    cmpStep (.prep .threshold) .cntE .t1 .t2 EmitSS.U EmitSS.U
      .cmpKPE .cmpKPE_lt1 .cmpKPE_r1 .done
  | .cmpKPE_lt1 => xfer .cntE [⟨.diffEK, EmitSS.U⟩, ⟨.t2, EmitSS.U⟩] .cmpKPE_lt1 .cmpKPE_lt2
  | .cmpKPE_lt2 => incr .diffEK EmitSS.U .cmpKPE_r1
  | .cmpKPE_r1 => xfer .t1 [⟨.prep .threshold, EmitSS.U⟩] .cmpKPE_r1 .cmpKPE_r2
  | .cmpKPE_r2 => xfer .t2 [⟨.cntE, EmitSS.U⟩] .cmpKPE_r2 .addN
  | .addN =>
    xfer (.prep .n) [⟨.cur, EmitSS.U⟩, ⟨.b, EmitSS.U⟩, ⟨.l2, EmitSS.U⟩, ⟨.t1, EmitSS.U⟩]
      .addN .restN
  | .restN => xfer .t1 [⟨.prep .n, EmitSS.U⟩] .restN .addE
  | .addE => xfer .cntE [⟨.b, EmitSS.U⟩, ⟨.l0, EmitSS.U⟩] .addE .addK
  | .addK => xfer (.prep .sizeK) [⟨.l1, EmitSS.U⟩] .addK .addKP
  | .addKP => xfer (.prep .threshold) [⟨.l2, EmitSS.U⟩] .addKP .addDNK
  | .addDNK => xfer .diffNK [⟨.l0, EmitSS.U⟩] .addDNK .addDEK
  | .addDEK => xfer .diffEK [⟨.l1, EmitSS.U⟩] .addDEK .addConsts
  | .addConsts =>
    pushList .cur (cnt EmitSS.U 6) <|
      pushList .b (cnt EmitSS.U 3) <|
      .push .l0 (fun _ => EmitSS.U) <|
      .push .l1 (fun _ => EmitSS.U) <|
      .push .l2 (fun _ => EmitSS.U) <|
      .goto fun _ => .emitAnchors
  | .emitAnchors => emitR (.edge .output) (bitEncode anchorPrec) .walkHead
  | .walkHead => decr (.prep .n) .dum0Head .walkCpJ1
  | .walkCpJ1 => xfer (.prep .n) [⟨.rowJ, EmitSS.U⟩, ⟨.t1, EmitSS.U⟩] .walkCpJ1 .walkCpJ2
  | .walkCpJ2 => xfer .t1 [⟨.prep .n, EmitSS.U⟩] .walkCpJ2 .walkIncJ
  | .walkIncJ => incr .rowJ EmitSS.U .walkCpD1
  | .walkCpD1 => xfer .walkD [⟨.rowLeft, EmitSS.U⟩, ⟨.t1, EmitSS.U⟩] .walkCpD1 .walkCpD2
  | .walkCpD2 => xfer .t1 [⟨.walkD, EmitSS.U⟩] .walkCpD2 .rowHead
  | .walkReset => xfer .rowJ [] .walkReset .walkIncD
  | .walkIncD => incr .walkD EmitSS.U .walkHead
  | .rowHead => decr .rowLeft .walkReset .rowBit
  | .rowBit =>
    .pop (.prep .matrix) (fun _ o => o.getD false) <| .branch id
      (.goto fun _ => .rowEmitU1) (.goto fun _ => .rowNextJ)
  | .rowEmitU1 =>
    xfer (.prep .n) [⟨.edge (.local .A), EmitSS.U⟩, ⟨.t1, EmitSS.U⟩] .rowEmitU1 .rowEmitU2
  | .rowEmitU2 => xfer .t1 [⟨.prep .n, EmitSS.U⟩] .rowEmitU2 .rowEmitU3
  | .rowEmitU3 => emit (.edge (.local .A)) (cnt EmitSS.U 6) .rowEmitU4
  | .rowEmitU4 => xfer .cur [⟨.edge .second, EmitSS.U⟩, ⟨.t1, EmitSS.U⟩] .rowEmitU4 .rowEmitU5
  | .rowEmitU5 => xfer .t1 [⟨.cur, EmitSS.U⟩] .rowEmitU5 (.emit .edgeU (.code false (.emit .hv)))
  | .rowEmitV1 => xfer .rowJ [⟨.edge (.local .A), EmitSS.U⟩, ⟨.t1, EmitSS.U⟩] .rowEmitV1 .rowEmitV2
  | .rowEmitV2 => xfer .t1 [⟨.rowJ, EmitSS.U⟩] .rowEmitV2 .rowEmitV3
  | .rowEmitV3 => emit (.edge (.local .A)) (cnt EmitSS.U 6) .rowEmitV4
  | .rowEmitV4 => xfer .cur [⟨.edge .second, EmitSS.U⟩, ⟨.t1, EmitSS.U⟩] .rowEmitV4 .rowEmitV5
  | .rowEmitV5 => xfer .t1 [⟨.cur, EmitSS.U⟩] .rowEmitV5 (.emit .edgeV (.code false (.emit .hv)))
  | .rowIncCur => incr .cur EmitSS.U .rowNextJ
  | .rowNextJ => incr .rowJ EmitSS.U .rowHead
  | .dum0Head => decr .l0 .dum1Head .dum0a1
  | .dum0a1 => xfer .cur [⟨.edge (.local .A), EmitSS.U⟩, ⟨.t1, EmitSS.U⟩] .dum0a1 .dum0a2
  | .dum0a2 => xfer .t1 [⟨.cur, EmitSS.U⟩] .dum0a2 (.emit .dum0a (.code false (.emit .hv)))
  | .dum0b1 => xfer .cur [⟨.edge (.local .A), EmitSS.U⟩, ⟨.t1, EmitSS.U⟩] .dum0b1 .dum0b2
  | .dum0b2 => xfer .t1 [⟨.cur, EmitSS.U⟩] .dum0b2 .dum0b3
  | .dum0b3 => incr (.edge .second) EmitSS.U (.emit .dum0b (.code false (.emit .hv)))
  | .dum0Inc => incr .cur EmitSS.U .dum0Head
  | .dum1Head => decr .l1 .dum2Head .dum1a1
  | .dum1a1 => emit (.edge (.local .A)) (cnt EmitSS.U 2) .dum1a2
  | .dum1a2 => xfer .cur [⟨.edge .second, EmitSS.U⟩, ⟨.t1, EmitSS.U⟩] .dum1a2 .dum1a3
  | .dum1a3 => xfer .t1 [⟨.cur, EmitSS.U⟩] .dum1a3 (.emit .dum1a (.code false (.emit .hv)))
  | .dum1b1 => xfer .cur [⟨.edge (.local .A), EmitSS.U⟩, ⟨.t1, EmitSS.U⟩] .dum1b1 .dum1b2
  | .dum1b2 => xfer .t1 [⟨.cur, EmitSS.U⟩] .dum1b2 .dum1b3
  | .dum1b3 => emit (.edge .second) (cnt EmitSS.U 3) (.emit .dum1b (.code false (.emit .hv)))
  | .dum1Inc => incr .cur EmitSS.U .dum1Head
  | .dum2Head => decr .l2 .asmK1 .dum2a1
  | .dum2a1 => emit (.edge (.local .A)) (cnt EmitSS.U 4) .dum2a2
  | .dum2a2 => xfer .cur [⟨.edge .second, EmitSS.U⟩, ⟨.t1, EmitSS.U⟩] .dum2a2 .dum2a3
  | .dum2a3 => xfer .t1 [⟨.cur, EmitSS.U⟩] .dum2a3 (.emit .dum2a (.code false (.emit .hv)))
  | .dum2b1 => emit (.edge (.local .A)) (cnt EmitSS.U 5) .dum2b2
  | .dum2b2 => xfer .cur [⟨.edge .second, EmitSS.U⟩, ⟨.t1, EmitSS.U⟩] .dum2b2 .dum2b3
  | .dum2b3 => xfer .t1 [⟨.cur, EmitSS.U⟩] .dum2b3 (.emit .dum2b (.code false (.emit .hv)))
  | .dum2Inc => incr .cur EmitSS.U .dum2Head
  | .emit r l => mapS edgeEmb (emitLabel r) (EmitEdge.prog l)
  | .asmK1 => xfer .cur [⟨.edge (.local .A), EmitSS.U⟩, ⟨.t1, EmitSS.U⟩] .asmK1 .asmK2
  | .asmK2 => xfer .t1 [⟨.cur, EmitSS.U⟩] .asmK2 .asmK3
  | .asmK3 => xfer .cur [⟨.edge (.local .A), EmitSS.U⟩, ⟨.t1, EmitSS.U⟩] .asmK3 .asmK4
  | .asmK4 => xfer .t1 [⟨.cur, EmitSS.U⟩] .asmK4 (.code false (.emit .hv))
  | .code framed l => mapS codeEmb (codeLabel framed) (UnaryNat.prog framed l)
  | .asmPrecFrame => emitFrame (.edge .output) (.edge .buffer) some id .asmPrecFrame .asmPrecMove
  | .asmPrecMove => moveB (.edge .buffer) (.edge (.local .O)) some id .asmPrecMove .asmB
  | .asmB => xfer .b [⟨.edge (.local .A), EmitSS.U⟩] .asmB (.code true (.emit .hv))
  | .asmLsEnd => emitR (.edge (.local .O)) [false] .asmLs
  | .asmLs => xferE .cur (.edge (.local .O)) [true, true, true, true, true, false] .asmLs .done
  | .done => .halt

private theorem prep_embeds : Embeds prepEmb prepLabel CliquePrepare.prog MProg := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem edge_embeds (r : MRet) : Embeds edgeEmb (emitLabel r) EmitEdge.prog MProg := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem code_embeds (framed : Bool) :
    Embeds codeEmb (codeLabel framed) (UnaryNat.prog framed) MProg := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private def edgeScratch (S : (k : MK) → List (MΓ k)) : Prop :=
  S (.edge (.local .A)) = [] ∧ S (.edge .second) = [] ∧ S (.edge (.local .H)) = [] ∧
  S (.edge (.local .T)) = [] ∧ S (.edge (.local .X)) = [] ∧ S (.edge (.local .O)) = [] ∧
  S (.edge .buffer) = []

private theorem emitPair_run (r : MRet) (u v : ℕ) (out : List Bool) (flag : Bool)
    (S : (k : MK) → List (MΓ k))
    (hu : S (.edge (.local .A)) = cnt EmitSS.U u) (hv : S (.edge .second) = cnt EmitSS.U v)
    (hh : S (.edge (.local .H)) = []) (ht : S (.edge (.local .T)) = [])
    (hx : S (.edge (.local .X)) = []) (ho : S (.edge (.local .O)) = [])
    (hb : S (.edge .buffer) = []) (hout : S (.edge .output) = out) :
    ∃ w T, RunLe MProg (714 * (u + v) + 616)
      ⟨some (.emit r (.code false (.emit .hv))), flag, S⟩ ⟨some (retLabel r), w, T⟩ ∧
      T (.edge .output) = delimit (bitEncode (u, v)) ++ out ∧ edgeScratch T ∧
      ∀ k, (∀ j, MK.edge j ≠ k) → T k = S k := by
  let Sloc : (j : EmitEdge.K) → List (EmitEdge.Γ j) := fun j => S (.edge j)
  have hA : Agree edgeEmb Sloc S := fun j => (List.map_id _).symm
  obtain ⟨w, R, hr, hRo, hRa, hRs, hRh, hRt, hRx, hRO, hRb, _⟩ :=
    EmitEdge.run u v out flag Sloc hu hv hh ht hx ho hb hout
  obtain ⟨T, hT, hTA, hTF⟩ := runLe_embed (emitLabel r) (edge_embeds r) hr hA
  have hTe (j : EmitEdge.K) : T (.edge j) = R j := (hTA j).trans (List.map_id _)
  refine ⟨w, T, hT, (hTe .output).trans hRo,
    ⟨(hTe (.local .A)).trans hRa, (hTe .second).trans hRs, (hTe (.local .H)).trans hRh,
      (hTe (.local .T)).trans hRt, (hTe (.local .X)).trans hRx, (hTe (.local .O)).trans hRO,
      (hTe .buffer).trans hRb⟩,
    hTF⟩

private theorem codeNat_run (framed : Bool) (m : ℕ) (out : List Bool) (flag : Bool)
    (S : (k : MK) → List (MΓ k))
    (hA : S (.edge (.local .A)) = cnt EmitSS.U m)
    (hH : S (.edge (.local .H)) = []) (hT : S (.edge (.local .T)) = [])
    (hX : S (.edge (.local .X)) = []) (hO : S (.edge (.local .O)) = out) :
    ∃ w T, RunLe MProg (710 * m + 306)
      ⟨some (.code framed (.emit .hv)), flag, S⟩
      ⟨some (if framed then .asmLsEnd else .asmPrecFrame), w, T⟩ ∧
      T (.edge (.local .O)) = (if framed then delimit (encodeNat m) else encodeNat m) ++ out ∧
      T (.edge (.local .A)) = [] ∧ T (.edge (.local .H)) = [] ∧
      T (.edge (.local .T)) = [] ∧ T (.edge (.local .X)) = [] ∧
      ∀ k, (∀ j, MK.edge (.local j) ≠ k) → T k = S k := by
  let Sloc : (j : EmitSS.K) → List (EmitSS.Γ j) := fun j => S (.edge (.local j))
  have hAg : Agree codeEmb Sloc S := fun j => (List.map_id _).symm
  have hraw : ∃ w U, RunLe (UnaryNat.prog framed) (710 * m + 306)
      ⟨some (.emit .hv), flag, Sloc⟩ ⟨some .done, w, U⟩ ∧
      U .O = (if framed then delimit (encodeNat m) else encodeNat m) ++ out ∧
      U .A = [] ∧ U .H = [] ∧ U .T = [] ∧ U .X = [] := by
    cases framed with
    | false =>
      obtain ⟨w, U, hr, ho, ha, hh, ht, hx, -⟩ := UnaryNat.run_raw m out flag Sloc hA hH hT hO hX
      exact ⟨w, U, hr, ho, ha, hh, ht, hx⟩
    | true =>
      obtain ⟨U, hr, ho, ha, hh, ht, hf⟩ := UnaryNat.run_framed m out flag Sloc hA hH hT hO
      exact ⟨false, U, hr.mono (by omega), ho, ha, hh, ht,
        (hf .X (by decide) (by decide) (by decide) (by decide)).trans hX⟩
  obtain ⟨w, U, hr, ho, ha, hh, ht, hx⟩ := hraw
  obtain ⟨T, hrun, hTA, hTF⟩ := runLe_embed (codeLabel framed) (code_embeds framed) hr hAg
  have hTc (j : EmitSS.K) : T (.edge (.local j)) = U j := (hTA j).trans (List.map_id _)
  exact ⟨w, T, hrun, (hTc .O).trans ho, (hTc .A).trans ha, (hTc .H).trans hh,
    (hTc .T).trans ht, (hTc .X).trans hx, hTF⟩

private theorem countE_loop (bs acc : List Bool) (c : ℕ) (v : Bool)
    (S : (k : MK) → List (MΓ k))
    (hM : S (.prep .matrix) = bs) (hT : S .matTmp = acc) (hE : S .cntE = cnt EmitSS.U c) :
    ∃ w T, Run MProg (bs.length + 1) ⟨some .countE, v, S⟩ ⟨some .restoreMat, w, T⟩ ∧
      T (.prep .matrix) = [] ∧ T .matTmp = bs.reverse ++ acc ∧
      T .cntE = cnt EmitSS.U (c + bs.count true) ∧
      ∀ k, k ≠ .prep .matrix → k ≠ .matTmp → k ≠ .cntE → T k = S k := by
  induction bs generalizing acc c v S with
  | nil =>
    refine ⟨false, S, Run.single (by simp [MProg, TM2.stepAux, hM]), hM, by simpa using hT,
      by simpa using hE, fun _ _ _ _ => rfl⟩
  | cons b bs ih =>
    cases b with
    | false =>
      let S₁ := update (update S (.prep .matrix) bs) .matTmp (false :: acc)
      have r₁ : Run MProg 1 ⟨some .countE, v, S⟩ ⟨some .countE, false, S₁⟩ := by
        apply Run.single
        simp [MProg, TM2.stepAux, hM, hT, S₁]
      obtain ⟨w, T, r₂, hTm, hTt, hTe, hTf⟩ :=
        ih (false :: acc) c false S₁ (by simp [S₁]) (by simp [S₁]) (by simp [S₁, hE])
      refine ⟨w, T, (r₁.trans r₂).of_eq (by simp; omega), hTm,
        by simpa [List.reverse_cons, List.append_assoc] using hTt,
        by simpa [List.count_cons_of_ne (by decide : false ≠ true)] using hTe, ?_⟩
      intro k h1 h2 h3
      rw [hTf k h1 h2 h3]
      simp [S₁, h1, h2]
    | true =>
      let S₁ := update (update (update S (.prep .matrix) bs) .matTmp (true :: acc))
        .cntE (cnt EmitSS.U (c + 1))
      have r₁ : Run MProg 1 ⟨some .countE, v, S⟩ ⟨some .countE, true, S₁⟩ := by
        apply Run.single
        simp [MProg, TM2.stepAux, hM, hT, hE, cnt_succ, S₁]
      obtain ⟨w, T, r₂, hTm, hTt, hTe, hTf⟩ :=
        ih (true :: acc) (c + 1) true S₁ (by simp [S₁]) (by simp [S₁]) (by simp [S₁])
      refine ⟨w, T, (r₁.trans r₂).of_eq (by simp; omega), hTm,
        by simpa [List.reverse_cons, List.append_assoc] using hTt, ?_, ?_⟩
      · rw [hTe, List.count_cons_self]; congr 1; omega
      · intro k h1 h2 h3
        rw [hTf k h1 h2 h3]
        simp [S₁, h1, h2, h3]

private theorem countAndRestore_run (bs : List Bool) (v : Bool) (S : (k : MK) → List (MΓ k))
    (hM : S (.prep .matrix) = bs) (hT : S .matTmp = []) (hE : S .cntE = []) :
    ∃ w T, Run MProg (2 * bs.length + 2) ⟨some .countE, v, S⟩ ⟨some .cmpKN, w, T⟩ ∧
      T (.prep .matrix) = bs ∧ T .matTmp = [] ∧ T .cntE = cnt EmitSS.U (bs.count true) ∧
      ∀ k, k ≠ .prep .matrix → k ≠ .matTmp → k ≠ .cntE → T k = S k := by
  obtain ⟨w₁, S₁, r₁, hm₁, ht₁, he₁, hf₁⟩ := countE_loop bs [] 0 v S hM hT hE
  obtain ⟨w₂, T, r₂, ht₂, hm₂, hf₂⟩ := moveB_run (M := MProg) (self := .restoreMat) (next := .cmpKN)
    (a := MK.matTmp) (b := .prep .matrix) (d := some) (g := id) rfl (by decide)
    bs.reverse bs.reverse [] w₁ S₁ (by simpa using ht₁) (by simp [IsBitBlock]) rfl
  refine ⟨w₂, T, (r₁.trans r₂).of_eq (by simp; omega),
    by simpa [hm₁] using hm₂, ht₂, ?_, ?_⟩
  · rw [hf₂ .cntE (by decide) (by decide), he₁, Nat.zero_add]
  · intro k h1 h2 h3
    rw [hf₂ k h2 h1, hf₁ k h1 h2 h3]

private theorem cmpLeSub_run {ka kb kd : MK} {uA : MΓ ka} {uB : MΓ kb} {uD : MΓ kd}
    {lCmp lLt1 lLt2 lR1 lR2 lNext : MLab}
    (hCmp : MProg lCmp = cmpStep ka kb .t1 .t2 EmitSS.U EmitSS.U lCmp lLt1 lR1 .done)
    (hLt1 : MProg lLt1 = xfer kb [⟨kd, uD⟩, ⟨.t2, EmitSS.U⟩] lLt1 lLt2)
    (hLt2 : MProg lLt2 = incr kd uD lR1)
    (hR1 : MProg lR1 = xfer .t1 [⟨ka, uA⟩] lR1 lR2)
    (hR2 : MProg lR2 = xfer .t2 [⟨kb, uB⟩] lR2 lNext)
    (hab : ka ≠ kb) (had : ka ≠ kd) (hbd : kb ≠ kd)
    (ha1 : ka ≠ .t1) (ha2 : ka ≠ .t2) (hb1 : kb ≠ .t1) (hb2 : kb ≠ .t2)
    (hd1 : kd ≠ .t1) (hd2 : kd ≠ .t2)
    (m n : ℕ) (v : Bool) (S : (k : MK) → List (MΓ k))
    (ha : S ka = cnt uA m) (hb : S kb = cnt uB n) (hd : S kd = [])
    (h1 : S .t1 = []) (h2 : S .t2 = []) :
    ∃ w T, RunLe MProg (3 * n + m + 4) ⟨some lCmp, v, S⟩
      ⟨some (if m ≤ n then lNext else .done), w, T⟩ ∧
      (m ≤ n → T ka = cnt uA m ∧ T kb = cnt uB n ∧ T kd = cnt uD (n - m) ∧
        T .t1 = [] ∧ T .t2 = [] ∧
        ∀ k, k ≠ ka → k ≠ kb → k ≠ kd → k ≠ .t1 → k ≠ .t2 → T k = S k) ∧
      (¬ m ≤ n → ∀ k, k ≠ ka → k ≠ kb → k ≠ .t1 → k ≠ .t2 → T k = S k) := by
  let rout : Ordering → MLab
    | .lt => lLt1
    | .eq => lR1
    | .gt => .done
  obtain ⟨v₁, S₁, r₁, ha₁, hb₁, ht₁, ht₂, hf₁⟩ := cmpLoop_run (M := MProg) (r := rout)
    hCmp hab ha1 ha2 hb1 hb2 (by decide) m n 0 0 v S ha hb h1 h2
  rcases lt_trichotomy m n with hlt | heq | hgt
  · have hcmp : compare m n = .lt := Nat.compare_eq_lt.mpr hlt
    rw [hcmp] at r₁
    change Run MProg (min m n + 1) _ ⟨some lLt1, v₁, S₁⟩ at r₁
    have hmin1 : min m (n + 1) = m := Nat.min_eq_left (by omega)
    have hmin2 : min n (m + 1) = m + 1 := Nat.min_eq_right (by omega)
    rw [hmin1, Nat.sub_self] at ha₁
    rw [hmin1, Nat.zero_add] at ht₁
    rw [hmin2] at hb₁
    rw [hmin2, Nat.zero_add] at ht₂
    have r₂ := xfer_run (M := MProg) hLt1 (pair_nodupKeys uD EmitSS.U hd2)
      (by simp [hbd, hb2]) uB (n - (m + 1)) v₁ S₁ hb₁
    set S₂ := addU [⟨kd, uD⟩, ⟨.t2, EmitSS.U⟩] (n - (m + 1)) (update S₁ kb [])
    have r₃ := incr_run (M := MProg) hLt2 (Flag.tag false) S₂
    set S₃ := update S₂ kd (uD :: S₂ kd)
    have hS₃_t1 : S₃ .t1 = cnt EmitSS.U m := by
      rw [show S₃ .t1 = S₂ .t1 by simp [S₃, hd1.symm]]
      rw [show S₂ .t1 = update S₁ kb [] .t1 from
        addU_pair_ne uD EmitSS.U (n - (m + 1)) (update S₁ kb []) hd1.symm (by decide : MK.t1 ≠ .t2)]
      rw [update_of_ne hb1.symm, ht₁]
    have r₄ := xfer_run (M := MProg) hR1 (single_nodupKeys uA) (by simpa using ha1.symm)
      EmitSS.U m (Flag.tag false) S₃ hS₃_t1
    set S₄ := addU [⟨ka, uA⟩] m (update S₃ .t1 [])
    have hS₄_t2 : S₄ .t2 = cnt EmitSS.U n := by
      rw [show S₄ .t2 = update S₃ .t1 [] .t2 from addU_single_ne uA m _ ha2.symm]
      rw [update_of_ne (by decide)]
      rw [show S₃ .t2 = S₂ .t2 by simp [S₃, hd2.symm]]
      rw [show S₂ .t2 = cnt EmitSS.U (n - (m + 1)) ++ update S₁ kb [] .t2 from
        addU_pair_snd uD EmitSS.U (n - (m + 1)) _ hd2.symm]
      rw [update_of_ne hb2.symm, ht₂, cnt_add]
      congr 1; omega
    have r₅ := xfer_run (M := MProg) hR2 (single_nodupKeys uB) (by simpa using hb2.symm)
      EmitSS.U n (Flag.tag false) S₄ hS₄_t2
    set T := addU [⟨kb, uB⟩] n (update S₄ .t2 [])
    have hle : m ≤ n := hlt.le
    rw [ite_eq_left hle]
    refine ⟨Flag.tag false, T,
      ((((r₁.trans r₂).trans r₃).trans r₄).trans r₅).le (by omega), fun _ => ?_,
      fun h => absurd hle h⟩
    have hS₁_d : S₁ kd = [] := (hf₁ kd had.symm hbd.symm hd1 hd2).trans hd
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show T ka = update S₄ .t2 [] ka from addU_single_ne uB n _ hab,
        update_of_ne ha2, show S₄ ka = cnt uA m ++ update S₃ .t1 [] ka from addU_single_self _ _ _,
        update_of_ne ha1, show S₃ ka = S₂ ka by simp [S₃, had],
        show S₂ ka = update S₁ kb [] ka from addU_pair_ne _ _ _ _ had ha2,
        update_of_ne hab, ha₁, cnt_zero, List.append_nil]
    · rw [show T kb = cnt uB n ++ update S₄ .t2 [] kb from addU_single_self _ _ _,
        update_of_ne hb2, show S₄ kb = update S₃ .t1 [] kb from addU_single_ne _ _ _ hab.symm,
        update_of_ne hb1, show S₃ kb = S₂ kb by simp [S₃, hbd],
        show S₂ kb = update S₁ kb [] kb from addU_pair_ne _ _ _ _ hbd hb2,
        update_self, List.append_nil]
    · rw [show T kd = update S₄ .t2 [] kd from addU_single_ne uB n _ hbd.symm,
        update_of_ne hd2, show S₄ kd = update S₃ .t1 [] kd from addU_single_ne _ _ _ had.symm,
        update_of_ne hd1, show S₃ kd = uD :: S₂ kd by simp [S₃],
        show S₂ kd = cnt uD (n - (m + 1)) ++ update S₁ kb [] kd from addU_pair_fst _ _ _ _,
        update_of_ne hbd.symm, hS₁_d, List.append_nil, ← cnt_succ]
      congr 1; omega
    · rw [show T .t1 = update S₄ .t2 [] .t1 from addU_single_ne uB n _ hb1.symm,
        update_of_ne (by decide),
        show S₄ .t1 = update S₃ .t1 [] .t1 from addU_single_ne _ _ _ ha1.symm, update_self]
    · rw [show T .t2 = update S₄ .t2 [] .t2 from addU_single_ne uB n _ hb2.symm, update_self]
    · intro k hk1 hk2 hk3 hk4 hk5
      rw [show T k = update S₄ .t2 [] k from addU_single_ne uB n _ hk2, update_of_ne hk5,
        show S₄ k = update S₃ .t1 [] k from addU_single_ne _ _ _ hk1, update_of_ne hk4,
        show S₃ k = S₂ k by simp [S₃, hk3],
        show S₂ k = update S₁ kb [] k from addU_pair_ne _ _ _ _ hk3 hk5, update_of_ne hk2,
        hf₁ k hk1 hk2 hk4 hk5]
  · subst heq
    have hcmp : compare m m = .eq := Nat.compare_eq_eq.mpr rfl
    rw [hcmp] at r₁
    change Run MProg (min m m + 1) _ ⟨some lR1, v₁, S₁⟩ at r₁
    have hmin : min m (m + 1) = m := Nat.min_eq_left (by omega)
    rw [hmin, Nat.sub_self] at ha₁ hb₁
    rw [hmin, Nat.zero_add] at ht₁ ht₂
    have r₂ := xfer_run (M := MProg) hR1 (single_nodupKeys uA) (by simpa using ha1.symm)
      EmitSS.U m v₁ S₁ ht₁
    set S₂ := addU [⟨ka, uA⟩] m (update S₁ .t1 [])
    have hS₂_t2 : S₂ .t2 = cnt EmitSS.U m := by
      rw [show S₂ .t2 = update S₁ .t1 [] .t2 from addU_single_ne uA m _ ha2.symm,
        update_of_ne (by decide), ht₂]
    have r₃ := xfer_run (M := MProg) hR2 (single_nodupKeys uB) (by simpa using hb2.symm)
      EmitSS.U m (Flag.tag false) S₂ hS₂_t2
    set T := addU [⟨kb, uB⟩] m (update S₂ .t2 [])
    rw [ite_eq_left le_rfl]
    refine ⟨Flag.tag false, T, ((r₁.trans r₂).trans r₃).le (by omega), fun _ => ?_,
      fun h => absurd le_rfl h⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show T ka = update S₂ .t2 [] ka from addU_single_ne uB m _ hab, update_of_ne ha2,
        show S₂ ka = cnt uA m ++ update S₁ .t1 [] ka from addU_single_self _ _ _,
        update_of_ne ha1, ha₁, cnt_zero, List.append_nil]
    · rw [show T kb = cnt uB m ++ update S₂ .t2 [] kb from addU_single_self _ _ _,
        update_of_ne hb2, show S₂ kb = update S₁ .t1 [] kb from addU_single_ne _ _ _ hab.symm,
        update_of_ne hb1, hb₁, cnt_zero, List.append_nil]
    · rw [show T kd = update S₂ .t2 [] kd from addU_single_ne uB m _ hbd.symm, update_of_ne hd2,
        show S₂ kd = update S₁ .t1 [] kd from addU_single_ne _ _ _ had.symm, update_of_ne hd1,
        hf₁ kd had.symm hbd.symm hd1 hd2, hd, Nat.sub_self, cnt_zero]
    · rw [show T .t1 = update S₂ .t2 [] .t1 from addU_single_ne uB m _ hb1.symm,
        update_of_ne (by decide),
        show S₂ .t1 = update S₁ .t1 [] .t1 from addU_single_ne _ _ _ ha1.symm, update_self]
    · rw [show T .t2 = update S₂ .t2 [] .t2 from addU_single_ne uB m _ hb2.symm, update_self]
    · intro k hk1 hk2 hk3 hk4 hk5
      rw [show T k = update S₂ .t2 [] k from addU_single_ne uB m _ hk2, update_of_ne hk5,
        show S₂ k = update S₁ .t1 [] k from addU_single_ne _ _ _ hk1, update_of_ne hk4,
        hf₁ k hk1 hk2 hk4 hk5]
  · have hcmp : compare m n = .gt := Nat.compare_eq_gt.mpr hgt
    rw [hcmp] at r₁
    change Run MProg (min m n + 1) _ ⟨some .done, v₁, S₁⟩ at r₁
    have hnle : ¬ m ≤ n := by omega
    rw [ite_eq_right hnle]
    exact ⟨v₁, S₁, r₁.le (by omega), fun h => absurd h hnle, fun _ => hf₁⟩

private theorem setupCounters_run (k n e kp : ℕ) (v : Bool)
    (S : (k : MK) → List (MΓ k))
    (hN : S (.prep .n) = cnt EmitSS.U n) (hE : S .cntE = cnt EmitSS.U e)
    (hK : S (.prep .sizeK) = cnt EmitSS.U k) (hKP : S (.prep .threshold) = cnt EmitSS.U kp)
    (hDNK : S .diffNK = cnt EmitSS.U (n - k)) (hDEK : S .diffEK = cnt EmitSS.U (e - kp))
    (hCur : S .cur = []) (hB : S .b = []) (hL0 : S .l0 = []) (hL1 : S .l1 = [])
    (hL2 : S .l2 = []) (hT1 : S .t1 = []) (hOut : S (.edge .output) = []) :
    ∃ w T, RunLe MProg (3 * n + 2 * e + k + kp + 9) ⟨some .addN, v, S⟩ ⟨some .walkHead, w, T⟩ ∧
      T (.prep .n) = cnt EmitSS.U n ∧ T .cur = cnt EmitSS.U (6 + n) ∧
      T .b = cnt EmitSS.U (schedB n e) ∧
      T .l0 = cnt EmitSS.U (schedL0 k n e) ∧
      T .l1 = cnt EmitSS.U ((e - kp) + k + 1) ∧
      T .l2 = cnt EmitSS.U (n + kp + 1) ∧
      T .t1 = [] ∧ T (.edge .output) = bitEncode anchorPrec ∧
      ∀ j, j ≠ .prep .n → j ≠ .cntE → j ≠ .prep .sizeK → j ≠ .prep .threshold →
        j ≠ .diffNK → j ≠ .diffEK → j ≠ .cur → j ≠ .b → j ≠ .l0 → j ≠ .l1 → j ≠ .l2 →
        j ≠ .t1 → j ≠ .edge .output → T j = S j := by
  have r1 := xfer_run (M := MProg) (self := .addN) (next := .restN) rfl
    (by simp [List.NodupKeys]) (by decide) EmitSS.U n v S hN
  set S1 := addU [⟨.cur, EmitSS.U⟩, ⟨.b, EmitSS.U⟩, ⟨.l2, EmitSS.U⟩, ⟨.t1, EmitSS.U⟩] n
    (update S (.prep .n) [])
  have h1_t1 : S1 .t1 = cnt EmitSS.U n := by simp [S1, addU, hT1]
  have r2 := xfer_run (M := MProg) (self := .restN) (next := .addE) rfl
    (by simp [List.NodupKeys]) (by decide) EmitSS.U n (Flag.tag false) S1 h1_t1
  set S2 := addU [⟨.prep .n, EmitSS.U⟩] n (update S1 .t1 [])
  have h2_e : S2 .cntE = cnt EmitSS.U e := by simp [S2, S1, addU, hE]
  have r3 := xfer_run (M := MProg) (self := .addE) (next := .addK) rfl
    (by simp [List.NodupKeys]) (by decide) EmitSS.U e (Flag.tag false) S2 h2_e
  set S3 := addU [⟨.b, EmitSS.U⟩, ⟨.l0, EmitSS.U⟩] e (update S2 .cntE [])
  have h3_k : S3 (.prep .sizeK) = cnt EmitSS.U k := by simp [S3, S2, S1, addU, hK]
  have r4 := xfer_run (M := MProg) (self := .addK) (next := .addKP) rfl
    (by simp [List.NodupKeys]) (by decide) EmitSS.U k (Flag.tag false) S3 h3_k
  set S4 := addU [⟨.l1, EmitSS.U⟩] k (update S3 (.prep .sizeK) [])
  have h4_kp : S4 (.prep .threshold) = cnt EmitSS.U kp := by simp [S4, S3, S2, S1, addU, hKP]
  have r5 := xfer_run (M := MProg) (self := .addKP) (next := .addDNK) rfl
    (by simp [List.NodupKeys]) (by decide) EmitSS.U kp (Flag.tag false) S4 h4_kp
  set S5 := addU [⟨.l2, EmitSS.U⟩] kp (update S4 (.prep .threshold) [])
  have h5_dnk : S5 .diffNK = cnt EmitSS.U (n - k) := by simp [S5, S4, S3, S2, S1, addU, hDNK]
  have r6 := xfer_run (M := MProg) (self := .addDNK) (next := .addDEK) rfl
    (by simp [List.NodupKeys]) (by decide) EmitSS.U (n - k) (Flag.tag false) S5 h5_dnk
  set S6 := addU [⟨.l0, EmitSS.U⟩] (n - k) (update S5 .diffNK [])
  have h6_dek : S6 .diffEK = cnt EmitSS.U (e - kp) := by simp [S6, S5, S4, S3, S2, S1, addU, hDEK]
  have r7 := xfer_run (M := MProg) (self := .addDEK) (next := .addConsts) rfl
    (by simp [List.NodupKeys]) (by decide) EmitSS.U (e - kp) (Flag.tag false) S6 h6_dek
  set S7 := addU [⟨.l1, EmitSS.U⟩] (e - kp) (update S6 .diffEK [])
  set S8 := update (update (update (update (update S7
    .cur (cnt EmitSS.U 6 ++ S7 .cur))
    .b (cnt EmitSS.U 3 ++ S7 .b))
    .l0 (EmitSS.U :: S7 .l0))
    .l1 (EmitSS.U :: S7 .l1))
    .l2 (EmitSS.U :: S7 .l2)
  have r8 : Run MProg 1 ⟨some .addConsts, Flag.tag false, S7⟩
      ⟨some .emitAnchors, Flag.tag false, S8⟩ := by
    apply Run.single
    simp [MProg, TM2.stepAux, stepAux_pushList, cnt, S8]
  have r9 := emitR_run (M := MProg) (self := .emitAnchors) (next := .walkHead)
    (k := .edge .output) (ys := bitEncode anchorPrec) rfl (Flag.tag false) S8
  set T := update S8 (.edge .output) (bitEncode anchorPrec ++ S8 (.edge .output))
  refine ⟨Flag.tag false, T,
    ((((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8).trans r9).le
      (by omega),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [T, S8, S7, S6, S5, S4, S3, S2, S1, addU]
  · simp [T, S8, S7, S6, S5, S4, S3, S2, S1, addU, hCur]
  · simp only [T, S8, S7, S6, S5, S4, S3, S2, S1, addU, update_of_ne, update_self,
      ne_eq, reduceCtorEq, not_false_eq_true, List.dlookup_cons_eq, List.dlookup_cons_ne,
      List.dlookup_nil, Option.elim, hB, List.append_nil, cnt_add, schedB]
    congr 1; omega
  · simp only [T, S8, S7, S6, S5, S4, S3, S2, S1, addU, update_of_ne, update_self,
      ne_eq, reduceCtorEq, not_false_eq_true, List.dlookup_cons_eq, List.dlookup_cons_ne,
      List.dlookup_nil, Option.elim, hL0, List.append_nil, cnt_add, ← cnt_succ, schedL0]
  · simp only [T, S8, S7, S6, S5, S4, S3, S2, S1, addU, update_of_ne, update_self,
      ne_eq, reduceCtorEq, not_false_eq_true, List.dlookup_cons_eq, List.dlookup_cons_ne,
      List.dlookup_nil, Option.elim, hL1, List.append_nil, cnt_add, ← cnt_succ]
  · simp only [T, S8, S7, S6, S5, S4, S3, S2, S1, addU, update_of_ne, update_self,
      ne_eq, reduceCtorEq, not_false_eq_true, List.dlookup_cons_eq, List.dlookup_cons_ne,
      List.dlookup_nil, Option.elim, hL2, List.append_nil, cnt_add, ← cnt_succ]
    congr 1; omega
  · simp [T, S8, S7, S6, S5, S4, S3, S2, S1, addU]
  · simp [T, S8, S7, S6, S5, S4, S3, S2, S1, addU, hOut]
  · intro j h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    simp [T, S8, S7, S6, S5, S4, S3, S2, S1, addU,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private theorem edgePrecList_append (c : ℕ) (es₁ es₂ acc : List (ℕ × ℕ)) :
    edgePrecList c (es₁ ++ es₂) acc =
      edgePrecList (c + es₁.length) es₂ (edgePrecList c es₁ acc) := by
  induction es₁ generalizing c acc with
  | nil => simp [edgePrecList]
  | cons p es₁ ih =>
    obtain ⟨u, v⟩ := p
    rw [List.cons_append, edgePrecList, edgePrecList, ih]
    simp only [List.length_cons]
    congr 1
    omega

private theorem edgeRow_run (i j c : ℕ) (bs rest : List Bool) (acc : List (ℕ × ℕ)) (v : Bool)
    (S : (k : MK) → List (MΓ k))
    (hM : S (.prep .matrix) = bs ++ rest) (hI : S (.prep .n) = cnt EmitSS.U i)
    (hJ : S .rowJ = cnt EmitSS.U j) (hL : S .rowLeft = cnt EmitSS.U bs.length)
    (hC : S .cur = cnt EmitSS.U c) (hT1 : S .t1 = [])
    (hScr : edgeScratch S) (hOut : S (.edge .output) = bitEncode acc) :
    let es := markedEdges ((List.range' j bs.length).map (i, ·)) bs
    ∃ w T, RunLe MProg (bs.length * (1500 * (i + j + c + 2 * bs.length) + 10000) + 1)
      ⟨some .rowHead, v, S⟩ ⟨some .walkReset, w, T⟩ ∧
      T (.prep .matrix) = rest ∧ T (.prep .n) = cnt EmitSS.U i ∧
      T .rowJ = cnt EmitSS.U (j + bs.length) ∧ T .rowLeft = [] ∧
      T .cur = cnt EmitSS.U (c + es.length) ∧ T .t1 = [] ∧
      edgeScratch T ∧ T (.edge .output) = bitEncode (edgePrecList c es acc) ∧
      ∀ k, k ≠ .prep .matrix → k ≠ .rowJ → k ≠ .rowLeft → k ≠ .cur → k ≠ .t1 →
        (∀ e, MK.edge e ≠ k) → T k = S k := by
  induction bs generalizing j c acc v S with
  | nil =>
    refine ⟨Flag.tag false, S,
      (decr_run_zero (M := MProg) (self := .rowHead) rfl v hL).le (by simp),
      by simpa using hM, hI, by simpa using hJ, hL, by simpa [markedEdges] using hC, hT1, hScr,
      hOut, fun _ _ _ _ _ _ _ => rfl⟩
  | cons b bs ih =>
    have hL' : S .rowLeft = cnt EmitSS.U (bs.length + 1) := by simpa using hL
    have r1 := decr_run_cnt (M := MProg) (self := .rowHead) rfl v hL'
    set S1 := update S .rowLeft (cnt EmitSS.U bs.length)
    have h1M : S1 (.prep .matrix) = b :: (bs ++ rest) := by simpa [S1] using hM
    set S2 := update S1 (.prep .matrix) (bs ++ rest)
    have r2 : Run MProg 1 ⟨some .rowBit, Flag.tag true, S1⟩
        ⟨some (if b then .rowEmitU1 else .rowNextJ), b, S2⟩ := by
      apply Run.single
      cases b <;> simp [MProg, TM2.stepAux, h1M, S2]
    cases b with
    | false =>
      have r3 := incr_run_cnt (M := MProg) (self := .rowNextJ) rfl false
        (show S2 .rowJ = cnt EmitSS.U j by simp [S2, S1, hJ])
      set S3 := update S2 .rowJ (cnt EmitSS.U (j + 1))
      have h3Scr : edgeScratch S3 := by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hScr
        exact ⟨by simp [S3, S2, S1, h1], by simp [S3, S2, S1, h2], by simp [S3, S2, S1, h3],
          by simp [S3, S2, S1, h4], by simp [S3, S2, S1, h5], by simp [S3, S2, S1, h6],
          by simp [S3, S2, S1, h7]⟩
      obtain ⟨w, T, r4, hTM, hTI, hTJ, hTL, hTC, hTT1, hTScr, hTOut, hTF⟩ :=
        ih (j + 1) c acc false S3 (by simp [S3, S2]) (by simp [S3, S2, S1, hI]) (by simp [S3])
          (by simp [S3, S2, S1]) (by simp [S3, S2, S1, hC]) (by simp [S3, S2, S1, hT1])
          h3Scr (by simp [S3, S2, S1, hOut])
      have hes : markedEdges ((List.range' j (false :: bs).length).map (i, ·)) (false :: bs) =
          markedEdges ((List.range' (j + 1) bs.length).map (i, ·)) bs := by
        rw [List.length_cons, List.range'_succ, List.map_cons, markedEdges_cons_false]
      refine ⟨w, T, (((r1.trans r2).trans r3).le le_rfl |>.trans r4).mono ?_,
        hTM, hTI, by rw [hTJ]; congr 1; simp; omega, hTL, by rw [hes]; exact hTC, hTT1,
        hTScr, by rw [hes]; exact hTOut, ?_⟩
      · simp only [List.length_cons]
        nlinarith
      · intro k h1 h2 h3 h4 h5 h6
        rw [hTF k h1 h2 h3 h4 h5 h6]
        simp [S3, S2, S1, h1, h2, h3]
    | true =>
      obtain ⟨hA0, hS0, hH0, hT0, hX0, hO0, hB0⟩ := hScr
      -- Emit (6 + i, c)
      have ru1 := copy_run (M := MProg) (l₁ := .rowEmitU1) (l₂ := .rowEmitU2)
        (next := .rowEmitU3) rfl rfl (by decide) (by decide) (by decide) i 0 true S2
        (by simp [S2, S1, hI]) (by simp [S2, S1, hA0]) (by simp [S2, S1, hT1])
      set U1 := update S2 (.edge (.local .A)) (cnt EmitSS.U (i + 0))
      have ru2 := emit_run (M := MProg) (self := .rowEmitU3) (next := .rowEmitU4)
        (k := .edge (.local .A)) (xs := cnt EmitSS.U 6) rfl (Flag.tag false) U1
      set U2 := update U1 (.edge (.local .A)) ((cnt EmitSS.U 6).reverse ++ U1 (.edge (.local .A)))
      have hU2A : U2 (.edge (.local .A)) = cnt EmitSS.U (6 + i) := by
        simp only [U2, U1, update_self, cnt, List.reverse_replicate, ← List.replicate_add,
          Nat.add_zero]
      have ru3 := copy_run (M := MProg) (l₁ := .rowEmitU4) (l₂ := .rowEmitU5)
        (next := .emit .edgeU (.code false (.emit .hv))) rfl rfl (by decide) (by decide)
        (by decide) c 0 (Flag.tag false) U2 (by simp [U2, U1, S2, S1, hC])
        (by simp [U2, U1, S2, S1, hS0]) (by simp [U2, U1, S2, S1, hT1])
      set U3 := update U2 (.edge .second) (cnt EmitSS.U (c + 0))
      obtain ⟨wU, U4, ru4, hU4Out, hU4Scr, hU4F⟩ := emitPair_run .edgeU (6 + i) c (bitEncode acc)
        (Flag.tag false) U3 (by simp [U3, hU2A]) (by simp [U3])
        (by simp [U3, U2, U1, S2, S1, hH0]) (by simp [U3, U2, U1, S2, S1, hT0])
        (by simp [U3, U2, U1, S2, S1, hX0]) (by simp [U3, U2, U1, S2, S1, hO0])
        (by simp [U3, U2, U1, S2, S1, hB0]) (by simp [U3, U2, U1, S2, S1, hOut])
      -- Emit (6 + j, c)
      obtain ⟨hA4, hS4, hH4, hT4, hX4, hO4, hB4⟩ := hU4Scr
      have rv1 := copy_run (M := MProg) (l₁ := .rowEmitV1) (l₂ := .rowEmitV2)
        (next := .rowEmitV3) rfl rfl (by decide) (by decide) (by decide) j 0 wU U4
        (by rw [hU4F _ (by intro; simp)]; simp [U3, U2, U1, S2, S1, hJ]) hA4
        (by rw [hU4F _ (by intro; simp)]; simp [U3, U2, U1, S2, S1, hT1])
      set V1 := update U4 (.edge (.local .A)) (cnt EmitSS.U (j + 0))
      have rv2 := emit_run (M := MProg) (self := .rowEmitV3) (next := .rowEmitV4)
        (k := .edge (.local .A)) (xs := cnt EmitSS.U 6) rfl (Flag.tag false) V1
      set V2 := update V1 (.edge (.local .A)) ((cnt EmitSS.U 6).reverse ++ V1 (.edge (.local .A)))
      have hV2A : V2 (.edge (.local .A)) = cnt EmitSS.U (6 + j) := by
        simp only [V2, V1, update_self, cnt, List.reverse_replicate, ← List.replicate_add,
          Nat.add_zero]
      have rv3 := copy_run (M := MProg) (l₁ := .rowEmitV4) (l₂ := .rowEmitV5)
        (next := .emit .edgeV (.code false (.emit .hv))) rfl rfl (by decide) (by decide)
        (by decide) c 0 (Flag.tag false) V2
        (by simp only [V2, V1, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
            rw [hU4F _ (by intro; simp)]; simp [U3, U2, U1, S2, S1, hC])
        (by simp [V2, V1, hS4])
        (by simp only [V2, V1, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
            rw [hU4F _ (by intro; simp)]; simp [U3, U2, U1, S2, S1, hT1])
      set V3 := update V2 (.edge .second) (cnt EmitSS.U (c + 0))
      obtain ⟨wV, V4, rv4, hV4Out, hV4Scr, hV4F⟩ := emitPair_run .edgeV (6 + j) c
        (bitEncode ((6 + i, c) :: acc)) (Flag.tag false) V3 (by simp [V3, hV2A]) (by simp [V3])
        (by simp [V3, V2, V1, hH4]) (by simp [V3, V2, V1, hT4]) (by simp [V3, V2, V1, hX4])
        (by simp [V3, V2, V1, hO4]) (by simp [V3, V2, V1, hB4])
        (by simpa [V3, V2, V1, bitEncode_cons] using hU4Out)
      have hV4F' : ∀ k, (∀ e, MK.edge e ≠ k) → V4 k = S2 k := fun k hk => by
        rw [hV4F k hk]
        have hkA : k ≠ .edge (.local .A) := (hk _).symm
        have hkS : k ≠ .edge .second := (hk _).symm
        simp only [V3, V2, V1, update_of_ne hkS, update_of_ne hkA]
        rw [hU4F k hk]
        simp [U3, U2, U1, hkS, hkA]
      have ri1 := incr_run_cnt (M := MProg) (self := .rowIncCur) (next := .rowNextJ) rfl wV
        (show V4 .cur = cnt EmitSS.U c by rw [hV4F' _ (by intro; simp)]; simp [S2, S1, hC])
      set V5 := update V4 .cur (cnt EmitSS.U (c + 1))
      have ri2 := incr_run_cnt (M := MProg) (self := .rowNextJ) (next := .rowHead) rfl wV
        (show V5 .rowJ = cnt EmitSS.U j by
          simp only [V5, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
          rw [hV4F' _ (by intro; simp)]; simp [S2, S1, hJ])
      set V6 := update V5 .rowJ (cnt EmitSS.U (j + 1))
      have hV6Scr : edgeScratch V6 := by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hV4Scr
        exact ⟨by simp [V6, V5, h1], by simp [V6, V5, h2], by simp [V6, V5, h3],
          by simp [V6, V5, h4], by simp [V6, V5, h5], by simp [V6, V5, h6],
          by simp [V6, V5, h7]⟩
      obtain ⟨w, T, rrest, hTM, hTI, hTJ, hTL, hTC, hTT1, hTScr, hTOut, hTF⟩ :=
        ih (j + 1) (c + 1) ((6 + j, c) :: (6 + i, c) :: acc) wV V6
          (by simp only [V6, V5, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
              rw [hV4F' _ (by intro; simp)]; simp [S2])
          (by simp only [V6, V5, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
              rw [hV4F' _ (by intro; simp)]; simp [S2, S1, hI])
          (by simp [V6])
          (by simp only [V6, V5, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
              rw [hV4F' _ (by intro; simp)]; simp [S2, S1])
          (by simp [V6, V5])
          (by simp only [V6, V5, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
              rw [hV4F' _ (by intro; simp)]; simp [S2, S1, hT1])
          hV6Scr (by simpa [V6, V5, bitEncode_cons] using hV4Out)
      have hes : markedEdges ((List.range' j (true :: bs).length).map (i, ·)) (true :: bs) =
          (i, j) :: markedEdges ((List.range' (j + 1) bs.length).map (i, ·)) bs := by
        rw [List.length_cons, List.range'_succ, List.map_cons, markedEdges_cons_true]
      have hrun :=
        ((((((((((r1.trans r2).trans ru1).trans ru2).trans ru3).le le_rfl |>.trans ru4).trans
          (((rv1.trans rv2).trans rv3).le le_rfl)).trans rv4).trans
          ((ri1.trans ri2).le le_rfl)).trans rrest))
      refine ⟨w, T, hrun.mono ?_, hTM, hTI, by rw [hTJ]; congr 1; simp; omega, hTL,
        by rw [hes, List.length_cons, hTC]; congr 1; omega, hTT1, hTScr,
        by rw [hes, edgePrecList]; exact hTOut, ?_⟩
      · simp only [List.length_cons]
        nlinarith
      · intro k h1 h2 h3 h4 h5 h6
        rw [hTF k h1 h2 h3 h4 h5 h6]
        simp only [V6, V5, update_of_ne h2, update_of_ne h4]
        rw [hV4F' k h6]
        simp [S2, S1, h1, h3]

private theorem edgeWalk_run (n i c : ℕ) (hi : i ≤ n) (bits : List Bool) (acc : List (ℕ × ℕ))
    (v : Bool) (S : (k : MK) → List (MΓ k))
    (hLen : bits.length = (CliqueWalk.revPairsPrefix n i).length)
    (hM : S (.prep .matrix) = bits) (hI : S (.prep .n) = cnt EmitSS.U i)
    (hJ : S .rowJ = []) (hL : S .rowLeft = []) (hD : S .walkD = cnt EmitSS.U (n - i))
    (hC : S .cur = cnt EmitSS.U c) (hT1 : S .t1 = [])
    (hScr : edgeScratch S) (hOut : S (.edge .output) = bitEncode acc) :
    let es := markedEdges (CliqueWalk.revPairsPrefix n i) bits
    ∃ w T, RunLe MProg (i * (n * (1500 * (4 * n + c + bits.length) + 10000) + 6 * n + 12) + 1)
      ⟨some .walkHead, v, S⟩ ⟨some .dum0Head, w, T⟩ ∧
      T (.prep .matrix) = [] ∧ T (.prep .n) = [] ∧ T .rowJ = [] ∧ T .rowLeft = [] ∧
      T .walkD = cnt EmitSS.U n ∧ T .cur = cnt EmitSS.U (c + es.length) ∧ T .t1 = [] ∧
      edgeScratch T ∧ T (.edge .output) = bitEncode (edgePrecList c es acc) ∧
      ∀ k, k ≠ .prep .matrix → k ≠ .prep .n → k ≠ .rowJ → k ≠ .rowLeft → k ≠ .walkD →
        k ≠ .cur → k ≠ .t1 → (∀ e, MK.edge e ≠ k) → T k = S k := by
  induction i generalizing c bits acc v S with
  | zero =>
    obtain rfl : bits = [] := List.eq_nil_of_length_eq_zero hLen
    refine ⟨Flag.tag false, S,
      (decr_run_zero (M := MProg) (self := .walkHead) rfl v hI).le (by simp),
      hM, hI, hJ, hL, by simpa using hD, by simpa [markedEdges] using hC, hT1, hScr, hOut,
      fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ i ih =>
    let d := n - (i + 1)
    have hblen : bits.length = d + (CliqueWalk.revPairsPrefix n i).length := by
      simpa [CliqueWalk.revPairsPrefix, d] using hLen
    have htake : (bits.take d).length = d := by
      simp [Nat.min_eq_left (by omega : d ≤ bits.length)]
    have hdrop : (bits.drop d).length = (CliqueWalk.revPairsPrefix n i).length := by
      simp [hblen]
    have r1 := decr_run_cnt (M := MProg) (self := .walkHead) rfl v hI
    set S1 := update S (.prep .n) (cnt EmitSS.U i)
    have r2 := copy_run (M := MProg) (l₁ := .walkCpJ1) (l₂ := .walkCpJ2) (next := .walkIncJ)
      rfl rfl (by decide) (by decide) (by decide) i 0 (Flag.tag true) S1
      (by simp [S1]) (by simp [S1, hJ]) (by simp [S1, hT1])
    set S2 := update S1 .rowJ (cnt EmitSS.U (i + 0))
    have r3 := incr_run_cnt (M := MProg) (self := .walkIncJ) (next := .walkCpD1) rfl
      (Flag.tag false) (show S2 .rowJ = cnt EmitSS.U i by simp [S2])
    set S3 := update S2 .rowJ (cnt EmitSS.U (i + 1))
    have r4 := copy_run (M := MProg) (l₁ := .walkCpD1) (l₂ := .walkCpD2) (next := .rowHead)
      rfl rfl (by decide) (by decide) (by decide) d 0 (Flag.tag false) S3
      (by simp [S3, S2, S1, hD, d]) (by simp [S3, S2, S1, hL]) (by simp [S3, S2, S1, hT1])
    set S4 := update S3 .rowLeft (cnt EmitSS.U (d + 0))
    have h4Scr : edgeScratch S4 := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hScr
      exact ⟨by simp [S4, S3, S2, S1, h1], by simp [S4, S3, S2, S1, h2],
        by simp [S4, S3, S2, S1, h3], by simp [S4, S3, S2, S1, h4],
        by simp [S4, S3, S2, S1, h5], by simp [S4, S3, S2, S1, h6],
        by simp [S4, S3, S2, S1, h7]⟩
    obtain ⟨wR, S5, r5, h5M, h5I, h5J, h5L, h5C, h5T1, h5Scr, h5Out, h5F⟩ :=
      edgeRow_run i (i + 1) c (bits.take d) (bits.drop d) acc (Flag.tag false) S4
        (by simp [S4, S3, S2, S1, hM, List.take_append_drop])
        (by simp [S4, S3, S2, S1]) (by simp [S4, S3]) (by simp [S4, htake])
        (by simp [S4, S3, S2, S1, hC]) (by simp [S4, S3, S2, S1, hT1])
        h4Scr (by simp [S4, S3, S2, S1, hOut])
    rw [htake] at r5 h5J h5C h5Out
    let esRow := markedEdges ((List.range' (i + 1) d).map (i, ·)) (bits.take d)
    have hRowLe : esRow.length ≤ d := by
      have := (markedEdges_sublist ((List.range' (i + 1) d).map (i, ·)) (bits.take d)).length_le
      simpa [esRow] using this
    have r6 := xfer_run (M := MProg) (self := .walkReset) (next := .walkIncD) rfl
      (by simp) (by simp) EmitSS.U (i + 1 + d) wR S5 h5J
    set S6 := addU [] (i + 1 + d) (update S5 .rowJ [])
    have h6D : S6 .walkD = cnt EmitSS.U d := by
      change update S5 .rowJ [] .walkD = cnt EmitSS.U d
      rw [update_of_ne (by decide), h5F .walkD (by decide) (by decide) (by decide) (by decide)
        (by decide) (by intro; simp)]
      simp [S4, S3, S2, S1, hD, d]
    have r7 := incr_run_cnt (M := MProg) (self := .walkIncD) (next := .walkHead) rfl
      (Flag.tag false) h6D
    set S7 := update S6 .walkD (cnt EmitSS.U (d + 1))
    have h7Scr : edgeScratch S7 := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h5Scr
      exact ⟨by simp [S7, S6, addU, h1], by simp [S7, S6, addU, h2],
        by simp [S7, S6, addU, h3], by simp [S7, S6, addU, h4],
        by simp [S7, S6, addU, h5], by simp [S7, S6, addU, h6],
        by simp [S7, S6, addU, h7]⟩
    obtain ⟨w, T, r8, hTM, hTI, hTJ, hTL, hTD, hTC, hTT1, hTScr, hTOut, hTF⟩ :=
      ih (c + esRow.length) (by omega) (bits.drop d) (edgePrecList c esRow acc)
        (Flag.tag false) S7 hdrop
        (by simpa [S7, S6, addU] using h5M) (by simpa [S7, S6, addU] using h5I)
        (by simp [S7, S6, addU]) (by simpa [S7, S6, addU] using h5L)
        (by simp [S7, show d + 1 = n - i by omega])
        (by simpa [S7, S6, addU, esRow] using h5C) (by simpa [S7, S6, addU] using h5T1)
        h7Scr (by simpa [S7, S6, addU, esRow] using h5Out)
    have hes : markedEdges (CliqueWalk.revPairsPrefix n (i + 1)) bits =
        esRow ++ markedEdges (CliqueWalk.revPairsPrefix n i) (bits.drop d) := by
      rw [CliqueWalk.revPairsPrefix]
      conv_lhs => rw [← List.take_append_drop d bits]
      rw [markedEdges_append (by simp [htake, d])]
    have hrun :=
      ((((((r1.trans r2).trans r3).trans r4).le le_rfl |>.trans r5).trans
        ((r6.trans r7).le le_rfl)).trans r8)
    refine ⟨w, T, hrun.mono ?_, hTM, hTI, hTJ, hTL, hTD,
      by rw [hes, List.length_append, hTC]; congr 1; omega, hTT1, hTScr,
      by rw [hes, edgePrecList_append]; exact hTOut, ?_⟩
    · have h1 : d ≤ n := by omega
      have h2 : i + (i + 1) + c + 2 * d ≤ 4 * n + c + bits.length := by omega
      have h3 : c + esRow.length + (bits.drop d).length ≤ c + bits.length := by
        rw [List.length_drop]; omega
      set A := n * (1500 * (4 * n + c + bits.length) + 10000)
      have hstep : d * (1500 * (i + (i + 1) + c + 2 * d) + 10000) ≤ A :=
        Nat.mul_le_mul h1 (by omega)
      have htail : i * (n * (1500 * (4 * n + (c + esRow.length) + (bits.drop d).length) + 10000) +
          6 * n + 12) ≤ i * (A + 6 * n + 12) :=
        Nat.mul_le_mul_left i
          (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left n (by omega)) _) _)
      rw [Nat.succ_mul i]
      omega
    · intro k h1 h2 h3 h4 h5 h6 h7 h8
      rw [hTF k h1 h2 h3 h4 h5 h6 h7 h8]
      simp only [S7, S6, addU, update_of_ne h5, update_of_ne h3]
      rw [h5F k h1 h3 h4 h6 h7 h8]
      simp [S4, S3, S2, S1, h2, h3, h4]

private theorem dum0_run (m c : ℕ) (acc : List (ℕ × ℕ)) (v : Bool) (S : (k : MK) → List (MΓ k))
    (hL : S .l0 = cnt EmitSS.U m) (hC : S .cur = cnt EmitSS.U c) (hT1 : S .t1 = [])
    (hScr : edgeScratch S) (hOut : S (.edge .output) = bitEncode acc) :
    ∃ w T, RunLe MProg (m * (1500 * (c + m) + 2000) + 1)
      ⟨some .dum0Head, v, S⟩ ⟨some .dum1Head, w, T⟩ ∧
      T .l0 = [] ∧ T .cur = cnt EmitSS.U (c + m) ∧ T .t1 = [] ∧
      edgeScratch T ∧ T (.edge .output) = bitEncode (dummyPrec0 m c acc) ∧
      ∀ k, k ≠ .l0 → k ≠ .cur → k ≠ .t1 → (∀ e, MK.edge e ≠ k) → T k = S k := by
  induction m generalizing c acc v S with
  | zero =>
    refine ⟨Flag.tag false, S,
      (decr_run_zero (M := MProg) (self := .dum0Head) rfl v hL).le (by simp),
      hL, by simpa using hC, hT1, hScr, hOut, fun _ _ _ _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨hA0, hS0, hH0, hT0, hX0, hO0, hB0⟩ := hScr
    have r1 := decr_run_cnt (M := MProg) (self := .dum0Head) rfl v hL
    set S1 := update S .l0 (cnt EmitSS.U m)
    have ra1 := copy_run (M := MProg) (l₁ := .dum0a1) (l₂ := .dum0a2)
      (next := .emit .dum0a (.code false (.emit .hv))) rfl rfl (by decide) (by decide) (by decide)
      c 0 (Flag.tag true) S1 (by simp [S1, hC]) (by simp [S1, hA0]) (by simp [S1, hT1])
    set A1 := update S1 (.edge (.local .A)) (cnt EmitSS.U (c + 0))
    obtain ⟨wa, A2, ra2, hA2Out, hA2Scr, hA2F⟩ := emitPair_run .dum0a c 0 (bitEncode acc)
      (Flag.tag false) A1 (by simp [A1]) (by simp [A1, S1, hS0])
      (by simp [A1, S1, hH0]) (by simp [A1, S1, hT0]) (by simp [A1, S1, hX0])
      (by simp [A1, S1, hO0]) (by simp [A1, S1, hB0]) (by simp [A1, S1, hOut])
    obtain ⟨hA2, hS2, hH2, hT2, hX2, hO2, hB2⟩ := hA2Scr
    have rb1 := copy_run (M := MProg) (l₁ := .dum0b1) (l₂ := .dum0b2) (next := .dum0b3)
      rfl rfl (by decide) (by decide) (by decide) c 0 wa A2
      (by rw [hA2F _ (by intro; simp)]; simp [A1, S1, hC]) hA2
      (by rw [hA2F _ (by intro; simp)]; simp [A1, S1, hT1])
    set B1 := update A2 (.edge (.local .A)) (cnt EmitSS.U (c + 0))
    have rb2 := incr_run_cnt (M := MProg) (self := .dum0b3)
      (next := .emit .dum0b (.code false (.emit .hv))) rfl (Flag.tag false)
      (show B1 (.edge .second) = cnt EmitSS.U 0 by simp [B1, hS2])
    set B2 := update B1 (.edge .second) (cnt EmitSS.U 1)
    obtain ⟨wb, B3, rb3, hB3Out, hB3Scr, hB3F⟩ := emitPair_run .dum0b c 1
      (bitEncode ((c, 0) :: acc)) (Flag.tag false) B2 (by simp [B2, B1]) (by simp [B2])
      (by simp [B2, B1, hH2]) (by simp [B2, B1, hT2]) (by simp [B2, B1, hX2])
      (by simp [B2, B1, hO2]) (by simp [B2, B1, hB2])
      (by simpa [B2, B1, bitEncode_cons] using hA2Out)
    have hB3F' : ∀ k, (∀ e, MK.edge e ≠ k) → B3 k = S1 k := fun k hk => by
      rw [hB3F k hk]
      simp only [B2, B1, update_of_ne (hk _).symm]
      rw [hA2F k hk]
      simp [A1, (hk _).symm]
    have rinc := incr_run_cnt (M := MProg) (self := .dum0Inc) (next := .dum0Head) rfl wb
      (show B3 .cur = cnt EmitSS.U c by rw [hB3F' _ (by intro; simp)]; simp [S1, hC])
    set B4 := update B3 .cur (cnt EmitSS.U (c + 1))
    have hB4Scr : edgeScratch B4 := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hB3Scr
      exact ⟨by simp [B4, h1], by simp [B4, h2], by simp [B4, h3], by simp [B4, h4],
        by simp [B4, h5], by simp [B4, h6], by simp [B4, h7]⟩
    obtain ⟨w, T, rrest, hTL, hTC, hTT1, hTScr, hTOut, hTF⟩ :=
      ih (c + 1) ((c, 1) :: (c, 0) :: acc) wb B4
        (by simp only [B4, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
            rw [hB3F' _ (by intro; simp)]; simp [S1])
        (by simp [B4])
        (by simp only [B4, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
            rw [hB3F' _ (by intro; simp)]; simp [S1, hT1])
        hB4Scr (by simpa [B4, bitEncode_cons] using hB3Out)
    have hrun :=
      ((((r1.trans ra1).le le_rfl |>.trans ra2).trans ((rb1.trans rb2).le le_rfl)).trans rb3).trans
        ((rinc.le le_rfl).trans rrest)
    refine ⟨w, T, hrun.mono ?_, hTL, by rw [hTC]; congr 1; omega, hTT1, hTScr, hTOut, ?_⟩
    · nlinarith
    · intro k h1 h2 h3 h4
      rw [hTF k h1 h2 h3 h4]
      simp only [B4, update_of_ne h2]
      rw [hB3F' k h4]
      simp [S1, h1]

private theorem dum1_run (m c : ℕ) (acc : List (ℕ × ℕ)) (v : Bool) (S : (k : MK) → List (MΓ k))
    (hL : S .l1 = cnt EmitSS.U m) (hC : S .cur = cnt EmitSS.U c) (hT1 : S .t1 = [])
    (hScr : edgeScratch S) (hOut : S (.edge .output) = bitEncode acc) :
    ∃ w T, RunLe MProg (m * (1500 * (c + m) + 5000) + 1)
      ⟨some .dum1Head, v, S⟩ ⟨some .dum2Head, w, T⟩ ∧
      T .l1 = [] ∧ T .cur = cnt EmitSS.U (c + m) ∧ T .t1 = [] ∧
      edgeScratch T ∧ T (.edge .output) = bitEncode (dummyPrec1 m c acc) ∧
      ∀ k, k ≠ .l1 → k ≠ .cur → k ≠ .t1 → (∀ e, MK.edge e ≠ k) → T k = S k := by
  induction m generalizing c acc v S with
  | zero =>
    refine ⟨Flag.tag false, S,
      (decr_run_zero (M := MProg) (self := .dum1Head) rfl v hL).le (by simp),
      hL, by simpa using hC, hT1, hScr, hOut, fun _ _ _ _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨hA0, hS0, hH0, hT0, hX0, hO0, hB0⟩ := hScr
    have r1 := decr_run_cnt (M := MProg) (self := .dum1Head) rfl v hL
    set S1 := update S .l1 (cnt EmitSS.U m)
    have ra1 := emit_run (M := MProg) (self := .dum1a1) (next := .dum1a2)
      (k := .edge (.local .A)) (xs := cnt EmitSS.U 2) rfl (Flag.tag true) S1
    set A1 := update S1 (.edge (.local .A)) ((cnt EmitSS.U 2).reverse ++ S1 (.edge (.local .A)))
    have hA1A : A1 (.edge (.local .A)) = cnt EmitSS.U 2 := by
      simp [A1, S1, hA0, cnt]
    have ra2 := copy_run (M := MProg) (l₁ := .dum1a2) (l₂ := .dum1a3)
      (next := .emit .dum1a (.code false (.emit .hv))) rfl rfl (by decide) (by decide) (by decide)
      c 0 (Flag.tag true) A1 (by simp [A1, S1, hC]) (by simp [A1, S1, hS0])
      (by simp [A1, S1, hT1])
    set A2 := update A1 (.edge .second) (cnt EmitSS.U (c + 0))
    obtain ⟨wa, A3, ra3, hA3Out, hA3Scr, hA3F⟩ := emitPair_run .dum1a 2 c (bitEncode acc)
      (Flag.tag false) A2 (by simp [A2, hA1A]) (by simp [A2])
      (by simp [A2, A1, S1, hH0]) (by simp [A2, A1, S1, hT0]) (by simp [A2, A1, S1, hX0])
      (by simp [A2, A1, S1, hO0]) (by simp [A2, A1, S1, hB0]) (by simp [A2, A1, S1, hOut])
    obtain ⟨hA3, hS3, hH3, hT3, hX3, hO3, hB3⟩ := hA3Scr
    have rb1 := copy_run (M := MProg) (l₁ := .dum1b1) (l₂ := .dum1b2) (next := .dum1b3)
      rfl rfl (by decide) (by decide) (by decide) c 0 wa A3
      (by rw [hA3F _ (by intro; simp)]; simp [A2, A1, S1, hC]) hA3
      (by rw [hA3F _ (by intro; simp)]; simp [A2, A1, S1, hT1])
    set B1 := update A3 (.edge (.local .A)) (cnt EmitSS.U (c + 0))
    have rb2 := emit_run (M := MProg) (self := .dum1b3)
      (next := .emit .dum1b (.code false (.emit .hv)))
      (k := .edge .second) (xs := cnt EmitSS.U 3) rfl (Flag.tag false) B1
    set B2 := update B1 (.edge .second) ((cnt EmitSS.U 3).reverse ++ B1 (.edge .second))
    have hB2S : B2 (.edge .second) = cnt EmitSS.U 3 := by
      simp [B2, B1, hS3, cnt]
    obtain ⟨wb, B3, rb3, hB3Out, hB3Scr, hB3F⟩ := emitPair_run .dum1b c 3
      (bitEncode ((2, c) :: acc)) (Flag.tag false) B2 (by simp [B2, B1]) hB2S
      (by simp [B2, B1, hH3]) (by simp [B2, B1, hT3]) (by simp [B2, B1, hX3])
      (by simp [B2, B1, hO3]) (by simp [B2, B1, hB3])
      (by simpa [B2, B1, bitEncode_cons] using hA3Out)
    have hB3F' : ∀ k, (∀ e, MK.edge e ≠ k) → B3 k = S1 k := fun k hk => by
      rw [hB3F k hk]
      simp only [B2, B1, update_of_ne (hk _).symm]
      rw [hA3F k hk]
      simp [A2, A1, (hk _).symm]
    have rinc := incr_run_cnt (M := MProg) (self := .dum1Inc) (next := .dum1Head) rfl wb
      (show B3 .cur = cnt EmitSS.U c by rw [hB3F' _ (by intro; simp)]; simp [S1, hC])
    set B4 := update B3 .cur (cnt EmitSS.U (c + 1))
    have hB4Scr : edgeScratch B4 := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hB3Scr
      exact ⟨by simp [B4, h1], by simp [B4, h2], by simp [B4, h3], by simp [B4, h4],
        by simp [B4, h5], by simp [B4, h6], by simp [B4, h7]⟩
    obtain ⟨w, T, rrest, hTL, hTC, hTT1, hTScr, hTOut, hTF⟩ :=
      ih (c + 1) ((c, 3) :: (2, c) :: acc) wb B4
        (by simp only [B4, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
            rw [hB3F' _ (by intro; simp)]; simp [S1])
        (by simp [B4])
        (by simp only [B4, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
            rw [hB3F' _ (by intro; simp)]; simp [S1, hT1])
        hB4Scr (by simpa [B4, bitEncode_cons] using hB3Out)
    have hrun :=
      (((((r1.trans ra1).trans ra2).le le_rfl |>.trans ra3).trans
        ((rb1.trans rb2).le le_rfl)).trans rb3).trans ((rinc.le le_rfl).trans rrest)
    refine ⟨w, T, hrun.mono ?_, hTL, by rw [hTC]; congr 1; omega, hTT1, hTScr, hTOut, ?_⟩
    · nlinarith
    · intro k h1 h2 h3 h4
      rw [hTF k h1 h2 h3 h4]
      simp only [B4, update_of_ne h2]
      rw [hB3F' k h4]
      simp [S1, h1]

private theorem dum2_run (m c : ℕ) (acc : List (ℕ × ℕ)) (v : Bool) (S : (k : MK) → List (MΓ k))
    (hL : S .l2 = cnt EmitSS.U m) (hC : S .cur = cnt EmitSS.U c) (hT1 : S .t1 = [])
    (hScr : edgeScratch S) (hOut : S (.edge .output) = bitEncode acc) :
    ∃ w T, RunLe MProg (m * (1500 * (c + m) + 8000) + 1)
      ⟨some .dum2Head, v, S⟩ ⟨some .asmK1, w, T⟩ ∧
      T .l2 = [] ∧ T .cur = cnt EmitSS.U (c + m) ∧ T .t1 = [] ∧
      edgeScratch T ∧ T (.edge .output) = bitEncode (dummyPrec2 m c acc) ∧
      ∀ k, k ≠ .l2 → k ≠ .cur → k ≠ .t1 → (∀ e, MK.edge e ≠ k) → T k = S k := by
  induction m generalizing c acc v S with
  | zero =>
    refine ⟨Flag.tag false, S,
      (decr_run_zero (M := MProg) (self := .dum2Head) rfl v hL).le (by simp),
      hL, by simpa using hC, hT1, hScr, hOut, fun _ _ _ _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨hA0, hS0, hH0, hT0, hX0, hO0, hB0⟩ := hScr
    have r1 := decr_run_cnt (M := MProg) (self := .dum2Head) rfl v hL
    set S1 := update S .l2 (cnt EmitSS.U m)
    have ra1 := emit_run (M := MProg) (self := .dum2a1) (next := .dum2a2)
      (k := .edge (.local .A)) (xs := cnt EmitSS.U 4) rfl (Flag.tag true) S1
    set A1 := update S1 (.edge (.local .A)) ((cnt EmitSS.U 4).reverse ++ S1 (.edge (.local .A)))
    have hA1A : A1 (.edge (.local .A)) = cnt EmitSS.U 4 := by
      simp [A1, S1, hA0, cnt]
    have ra2 := copy_run (M := MProg) (l₁ := .dum2a2) (l₂ := .dum2a3)
      (next := .emit .dum2a (.code false (.emit .hv))) rfl rfl (by decide) (by decide) (by decide)
      c 0 (Flag.tag true) A1 (by simp [A1, S1, hC]) (by simp [A1, S1, hS0])
      (by simp [A1, S1, hT1])
    set A2 := update A1 (.edge .second) (cnt EmitSS.U (c + 0))
    obtain ⟨wa, A3, ra3, hA3Out, hA3Scr, hA3F⟩ := emitPair_run .dum2a 4 c (bitEncode acc)
      (Flag.tag false) A2 (by simp [A2, hA1A]) (by simp [A2])
      (by simp [A2, A1, S1, hH0]) (by simp [A2, A1, S1, hT0]) (by simp [A2, A1, S1, hX0])
      (by simp [A2, A1, S1, hO0]) (by simp [A2, A1, S1, hB0]) (by simp [A2, A1, S1, hOut])
    obtain ⟨hA3, hS3, hH3, hT3, hX3, hO3, hB3⟩ := hA3Scr
    have rb1 := emit_run (M := MProg) (self := .dum2b1) (next := .dum2b2)
      (k := .edge (.local .A)) (xs := cnt EmitSS.U 5) rfl wa A3
    set B1 := update A3 (.edge (.local .A)) ((cnt EmitSS.U 5).reverse ++ A3 (.edge (.local .A)))
    have hB1A : B1 (.edge (.local .A)) = cnt EmitSS.U 5 := by
      simp [B1, hA3, cnt]
    have rb2 := copy_run (M := MProg) (l₁ := .dum2b2) (l₂ := .dum2b3)
      (next := .emit .dum2b (.code false (.emit .hv))) rfl rfl (by decide) (by decide) (by decide)
      c 0 wa B1
      (by simp only [B1, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
          rw [hA3F _ (by intro; simp)]; simp [A2, A1, S1, hC])
      (by simp [B1, hS3])
      (by simp only [B1, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
          rw [hA3F _ (by intro; simp)]; simp [A2, A1, S1, hT1])
    set B2 := update B1 (.edge .second) (cnt EmitSS.U (c + 0))
    obtain ⟨wb, B3, rb3, hB3Out, hB3Scr, hB3F⟩ := emitPair_run .dum2b 5 c
      (bitEncode ((4, c) :: acc)) (Flag.tag false) B2 (by simp [B2, hB1A]) (by simp [B2])
      (by simp [B2, B1, hH3]) (by simp [B2, B1, hT3]) (by simp [B2, B1, hX3])
      (by simp [B2, B1, hO3]) (by simp [B2, B1, hB3])
      (by simpa [B2, B1, bitEncode_cons] using hA3Out)
    have hB3F' : ∀ k, (∀ e, MK.edge e ≠ k) → B3 k = S1 k := fun k hk => by
      rw [hB3F k hk]
      simp only [B2, B1, update_of_ne (hk _).symm]
      rw [hA3F k hk]
      simp [A2, A1, (hk _).symm]
    have rinc := incr_run_cnt (M := MProg) (self := .dum2Inc) (next := .dum2Head) rfl wb
      (show B3 .cur = cnt EmitSS.U c by rw [hB3F' _ (by intro; simp)]; simp [S1, hC])
    set B4 := update B3 .cur (cnt EmitSS.U (c + 1))
    have hB4Scr : edgeScratch B4 := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hB3Scr
      exact ⟨by simp [B4, h1], by simp [B4, h2], by simp [B4, h3], by simp [B4, h4],
        by simp [B4, h5], by simp [B4, h6], by simp [B4, h7]⟩
    obtain ⟨w, T, rrest, hTL, hTC, hTT1, hTScr, hTOut, hTF⟩ :=
      ih (c + 1) ((5, c) :: (4, c) :: acc) wb B4
        (by simp only [B4, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
            rw [hB3F' _ (by intro; simp)]; simp [S1])
        (by simp [B4])
        (by simp only [B4, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
            rw [hB3F' _ (by intro; simp)]; simp [S1, hT1])
        hB4Scr (by simpa [B4, bitEncode_cons] using hB3Out)
    have hrun :=
      (((((r1.trans ra1).trans ra2).le le_rfl |>.trans ra3).trans
        ((rb1.trans rb2).le le_rfl)).trans rb3).trans ((rinc.le le_rfl).trans rrest)
    refine ⟨w, T, hrun.mono ?_, hTL, by rw [hTC]; congr 1; omega, hTT1, hTScr, hTOut, ?_⟩
    · nlinarith
    · intro k h1 h2 h3 h4
      rw [hTF k h1 h2 h3 h4]
      simp only [B4, update_of_ne h2]
      rw [hB3F' k h4]
      simp [S1, h1]

private theorem delimit_bitEncode_replicate_one (N : ℕ) :
    delimit (bitEncode (List.replicate N (1 : ℕ))) =
      rep [true, true, true, true, true, false] N ++ [false] := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have h1 : bitEncode (List.replicate (N + 1) (1 : ℕ)) =
        [true, true, false] ++ bitEncode (List.replicate N (1 : ℕ)) := rfl
    rw [h1]
    change true :: true :: true :: true :: true :: false ::
        delimit (bitEncode (List.replicate N (1 : ℕ))) = _
    rw [ih, rep_succ]
    rfl

private theorem asm_run (b : ℕ) (prec : List (ℕ × ℕ)) (v : Bool) (S : (k : MK) → List (MΓ k))
    (hCur : S .cur = cnt EmitSS.U (3 * b)) (hB : S .b = cnt EmitSS.U b)
    (hT1 : S .t1 = []) (hScr : edgeScratch S) (hOut : S (.edge .output) = bitEncode prec) :
    ∃ w T, RunLe MProg (5000 * b + 3 * (bitEncode prec).length + 700)
      ⟨some .asmK1, v, S⟩ ⟨some .done, w, T⟩ ∧
      T (.edge (.local .O)) =
        bitEncode ((List.replicate (3 * b) 1, b, prec, 6 * b) :
          PrecedenceConstrainedSchedulingInstance) := by
  obtain ⟨hA0, _, hH0, hT0, hX0, hO0, hB0⟩ := hScr
  have r1 := copy_run (M := MProg) (l₁ := .asmK1) (l₂ := .asmK2) (next := .asmK3)
    rfl rfl (by decide) (by decide) (by decide) (3 * b) 0 v S hCur hA0 hT1
  set S1 := update S (.edge (.local .A)) (cnt EmitSS.U (3 * b + 0))
  have r2 := copy_run (M := MProg) (l₁ := .asmK3) (l₂ := .asmK4)
    (next := .code false (.emit .hv)) rfl rfl (by decide) (by decide) (by decide)
    (3 * b) (3 * b) (Flag.tag false) S1 (by simp [S1, hCur]) (by simp [S1]) (by simp [S1, hT1])
  set S2 := update S1 (.edge (.local .A)) (cnt EmitSS.U (3 * b + 3 * b))
  obtain ⟨w3, S3, r3, h3O, h3A, h3H, h3T, h3X, h3F⟩ := codeNat_run false (6 * b) []
    (Flag.tag false) S2 (by simp [S2]; omega)
    (by simp [S2, S1, hH0]) (by simp [S2, S1, hT0]) (by simp [S2, S1, hX0])
    (by simp [S2, S1, hO0])
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at r3 h3O
  obtain ⟨S4, r4, -, h4Buf, h4F⟩ := emitFrame_run (M := MProg) (self := .asmPrecFrame)
    (next := .asmPrecMove) (a := .edge .output) (b := .edge .buffer) (d := some) (g := id)
    rfl (by decide) id (fun _ => rfl) (bitEncode prec) [] w3 S3 rfl
    (by rw [h3F _ (by intro; simp)]; simp [S2, S1, hOut])
  have h4Buf' : S4 (.edge .buffer) = (delimit (bitEncode prec)).reverse := by
    rw [h4Buf, h3F _ (by intro; simp)]; simp [S2, S1, hB0]
  obtain ⟨w5, S5, r5, -, h5O, h5F⟩ := moveB_run (M := MProg) (self := .asmPrecMove) (next := .asmB)
    (a := .edge .buffer) (b := .edge (.local .O)) (d := some) (g := id) rfl (by decide)
    (delimit (bitEncode prec)).reverse (delimit (bitEncode prec)).reverse [] false S4
    (by simpa using h4Buf') (by simp [IsBitBlock]) rfl
  have h5O' : S5 (.edge (.local .O)) = delimit (bitEncode prec) ++ encodeNat (6 * b) := by
    rw [h5O, h4F _ (by decide) (by decide), h3O]; simp
  have h5_rest (k : MK) (h1 : k ≠ .edge .output) (h2 : k ≠ .edge .buffer)
      (h3 : k ≠ .edge (.local .O)) : S5 k = S3 k :=
    (h5F k h2 h3).trans (h4F k h1 h2)
  have r6 := xfer_run (M := MProg) (self := .asmB) (next := .code true (.emit .hv)) rfl
    (by simp [List.NodupKeys]) (by decide) EmitSS.U b w5 S5
    (by rw [h5_rest _ (by decide) (by decide) (by decide), h3F _ (by intro; simp)]
        simp [S2, S1, hB])
  set S6 := addU [⟨.edge (.local .A), EmitSS.U⟩] b (update S5 .b [])
  obtain ⟨w7, S7, r7, h7O, -, -, -, -, h7F⟩ := codeNat_run true b
    (delimit (bitEncode prec) ++ encodeNat (6 * b)) (Flag.tag false) S6
    (by simp [S6, addU, h5_rest (.edge (.local .A)) (by decide) (by decide) (by decide), h3A])
    (by simp [S6, addU, h5_rest (.edge (.local .H)) (by decide) (by decide) (by decide), h3H])
    (by simp [S6, addU, h5_rest (.edge (.local .T)) (by decide) (by decide) (by decide), h3T])
    (by simp [S6, addU, h5_rest (.edge (.local .X)) (by decide) (by decide) (by decide), h3X])
    (by simp [S6, addU, h5O'])
  simp only [↓reduceIte] at r7 h7O
  have r8 := emitR_run (M := MProg) (self := .asmLsEnd) (next := .asmLs)
    (k := .edge (.local .O)) (ys := [false]) rfl w7 S7
  set S8 := update S7 (.edge (.local .O)) ([false] ++ S7 (.edge (.local .O)))
  have h8Cur : S8 .cur = cnt EmitSS.U (3 * b) := by
    simp only [S8, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [h7F _ (by intro; simp)]
    simp only [S6, addU, List.dlookup, Option.elim, update_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true]
    rw [h5_rest _ (by decide) (by decide) (by decide), h3F _ (by intro; simp)]
    simp [S2, S1, hCur]
  have r9 := xferE_run (M := MProg) (self := .asmLs) (next := .done)
    (k := .cur) (o := .edge (.local .O)) (ys := [true, true, true, true, true, false])
    rfl (by decide) EmitSS.U (3 * b) w7 S8 h8Cur
  set T := update (update S8 .cur []) (.edge (.local .O))
    (rep [true, true, true, true, true, false] (3 * b) ++ S8 (.edge (.local .O)))
  have hrun :=
    (((((((r1.trans r2).le le_rfl |>.trans r3).trans (r4.le le_rfl)).trans (r5.le le_rfl)).trans
      (r6.le le_rfl)).trans r7).trans ((r8.trans r9).le le_rfl))
  refine ⟨Flag.tag false, T, hrun.mono ?_, ?_⟩
  · rw [List.length_reverse, length_delimit]
    omega
  · simp only [T, update_self, S8, h7O]
    rw [← List.append_assoc, ← delimit_bitEncode_replicate_one]
    rfl

private theorem encodePairList_length_le (M : ℕ) (ps : List (ℕ × ℕ))
    (h : ∀ p ∈ ps, p.1 ≤ M ∧ p.2 ≤ M) :
    (bitEncode ps).length ≤ ps.length * (6 * M + 3) := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    have hp := h p (by simp)
    have h1 : (bitEncode p.1).length ≤ M := (EmitSS.encodeNat_length_le p.1).trans hp.1
    have h2 : (bitEncode p.2).length ≤ M := (EmitSS.encodeNat_length_le p.2).trans hp.2
    have ht := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    change (delimit (bitEncode p) ++ bitEncode ps).length ≤ _
    rw [List.length_cons, Nat.succ_mul, List.length_append, length_delimit]
    change 2 * (delimit (bitEncode p.1) ++ bitEncode p.2).length + 1 + _ ≤ _
    rw [List.length_append, length_delimit]
    omega

private theorem edgePrecList_length (c : ℕ) (es acc : List (ℕ × ℕ)) :
    (edgePrecList c es acc).length = 2 * es.length + acc.length := by
  induction es generalizing c acc with
  | nil => simp [edgePrecList]
  | cons p es ih =>
    obtain ⟨u, v⟩ := p
    rw [edgePrecList, ih, List.length_cons, List.length_cons, List.length_cons]
    omega

private theorem dummyPrec0_length (m c : ℕ) (acc : List (ℕ × ℕ)) :
    (dummyPrec0 m c acc).length = 2 * m + acc.length := by
  induction m generalizing c acc with
  | zero => simp [dummyPrec0]
  | succ m ih =>
    rw [dummyPrec0, ih, List.length_cons, List.length_cons]
    omega

private theorem dummyPrec1_length (m c : ℕ) (acc : List (ℕ × ℕ)) :
    (dummyPrec1 m c acc).length = 2 * m + acc.length := by
  induction m generalizing c acc with
  | zero => simp [dummyPrec1]
  | succ m ih =>
    rw [dummyPrec1, ih, List.length_cons, List.length_cons]
    omega

private theorem dummyPrec2_length (m c : ℕ) (acc : List (ℕ × ℕ)) :
    (dummyPrec2 m c acc).length = 2 * m + acc.length := by
  induction m generalizing c acc with
  | zero => simp [dummyPrec2]
  | succ m ih =>
    rw [dummyPrec2, ih, List.length_cons, List.length_cons]
    omega

private theorem bounded_total_step_bound {k n L : ℕ} {bits : List Bool}
    (hlen : L = k + n + bits.length + 2) (hbits : bits.length = (pairs n).length)
    (hkn : k ≤ n) (hkpe : k.choose 2 ≤ bits.count true) :
    let e := bits.count true
    let re := (revEdgesOfBits n bits).length
    20 * (L + 1) ^ 2 + (2 * bits.reverse.length + 2) + (3 * n + k + 4) +
      (3 * e + k.choose 2 + 4) + (3 * n + 2 * e + k + k.choose 2 + 9) +
      (n * (n * (1500 * (4 * n + (6 + n) + bits.reverse.length) + 10000) + 6 * n + 12) + 1) +
      (schedL0 k n re * (1500 * (schedBase0 n re + schedL0 k n re) + 2000) + 1) +
      (schedL1 k re * (1500 * (schedBase1 k n re + schedL1 k re) + 5000) + 1) +
      (schedL2 k n * (1500 * (schedBase2 k n re + schedL2 k n) + 8000) + 1) +
      (5000 * schedB n re + 3 * (bitEncode (schedPrec k n bits)).length + 700) ≤
    300000 * (L + 1) ^ 3 := by
  dsimp only
  set e := bits.count true
  have he_le : e ≤ bits.length := List.count_le_length
  have he_eq : (revEdgesOfBits n bits).length = e := revEdges_length hbits
  have hkpe' : k.choose 2 ≤ (revEdgesOfBits n bits).length := by rwa [he_eq]
  have htotal : schedBase2 k n (revEdgesOfBits n bits).length + schedL2 k n =
      3 * schedB n (revEdgesOfBits n bits).length := sched_total_eq hkn hkpe'
  have hprec_len : (schedPrec k n bits).length ≤ 14 * (L + 1) := by
    unfold schedPrec
    rw [dummyPrec2_length, dummyPrec1_length, dummyPrec0_length, edgePrecList_length]
    simp only [anchorPrec, List.length_cons, List.length_nil, he_eq, schedL0, schedL1, schedL2]
    omega
  have hprec_bits : (bitEncode (schedPrec k n bits)).length ≤
      (schedPrec k n bits).length * (6 * (3 * schedB n (revEdgesOfBits n bits).length) + 3) :=
    encodePairList_length_le _ _ fun p hp => by
      have hbd := schedPrec_bounds hkn hkpe' hp
      exact ⟨hbd.1.le, hbd.2.1.le⟩
  have hb_le : schedB n (revEdgesOfBits n bits).length ≤ 2 * L + 3 := by
    rw [he_eq]; simp only [schedB]; omega
  have hprec_bits' : (bitEncode (schedPrec k n bits)).length ≤ 1000 * (L + 1) ^ 2 := by
    calc (bitEncode (schedPrec k n bits)).length
        ≤ (14 * (L + 1)) * (6 * (3 * (2 * L + 3)) + 3) :=
          hprec_bits.trans (Nat.mul_le_mul hprec_len (by omega))
      _ ≤ 1000 * (L + 1) ^ 2 := by nlinarith
  have hrev_len : bits.reverse.length = bits.length := List.length_reverse
  have hwalk_le : n * (n * (1500 * (4 * n + (6 + n) + bits.reverse.length) + 10000) +
      6 * n + 12) + 1 ≤ 30000 * (L + 1) ^ 3 := by
    rw [hrev_len]
    have h2 : 1500 * (4 * n + (6 + n) + bits.length) + 10000 ≤ 19000 * (L + 1) := by omega
    have h3 : n * (1500 * (4 * n + (6 + n) + bits.length) + 10000) ≤
        (L + 1) * (19000 * (L + 1)) := Nat.mul_le_mul (by omega) h2
    have h4 : n * (1500 * (4 * n + (6 + n) + bits.length) + 10000) + 6 * n + 12 ≤
        20000 * (L + 1) ^ 2 := by nlinarith
    have h5 : n * (n * (1500 * (4 * n + (6 + n) + bits.length) + 10000) + 6 * n + 12) ≤
        (L + 1) * (20000 * (L + 1) ^ 2) := Nat.mul_le_mul (by omega) h4
    nlinarith
  have hd0_le : schedL0 k n (revEdgesOfBits n bits).length *
      (1500 * (schedBase0 n (revEdgesOfBits n bits).length +
        schedL0 k n (revEdgesOfBits n bits).length) + 2000) + 1 ≤ 40000 * (L + 1) ^ 2 := by
    have ha : schedL0 k n (revEdgesOfBits n bits).length ≤ 2 * (L + 1) := by
      rw [he_eq]; simp only [schedL0]; omega
    have hb' : schedBase0 n (revEdgesOfBits n bits).length +
        schedL0 k n (revEdgesOfBits n bits).length ≤ 9 * (L + 1) := by
      rw [he_eq]; simp only [schedBase0, schedL0]; omega
    have hmul : schedL0 k n (revEdgesOfBits n bits).length *
        (1500 * (schedBase0 n (revEdgesOfBits n bits).length +
          schedL0 k n (revEdgesOfBits n bits).length) + 2000) ≤
        (2 * (L + 1)) * (1500 * (9 * (L + 1)) + 2000) := Nat.mul_le_mul ha (by omega)
    nlinarith
  have hd1_le : schedL1 k (revEdgesOfBits n bits).length *
      (1500 * (schedBase1 k n (revEdgesOfBits n bits).length +
        schedL1 k (revEdgesOfBits n bits).length) + 5000) + 1 ≤ 40000 * (L + 1) ^ 2 := by
    have ha : schedL1 k (revEdgesOfBits n bits).length ≤ 2 * (L + 1) := by
      rw [he_eq]; simp only [schedL1]; omega
    have hb' : schedBase1 k n (revEdgesOfBits n bits).length +
        schedL1 k (revEdgesOfBits n bits).length ≤ 9 * (L + 1) := by
      rw [he_eq]; simp only [schedBase1, schedBase0, schedL0, schedL1]; omega
    have hmul : schedL1 k (revEdgesOfBits n bits).length *
        (1500 * (schedBase1 k n (revEdgesOfBits n bits).length +
          schedL1 k (revEdgesOfBits n bits).length) + 5000) ≤
        (2 * (L + 1)) * (1500 * (9 * (L + 1)) + 5000) := Nat.mul_le_mul ha (by omega)
    nlinarith
  have hd2_le : schedL2 k n *
      (1500 * (schedBase2 k n (revEdgesOfBits n bits).length + schedL2 k n) + 8000) + 1 ≤
      50000 * (L + 1) ^ 2 := by
    have ha : schedL2 k n ≤ 2 * (L + 1) := by simp only [schedL2]; omega
    have hb' : schedBase2 k n (revEdgesOfBits n bits).length + schedL2 k n ≤ 9 * (L + 1) := by
      rw [htotal]; omega
    have hmul : schedL2 k n *
        (1500 * (schedBase2 k n (revEdgesOfBits n bits).length + schedL2 k n) + 8000) ≤
        (2 * (L + 1)) * (1500 * (9 * (L + 1)) + 8000) := Nat.mul_le_mul ha (by omega)
    nlinarith
  have hpow2 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow1 : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by decide) (L + 1)
  have hpow0 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 (L + 1) (by omega)
  rw [hrev_len] at *
  omega

private def MInit (x : List Bool) : (k : MK) → List (MΓ k)
  | .prep p => CliquePrepare.init x p
  | _ => []

private theorem bounded_total (x : List Bool) (v : Bool) :
    ∃ w T, RunLe MProg (300000 * (x.length + 1) ^ 3)
      ⟨some (.prep .rk), v, MInit x⟩ ⟨some .done, w, T⟩ ∧
      T (.edge (.local .O)) = cliqueToSched x := by
  let L := x.length
  obtain ⟨w₁, P, rp, hp⟩ := CliquePrepare.run x v
  obtain ⟨S₁, r₁, a₁, f₁⟩ := runLe_embed prepLabel prep_embeds rp (S' := MInit x) (fun _ =>
    (List.map_id _).symm)
  cases hparse : CliquePrepare.parse x with
  | none =>
    have hOut : cliqueToSched x = [] := by
      unfold CliquePrepare.parse at hparse
      unfold cliqueToSched
      cases hc : decodeKG x with
      | none => rfl
      | some q =>
        obtain ⟨k, n, bits⟩ := q
        by_cases hbl : bits.length = (pairs n).length
        · simp [hc, hbl] at hparse
        · simp [hbl]
    simp only [hparse, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, prepLabel] at r₁
    have hpows : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    refine ⟨w₁, S₁, r₁.mono (by nlinarith), ?_⟩
    rw [f₁ _ (by intro; simp [prepEmb]), hOut]
    rfl
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    have hmem : decodeKG x = some (k, n, bits) ∧ bits.length = (pairs n).length := by
      unfold CliquePrepare.parse at hparse
      exact (Option.filter_eq_some_iff.mp hparse).imp_right (by simp)
    obtain ⟨hd, hbits⟩ := hmem
    have hx := decodeKG_eq_some_iff.mp hd
    have hlen : L = k + n + bits.length + 2 := by
      dsimp [L]; rw [hx]; simp [encodeKG]; omega
    have ha (j : CliquePrepare.K) : S₁ (.prep j) = P j := (a₁ j).trans (List.map_id _)
    have hf (j : MK) (hj : ∀ a, MK.prep a ≠ j) : S₁ j = [] :=
      (f₁ j hj).trans (by cases j <;> first | exact absurd rfl (hj _) | rfl)
    obtain ⟨hk₁, hn₁, hkp₁, hmat₁⟩ := hp k n bits hparse
    simp only [hparse, Option.isSome_some, ↓reduceIte, prepLabel] at r₁
    -- Phase 2a: count true bits in `bits.reverse`
    obtain ⟨w₂, S₂, r₂, h2M, h2Tmp, h2E, h2F⟩ := countAndRestore_run bits.reverse w₁ S₁
      ((ha .matrix).trans hmat₁) (hf .matTmp (by intro; simp)) (hf .cntE (by intro; simp))
    have hcount_rev : bits.reverse.count true = bits.count true := List.count_reverse
    rw [hcount_rev] at h2E
    set e := bits.count true
    have he_le : e ≤ bits.length := List.count_le_length
    -- Phase 2b: compare k ≤ n and compute diffNK = n - k
    obtain ⟨w₃, S₃, r₃, h3Ok, h3Bad⟩ := cmpLeSub_run (ka := .prep .sizeK) (kb := .prep .n)
      (kd := .diffNK) (uA := EmitSS.U) (uB := EmitSS.U) (uD := EmitSS.U)
      (lCmp := .cmpKN) (lLt1 := .cmpKN_lt1) (lLt2 := .cmpKN_lt2) (lR1 := .cmpKN_r1)
      (lR2 := .cmpKN_r2) (lNext := .cmpKPE) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) k n w₂ S₂
      ((h2F _ (by decide) (by decide) (by decide)).trans ((ha .sizeK).trans hk₁))
      ((h2F _ (by decide) (by decide) (by decide)).trans ((ha .n).trans hn₁))
      ((h2F _ (by decide) (by decide) (by decide)).trans (hf _ (by intro; simp)))
      ((h2F _ (by decide) (by decide) (by decide)).trans (hf _ (by intro; simp)))
      ((h2F _ (by decide) (by decide) (by decide)).trans (hf _ (by intro; simp)))
    by_cases hkn : k ≤ n
    · rw [ite_eq_left hkn] at r₃
      obtain ⟨h3K, h3N, h3DNK, h3T1, h3T2, h3F⟩ := h3Ok hkn
      -- Phase 2c: compare k.choose 2 ≤ e and compute diffEK = e - k.choose 2
      obtain ⟨w₄, S₄, r₄, h4Ok, h4Bad⟩ := cmpLeSub_run (ka := .prep .threshold) (kb := .cntE)
        (kd := .diffEK) (uA := EmitSS.U) (uB := EmitSS.U) (uD := EmitSS.U)
        (lCmp := .cmpKPE) (lLt1 := .cmpKPE_lt1) (lLt2 := .cmpKPE_lt2) (lR1 := .cmpKPE_r1)
        (lR2 := .cmpKPE_r2) (lNext := .addN) rfl rfl rfl rfl rfl
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (k.choose 2) e w₃ S₃
        ((h3F _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((h2F _ (by decide) (by decide) (by decide)).trans ((ha .threshold).trans hkp₁)))
        ((h3F _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2E)
        ((h3F _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((h2F _ (by decide) (by decide) (by decide)).trans (hf _ (by intro; simp))))
        h3T1 h3T2
      by_cases hkpe : k.choose 2 ≤ e
      · rw [ite_eq_left hkpe] at r₄
        obtain ⟨h4KP, h4E, h4DEK, h4T1, -, h4F⟩ := h4Ok hkpe
        have h4_fresh (j : MK) (hj : ∀ a, MK.prep a ≠ j) (h1 : j ≠ .cntE) (h2 : j ≠ .diffNK)
            (h3 : j ≠ .diffEK) (h4 : j ≠ .t1) (h5 : j ≠ .t2) (h6 : j ≠ .matTmp) : S₄ j = [] := by
          rw [h4F j (hj _).symm h1 h3 h4 h5, h3F j (hj _).symm (hj _).symm h2 h4 h5,
            h2F j (hj _).symm h6 h1, hf j hj]
        -- Phase 2d: setup counters and anchor pairs
        obtain ⟨w₅, S₅, r₅, h5N, h5Cur, h5B, h5L0, h5L1, h5L2, h5T1, h5Out, h5F⟩ :=
          setupCounters_run k n e (k.choose 2) w₄ S₄
            ((h4F _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3N) h4E
            ((h4F _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3K) h4KP
            ((h4F _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3DNK) h4DEK
            (h4_fresh .cur (by intro; simp) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide))
            (h4_fresh .b (by intro; simp) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide))
            (h4_fresh .l0 (by intro; simp) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide))
            (h4_fresh .l1 (by intro; simp) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide))
            (h4_fresh .l2 (by intro; simp) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide))
            h4T1
            (h4_fresh (.edge .output) (by intro; simp) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide))
        have h5_fresh (j : MK) (hj : ∀ a, MK.prep a ≠ j) (h1 : j ≠ .cntE) (h2 : j ≠ .diffNK)
            (h3 : j ≠ .diffEK) (h4 : j ≠ .cur) (h5 : j ≠ .b) (h6 : j ≠ .l0) (h7 : j ≠ .l1)
            (h8 : j ≠ .l2) (h9 : j ≠ .t1) (h10 : j ≠ .t2) (h11 : j ≠ .matTmp)
            (h12 : j ≠ .edge .output) : S₅ j = [] := by
          rw [h5F j (hj _).symm h1 (hj _).symm (hj _).symm h2 h3 h4 h5 h6 h7 h8 h9 h12]
          exact h4_fresh j hj h1 h2 h3 h9 h10 h11
        have h5Scr : edgeScratch S₅ :=
          ⟨h5_fresh _ (by intro; simp) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
           h5_fresh _ (by intro; simp) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
           h5_fresh _ (by intro; simp) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
           h5_fresh _ (by intro; simp) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
           h5_fresh _ (by intro; simp) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
           h5_fresh _ (by intro; simp) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
           h5_fresh _ (by intro; simp) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
        have h5M : S₅ (.prep .matrix) = bits.reverse := by
          rw [h5F _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            h4F _ (by decide) (by decide) (by decide) (by decide) (by decide),
            h3F _ (by decide) (by decide) (by decide) (by decide) (by decide), h2M]
        -- Phase 3a: edge walk
        have hrevLen : bits.reverse.length = (CliqueWalk.revPairsPrefix n n).length := by
          simpa [CliqueWalk.revPairs_eq] using hbits
        obtain ⟨w₆, S₆, r₆, -, -, -, -, -, h6Cur, h6T1, h6Scr, h6Out, h6F⟩ :=
          edgeWalk_run n n (6 + n) le_rfl bits.reverse anchorPrec w₅ S₅ hrevLen h5M h5N
            (h5_fresh .rowJ (by intro; simp) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide))
            (h5_fresh .rowLeft (by intro; simp) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide))
            (by rw [Nat.sub_self]
                exact h5_fresh .walkD (by intro; simp) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide))
            h5Cur h5T1 h5Scr h5Out
        rw [CliqueWalk.revPairs_eq] at h6Cur h6Out
        have he_eq : (revEdgesOfBits n bits).length = e := revEdges_length hbits
        have h6Cur' : S₆ .cur = cnt EmitSS.U (schedBase0 n (revEdgesOfBits n bits).length) := by
          simpa [schedBase0, revEdgesOfBits] using h6Cur
        -- Phase 3b: dummy loops 0, 1, 2
        obtain ⟨w₇, S₇, r₇, -, h7Cur, h7T1, h7Scr, h7Out, h7F⟩ :=
          dum0_run (schedL0 k n (revEdgesOfBits n bits).length)
            (schedBase0 n (revEdgesOfBits n bits).length)
            (edgePrecList (6 + n) (revEdgesOfBits n bits) anchorPrec) w₆ S₆
            (by rw [h6F .l0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by intro; simp), he_eq]; exact h5L0)
            h6Cur' h6T1 h6Scr h6Out
        obtain ⟨w₈, S₈, r₈, -, h8Cur, h8T1, h8Scr, h8Out, h8F⟩ :=
          dum1_run (schedL1 k (revEdgesOfBits n bits).length)
            (schedBase1 k n (revEdgesOfBits n bits).length)
            (dummyPrec0 (schedL0 k n (revEdgesOfBits n bits).length)
              (schedBase0 n (revEdgesOfBits n bits).length)
              (edgePrecList (6 + n) (revEdgesOfBits n bits) anchorPrec)) w₇ S₇
            (by rw [h7F .l1 (by decide) (by decide) (by decide) (by intro; simp),
                  h6F .l1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by intro; simp), he_eq]; exact h5L1)
            h7Cur h7T1 h7Scr h7Out
        obtain ⟨w₉, S₉, r₉, -, h9Cur, h9T1, h9Scr, h9Out, h9F⟩ :=
          dum2_run (schedL2 k n)
            (schedBase2 k n (revEdgesOfBits n bits).length)
            (dummyPrec1 (schedL1 k (revEdgesOfBits n bits).length)
              (schedBase1 k n (revEdgesOfBits n bits).length)
              (dummyPrec0 (schedL0 k n (revEdgesOfBits n bits).length)
                (schedBase0 n (revEdgesOfBits n bits).length)
                (edgePrecList (6 + n) (revEdgesOfBits n bits) anchorPrec))) w₈ S₈
            (by rw [h8F .l2 (by decide) (by decide) (by decide) (by intro; simp),
                  h7F .l2 (by decide) (by decide) (by decide) (by intro; simp),
                  h6F .l2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by intro; simp)]; exact h5L2)
            h8Cur h8T1 h8Scr h8Out
        -- Phase 4: assembly
        have hkpe' : k.choose 2 ≤ (revEdgesOfBits n bits).length := by rwa [he_eq]
        have htotal : schedBase2 k n (revEdgesOfBits n bits).length + schedL2 k n =
            3 * schedB n (revEdgesOfBits n bits).length := sched_total_eq hkn hkpe'
        rw [htotal] at h9Cur
        have h9B : S₉ .b = cnt EmitSS.U (schedB n (revEdgesOfBits n bits).length) := by
          rw [h9F .b (by decide) (by decide) (by decide) (by intro; simp),
            h8F .b (by decide) (by decide) (by decide) (by intro; simp),
            h7F .b (by decide) (by decide) (by decide) (by intro; simp),
            h6F .b (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by intro; simp), he_eq]
          exact h5B
        obtain ⟨w, T, r₁₀, hTO⟩ := asm_run (schedB n (revEdgesOfBits n bits).length)
          (schedPrec k n bits) w₉ S₉ h9Cur h9B h9T1 h9Scr h9Out
        have hrun :=
          (((((((((r₁.trans (r₂.le le_rfl)).trans r₃).trans r₄).trans r₅).trans r₆).trans r₇).trans
            r₈).trans r₉).trans r₁₀)
        refine ⟨w, T, hrun.mono (bounded_total_step_bound hlen hbits hkn hkpe), ?_⟩
        rw [cliqueToSched, hd]
        have hkpe_c : k.choose 2 ≤ bits.count true := hkpe
        simp only [hbits, hkn, hkpe_c, and_self, ↓reduceIte]
        exact hTO
      · rw [ite_eq_right hkpe] at r₄
        have hO4 : S₄ (.edge (.local .O)) = [] := by
          rw [h4Bad hkpe _ (by decide) (by decide) (by decide) (by decide),
            h3F _ (by decide) (by decide) (by decide) (by decide) (by decide),
            h2F _ (by decide) (by decide) (by decide), hf _ (by intro; simp)]
        have hkp_le : k.choose 2 ≤ (x.length + 1) ^ 2 := by
          rw [Nat.choose_two_right, pow_two]
          exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul (by omega) (by omega))
        have hpow2 : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 3 :=
          Nat.pow_le_pow_right (by omega) (by decide)
        have hpow1 : x.length + 1 ≤ (x.length + 1) ^ 3 :=
          Nat.le_self_pow (by decide) (x.length + 1)
        refine ⟨w₄, S₄, (((r₁.trans (r₂.le le_rfl)).trans r₃).trans r₄).mono ?_, ?_⟩
        · rw [List.length_reverse]; omega
        · rw [cliqueToSched, hd]
          have hnot : ¬ (bits.length = (pairs n).length ∧ k ≤ n ∧ k.choose 2 ≤ bits.count true) :=
            fun h => hkpe h.2.2
          simp only [hnot, ↓reduceIte, hO4]
    · rw [ite_eq_right hkn] at r₃
      have hO3 : S₃ (.edge (.local .O)) = [] := by
        rw [h3Bad hkn _ (by decide) (by decide) (by decide) (by decide),
          h2F _ (by decide) (by decide) (by decide), hf _ (by intro; simp)]
      have hpow2 : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 3 :=
        Nat.pow_le_pow_right (by omega) (by decide)
      have hpow1 : x.length + 1 ≤ (x.length + 1) ^ 3 :=
        Nat.le_self_pow (by decide) (x.length + 1)
      refine ⟨w₃, S₃, ((r₁.trans (r₂.le le_rfl)).trans r₃).mono ?_, ?_⟩
      · rw [List.length_reverse]; omega
      · rw [cliqueToSched, hd]
        have hnot : ¬ (bits.length = (pairs n).length ∧ k ≤ n ∧ k.choose 2 ≤ bits.count true) :=
          fun h => hkn h.2.1
        simp only [hnot, ↓reduceIte, hO3]

private theorem isPolyTime_cliqueToSched : IsPolyTime cliqueToSched := by
  let c : Host.Comp := {
    K := MK
    Γ := MΓ
    finΓ := instFintypeMΓ
    L := MLab
    prog := MProg
    ks := Finset.univ.toList
    ks_nodup := Finset.nodup_toList _
    mem_ks := by simp }
  refine Host.isPolyTime_reduction (c := c) (cX := .prep .input) (cO := .edge (.local .O))
    (gX := id) (start := .prep .rk) (done := .done) (Equiv.refl Bool)
    cliqueToSched (Polynomial.C 300000 * (Polynomial.X + 1) ^ 3) rfl ?_
  intro x
  obtain ⟨w, S, h, ho⟩ := bounded_total x false
  have hin : update (fun j : MK => ([] : List (MΓ j))) (.prep .input) (x.map id) = MInit x := by
    funext j
    cases j with
    | prep j => cases j <;> simp [MInit, CliquePrepare.init]
    | _ => rfl
  change ∃ w S, RunLe MProg ((Polynomial.C (300000 : ℕ) * (Polynomial.X + 1) ^ 3).eval x.length)
    ⟨some (.prep .rk), false, update (fun j : MK => ([] : List (MΓ j))) (.prep .input) (x.map id)⟩
    ⟨some .done, w, S⟩ ∧ S (.edge (.local .O)) = (cliqueToSched x).map (Equiv.refl Bool).symm
  rw [hin]
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    using (⟨w, S, h, ho⟩ : ∃ w S, RunLe MProg (300000 * (x.length + 1) ^ 3)
      ⟨some (.prep .rk), false, MInit x⟩ ⟨some .done, w, S⟩ ∧
      S (.edge (.local .O)) = cliqueToSched x)

end Machine

/-- **SAT reduces to PARALLEL BATCHING `1|prec;p_i=1;p-batch;b<n|ΣC_i`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification (reduction from
`P|prec;p_i=1|ΣC_i`, Lenstra and Rinnooy Kan 1978). -/
public theorem satDec_polyManyOneRed_unitPrecedenceParallelBatchingTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitPrecedenceParallelBatchingTotalCompletionDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec
    ⟨cliqueToSched, isPolyTime_cliqueToSched, cliqueDec_eq_schedDec⟩

end MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletion
