/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MULTIPROCESSOR-TASK SCHEDULING `P2|chains;p_i=1;size_i|L_max` is NP-complete

Source:
P. Brucker, S. Knust, D. Roper and Y. Zinder, "Scheduling UET task systems with concurrency
on two parallel identical processors", Mathematical Methods of Operations Research 52 (2000),
369-387, doi:10.1007/s001860000089;
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück,
class "Multiprocessor task problems with parallel processors" (`P2|chains;p_i=1;size_i|L_max`,
minimal NP-hard in the strong sense, citing Brucker et al. 2000; the class page defines the
model: each task `i` requires `size_i` of the `m` identical processors during its processing).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLatenessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ThreePartitionHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# MULTIPROCESSOR-TASK SCHEDULING `P2|chains;p_i=1;size_i|L_max` is NP-complete

INSTANCE: `m = 2` identical parallel processors, each processing at most one task at a time;
tasks `1, …, n`, each with unit processing time `p_i = 1` and a size `size_i ∈ {1, 2}`: task `i`
requires `size_i` processors simultaneously during its processing, and any `size_i` processors
may be used; a precedence relation on the tasks consisting of chains (every task has at most one
immediate predecessor and at most one immediate successor): if `i` precedes `j`, then `j` cannot
start before `i` is completed; an integer due date `d_i` for each task `i`; and an integer bound
`K`. QUESTION: is there a feasible schedule whose maximum lateness `max_i (C_i - d_i)` is at most
`K`, where `C_i` is the completion time of task `i`?

The tasks are `Fin n`, listed by their sizes and due dates. A schedule gives each task a start
time `S i`; with unit tasks, the tasks running during `[u, u + 1)` are those with `S i = u`, and
since the processors are identical and any `size_i` of them may be used, a set of unit tasks can
run in one time slot exactly when their sizes sum to at most `2`. The chains are given by their
arcs `(i, j)` (task `i` immediately precedes task `j`), with the chain conditions of
`F3UnitChainsLateJobs.ChainsWellFormed` (distinct arcs naming tasks, no task with two immediate
successors or two immediate predecessors, no cycle); an arc requires `S i + 1 ≤ S j`, and the
whole precedence relation follows by transitivity. The bound is stated as `C_i - d_i ≤ K` for
every task `i`, with `C_i = S i + 1`; there is at least one task, since `max_i (C_i - d_i)` is
undefined for an empty task set. Due dates and `K` are integers given as
`(positive part, negative part)` pairs. Integral start times lose no generality for unit tasks.
Binary encoding of all numbers (the problem is NP-complete in the strong sense).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the remaining polynomial-time many-one reduction from SAT
(`Cslib.CookLevin.satDec`). Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLatenessMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLateness

open Finset
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open MetaMathlibExt.Complexity.NPComplete.ThreePartition

/-! ### The instance -/

-- The tasks form `n + 1` rows of `T + 1` columns, and each row is a chain. Row `r < n` belongs to
-- item `r`: first `w r` tasks of size `2`, then `w r` tasks of size `1`, then filler of size `1`.
-- Row `n` is the clock, of size-`1` tasks.
private def size (n : ℕ) (w : ℕ → ℕ) (r c : ℕ) : ℕ := if r < n ∧ c < w r then 2 else 1

-- The tasks of an item are due at `T`, its filler can run after `T`, and the clock has to run its
-- `k`-th block of `b` tasks before time `2 * b * k`.
private def due (n T b : ℕ) (w : ℕ → ℕ) (r c : ℕ) : ℕ :=
  if r < n then if c < 2 * w r then T else T + (r * (T + 1) + c) + 1 else 2 * b * (c / b + 1)

-- Task `x` is in row `x / (T + 1)` and column `x % (T + 1)`. Arc `y` leaves column `y % T` of
-- row `y / T`.
private def grid (n T b : ℕ) (w : ℕ → ℕ) : TwoProcessorUnitSizeChainsMaxLatenessInstance :=
  ((List.range ((n + 1) * (T + 1))).map fun x =>
      (size n w (x / (T + 1)) (x % (T + 1)), due n T b w (x / (T + 1)) (x % (T + 1)), 0),
    (List.range ((n + 1) * T)).map fun y => (y + y / T, y + y / T + 1), (0, 0))

private theorem length_grid (n T b : ℕ) (w : ℕ → ℕ) :
    (grid n T b w).1.length = (n + 1) * (T + 1) := by simp [grid]

private theorem index_lt {n T r c : ℕ} (hr : r ≤ n) (hc : c ≤ T) :
    r * (T + 1) + c < (n + 1) * (T + 1) := by
  have := Nat.mul_le_mul_right (T + 1) (show r + 1 ≤ n + 1 by omega)
  rw [Nat.add_one_mul] at this
  omega

private theorem index_div_mod {T c : ℕ} (r : ℕ) (hc : c ≤ T) :
    (r * (T + 1) + c) / (T + 1) = r ∧ (r * (T + 1) + c) % (T + 1) = c := by
  have hc := Nat.lt_succ_of_le hc
  rw [Nat.mul_comm, Nat.mul_add_div T.succ_pos, Nat.div_eq_of_lt hc, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hc]
  exact ⟨rfl, rfl⟩

private theorem mem_arcs {n T b : ℕ} {w : ℕ → ℕ} {x y : ℕ} :
    (x, y) ∈ (grid n T b w).2.1 ↔ ∃ r ≤ n, ∃ c < T, x = r * (T + 1) + c ∧ y = x + 1 := by
  simp only [grid, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨z, hz, rfl, rfl⟩
    have hT : 0 < T := Nat.pos_of_ne_zero fun h => by simp [h] at hz
    refine ⟨z / T, Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hT).mpr hz), z % T,
      Nat.mod_lt _ hT, ?_, rfl⟩
    have := Nat.div_add_mod' z T
    rw [Nat.mul_add_one]
    omega
  · rintro ⟨r, hr, c, hc, rfl, rfl⟩
    have hd : (r * T + c) / T = r := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero]
    have hlt := Nat.mul_le_mul_right T (show r + 1 ≤ n + 1 by omega)
    rw [Nat.add_one_mul] at hlt
    exact ⟨r * T + c, by omega, by rw [hd, Nat.mul_add_one]; omega,
      by rw [hd, Nat.mul_add_one]; omega⟩

private theorem grid_wellFormed (n T b : ℕ) (w : ℕ → ℕ) : WellFormed (grid n T b w) := by
  have hsucc : ∀ a ∈ (grid n T b w).2.1, a.2 = a.1 + 1 := fun a ha => by
    obtain ⟨-, -, -, -, -, h⟩ := mem_arcs.mp ha
    exact h
  refine ⟨by simp [grid], fun x hx => ?_, ?_, fun a ha => ?_, fun a ha a' ha' h => ?_,
    fun a ha a' ha' h => ?_, fun i hi => ?_⟩
  · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    simp only [size]
    split_ifs <;> simp
  · refine List.nodup_range.map (StrictMono.injective (f := fun y : ℕ =>
      (y + y / T, y + y / T + 1)) fun y z h => ?_)
    have := Nat.div_le_div_right (c := T) h.le
    exact Prod.mk_lt_mk_of_lt_of_le (by omega) (by omega)
  · obtain ⟨r, hr, c, hc, h₁, h₂⟩ := mem_arcs.mp ha
    have h₃ := index_lt hr hc.le
    have h₄ := index_lt hr (Nat.succ_le_of_lt hc)
    rw [length_grid]
    omega
  · exact Prod.ext h (by rw [hsucc a ha, hsucc a' ha', h])
  · have := hsucc a ha
    have := hsucc a' ha'
    exact Prod.ext (by omega) h
  · have key : ∀ j k, Relation.TransGen (fun i j => (i, j) ∈ (grid n T b w).2.1) j k → j < k := by
      intro j k h
      induction h with
      | single h => exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (hsucc _ h).symm
      | tail _ h ih => exact ih.trans (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (hsucc _ h).symm)
    exact lt_irrefl _ (key i i hi)

-- Schedules of the instance, with the start time of the task in row `r` and column `c`.
private theorem feasible_iff (n T b : ℕ) (w : ℕ → ℕ) :
    TwoProcessorUnitSizeChainsMaxLatenessFeasible (grid n T b w) ↔ ∃ s : ℕ → ℕ → ℕ,
      (∀ u, ∑ r ∈ range (n + 1), ∑ c ∈ range (T + 1), (if s r c = u then size n w r c else 0) ≤ 2) ∧
      (∀ r ≤ n, ∀ c < T, s r c < s r (c + 1)) ∧ ∀ r ≤ n, ∀ c ≤ T, s r c < due n T b w r c := by
  have hget : ∀ j : Fin (grid n T b w).1.length, (grid n T b w).1.get j =
      (size n w (j / (T + 1)) (j % (T + 1)), due n T b w (j / (T + 1)) (j % (T + 1)), 0) :=
    fun j => by rw [List.get_eq_getElem]; simp [grid]
  have hrow : ∀ x < (n + 1) * (T + 1), x / (T + 1) < n + 1 := fun x =>
    (Nat.div_lt_iff_lt_mul T.succ_pos).mpr
  have hdue : ∀ t d : ℕ, ((t + 1 : ℕ) : ℤ) - intOf (d, 0) ≤ intOf (grid n T b w).2.2 ↔ t < d :=
    fun t d => by simp only [intOf, grid]; omega
  have hsum : ∀ (S : Fin (grid n T b w).1.length → ℕ) (s : ℕ → ℕ → ℕ),
      (∀ j, S j = s (j / (T + 1)) (j % (T + 1))) → ∀ u,
        ∑ j ∈ univ.filter (fun j => S j = u), ((grid n T b w).1.get j).1 =
          ∑ r ∈ range (n + 1), ∑ c ∈ range (T + 1), (if s r c = u then size n w r c else 0) := by
    intro S s hS u
    rw [sum_filter, sum_congr rfl fun j _ => by rw [hS, hget], Fin.sum_univ_eq_sum_range fun x =>
      if s (x / (T + 1)) (x % (T + 1)) = u then size n w (x / (T + 1)) (x % (T + 1)) else 0,
      length_grid, ← sum_product' (range (n + 1)) (range (T + 1)) fun r c =>
      if s r c = u then size n w r c else 0]
    refine sum_nbij' (fun x => (x / (T + 1), x % (T + 1))) (fun p => p.1 * (T + 1) + p.2)
      (fun x hx => ?_) (fun p hp => ?_) (fun x _ => Nat.div_add_mod' x _) (fun p hp => ?_)
      fun _ _ => rfl
    · exact mem_product.mpr ⟨mem_range.mpr (hrow x (mem_range.mp hx)),
        mem_range.mpr (Nat.mod_lt x T.succ_pos)⟩
    all_goals
      simp only [mem_product, mem_range, Nat.lt_succ_iff] at hp
    · exact mem_range.mpr (index_lt hp.1 hp.2)
    · exact Prod.ext_iff.mpr (index_div_mod p.1 hp.2)
  constructor
  · rintro ⟨S, hcap, hch, hd⟩
    obtain ⟨s, hs⟩ : ∃ s : ℕ → ℕ, ∀ j : Fin (grid n T b w).1.length, S j = s j :=
      ⟨fun x => if h : x < (grid n T b w).1.length then S ⟨x, h⟩ else 0, fun j => by simp⟩
    refine ⟨fun r c => s (r * (T + 1) + c), fun u => ?_, fun r hr c hc => ?_, fun r hr c hc => ?_⟩
    · exact hsum S (fun r c => s (r * (T + 1) + c)) (fun j => by rw [hs, Nat.div_add_mod']) u ▸
        hcap u
    · have ha := mem_arcs (b := b) (w := w).mpr ⟨r, hr, c, hc, rfl, rfl⟩
      have hlt := (grid_wellFormed n T b w).2.2.2.1 _ ha
      have := hch ⟨_, hlt.1⟩ ⟨_, hlt.2⟩ ha
      rwa [hs, hs] at this
    · have := hd ⟨r * (T + 1) + c, length_grid n T b w ▸ index_lt hr hc⟩
      obtain ⟨h₁, h₂⟩ := index_div_mod r hc
      rwa [hget, hdue, hs, h₁, h₂] at this
  · rintro ⟨s, hcap, hch, hd⟩
    refine ⟨fun j => s (j / (T + 1)) (j % (T + 1)),
      fun u => (hsum _ s (fun _ => rfl) u).trans_le (hcap u), fun j k h => ?_, fun j => ?_⟩
    · obtain ⟨r, hr, c, hc, h₁, h₂⟩ := mem_arcs.mp h
      obtain ⟨h₃, h₄⟩ := index_div_mod r hc.le
      obtain ⟨h₅, h₆⟩ := index_div_mod r (Nat.succ_le_of_lt hc)
      change s (j / (T + 1)) (j % (T + 1)) + 1 ≤ s (k / (T + 1)) (k % (T + 1))
      rw [h₂, h₁, h₃, h₄, Nat.add_assoc, h₅, h₆]
      exact hch r hr c hc
    · rw [hget, hdue]
      exact hd _ (Nat.lt_succ_iff.mp (hrow j (length_grid n T b w ▸ j.2))) _
        (Nat.lt_succ_iff.mp (Nat.mod_lt _ T.succ_pos))

-- The items `0, …, n - 1` of weights `w` split into `m` groups of weight `b` each.
private def Splits (n m b : ℕ) (w : ℕ → ℕ) : Prop :=
  ∃ g : ℕ → ℕ, (∀ r < n, g r < m) ∧ ∀ t < m, ∑ r ∈ range n, (if g r = t then w r else 0) = b

/-! ### From a split to a schedule -/

section place

variable {n T b : ℕ} {w g o : ℕ → ℕ}

-- Item `r` of group `g r`, which follows items of weight `o r` in its group, runs its size-`2`
-- tasks in the first half of window `g r` of length `2 * b` and its size-`1` tasks in the second
-- half, next to the clock.
private def place (n T b : ℕ) (w g o : ℕ → ℕ) (r c : ℕ) : ℕ :=
  if r < n then
    if c < w r then 2 * b * g r + (o r + c)
    else if c < 2 * w r then 2 * b * g r + (b + (o r + (c - w r)))
    else T + (r * (T + 1) + c)
  else 2 * b * (c / b) + (b + c % b)

private theorem eq_of_mul_add_eq {d k k' q q' : ℕ} (hq : q < d) (hq' : q' < d)
    (h : d * k + q = d * k' + q') : k = k' ∧ q = q' := by
  have hk := congrArg (· / d) h
  simp only [Nat.mul_add_div (Nat.zero_lt_of_lt hq), Nat.div_eq_of_lt hq, Nat.div_eq_of_lt hq',
    Nat.add_zero] at hk
  subst hk
  exact ⟨rfl, Nat.add_left_cancel h⟩

variable (hfit : ∀ r < n, o r + w r ≤ b) (hend : ∀ r < n, 2 * b * g r + 2 * b ≤ T)
  (hitem : ∀ r < n, ∀ r' < n, ∀ c < w r, ∀ c' < w r', g r = g r' → o r + c = o r' + c' →
    r = r' ∧ c = c')

include hfit hend in
private theorem place_lt_succ (r c : ℕ) : place n T b w g o r c < place n T b w g o r (c + 1) := by
  unfold place
  by_cases hr : r < n
  · have h₁ := hfit r hr
    have h₂ := hend r hr
    simp only [hr, ite_true]
    split_ifs <;> omega
  · have h₁ := Nat.div_add_mod c b
    have h₂ := Nat.div_add_mod (c + 1) b
    have h₃ := Nat.mul_le_mul_left b (Nat.div_le_div_right (c := b) (Nat.le_add_right c 1))
    simp only [hr, ite_false, Nat.mul_assoc]
    omega

include hfit hend in
private theorem place_lt_due (hb : 0 < b) (r c : ℕ) : place n T b w g o r c < due n T b w r c := by
  unfold place due
  by_cases hr : r < n
  · have h₁ := hfit r hr
    have h₂ := hend r hr
    simp only [hr, ite_true]
    split_ifs <;> omega
  · have := Nat.mod_lt c hb
    simp only [hr, ite_false, Nat.mul_add_one]
    omega

-- No two tasks of items start together on the second processor.
include hfit hend hitem in
private theorem place_inj_second {r r' c c' : ℕ} (hr : r < n) (hr' : r' < n) (hc : c < T + 1)
    (hc' : c' < T + 1) (h : place n T b w g o r c = place n T b w g o r' c') :
    r = r' ∧ c = c' := by
  have h₁ := hfit r hr
  have h₂ := hfit r' hr'
  have h₃ := hend r hr
  have h₄ := hend r' hr'
  simp only [place, hr, hr', ite_true] at h
  split_ifs at h with d d' e' d' e e' e d'
  · obtain ⟨hg, hq⟩ := eq_of_mul_add_eq (by omega) (by omega) h
    exact hitem r hr r' hr' c d c' d' hg hq
  · have := (eq_of_mul_add_eq (by omega) (by omega) h).2
    omega
  · omega
  · have := (eq_of_mul_add_eq (by omega) (by omega) h).2
    omega
  · obtain ⟨hg, hq⟩ := eq_of_mul_add_eq (by omega) (by omega) h
    obtain ⟨rfl, h⟩ := hitem r hr r' hr' (c - w r) (by omega) (c' - w r') (by omega) hg (by omega)
    omega
  · omega
  · omega
  · omega
  · exact eq_of_mul_add_eq hc hc' (by rw [Nat.mul_comm _ r, Nat.mul_comm _ r']; omega)

-- No two tasks among the clock and the size-`2` tasks start together on the first processor.
include hfit hend hitem in
private theorem place_inj_first (hb : 0 < b) {r r' c c' : ℕ} (hr : r ≤ n) (hr' : r' ≤ n)
    (hc : c < T + 1) (hc' : c' < T + 1) (hf : ¬ (r < n ∧ w r ≤ c)) (hf' : ¬ (r' < n ∧ w r' ≤ c'))
    (h : place n T b w g o r c = place n T b w g o r' c') : r = r' ∧ c = c' := by
  have h₁ := Nat.mod_lt c hb
  have h₂ := Nat.mod_lt c' hb
  by_cases hn : r < n <;> by_cases hn' : r' < n
  · exact place_inj_second hfit hend hitem hn hn' hc hc' h
  · have h₃ := hfit r hn
    have h₄ : c < w r := by omega
    simp only [place, hn, hn', h₄, ite_true, ite_false] at h
    have := (eq_of_mul_add_eq (by omega) (by omega) h).2
    omega
  · have h₃ := hfit r' hn'
    have h₄ : c' < w r' := by omega
    simp only [place, hn, hn', h₄, ite_true, ite_false] at h
    have := (eq_of_mul_add_eq (by omega) (by omega) h).2
    omega
  · simp only [place, hn, hn', ite_false] at h
    obtain ⟨h₃, h₄⟩ := eq_of_mul_add_eq (by omega) (by omega) h
    refine ⟨by omega, ?_⟩
    rw [← Nat.div_add_mod c b, ← Nat.div_add_mod c' b, h₃, Nat.add_left_cancel h₄]

end place

-- The tasks of the items use the second processor. The first one runs the clock and the size-`2`
-- tasks.
private theorem ite_size (n : ℕ) (w : ℕ → ℕ) (r c : ℕ) (p : Prop) [Decidable p] :
    (if p then size n w r c else 0) =
      (if p ∧ r < n then 1 else 0) + if p ∧ ¬ (r < n ∧ w r ≤ c) then 1 else 0 := by
  unfold size
  by_cases hp : p <;> by_cases hr : r < n <;> by_cases hc : c < w r <;>
    simp [hp, hr, hc, not_le.mpr, not_lt.mp]

private theorem feasible_of_splits {n m b : ℕ} {w : ℕ → ℕ} (hb : 0 < b) (h : Splits n m b w) :
    TwoProcessorUnitSizeChainsMaxLatenessFeasible (grid n (2 * b * m) b w) := by
  obtain ⟨g, hg, hsum⟩ := h
  -- The weight of the items before `r` in the group of `r`.
  let o : ℕ → ℕ := fun r => ∑ i ∈ range r, if g i = g r then w i else 0
  have ho : ∀ r k t, r < k → g r = t → o r + w r ≤ ∑ i ∈ range k, if g i = t then w i else 0 := by
    rintro r k t hr rfl
    have h := sum_le_sum_of_subset (f := fun i => if g i = g r then w i else 0)
      (range_subset_range.mpr hr)
    rwa [sum_range_succ, ite_eq_left rfl] at h
  have hfit : ∀ r < n, o r + w r ≤ b := fun r hr =>
    (ho r n _ hr rfl).trans_eq (hsum _ (hg r hr))
  have hend : ∀ r < n, 2 * b * g r + 2 * b ≤ 2 * b * m := fun r hr =>
    Nat.mul_le_mul_left (2 * b) (hg r hr)
  have hitem : ∀ r < n, ∀ r' < n, ∀ c < w r, ∀ c' < w r', g r = g r' → o r + c = o r' + c' →
      r = r' ∧ c = c' := by
    intro r _ r' _ c hc c' hc' hgr h
    rcases Nat.lt_trichotomy r r' with hlt | rfl | hlt
    · have : o r + w r ≤ o r' := ho r r' _ hlt hgr
      omega
    · exact ⟨rfl, Nat.add_left_cancel h⟩
    · have : o r' + w r' ≤ o r := ho r' r _ hlt hgr.symm
      omega
  refine (feasible_iff ..).mpr ⟨place n (2 * b * m) b w g o, fun u => ?_,
    fun r _ c _ => place_lt_succ hfit hend r c, fun r _ c _ => place_lt_due hfit hend hb r c⟩
  -- No processor is used twice in a time slot.
  rw [← sum_product' (range (n + 1)) (range (2 * b * m + 1)) fun r c =>
    if place n (2 * b * m) b w g o r c = u then size n w r c else 0]
  simp only [ite_size, sum_add_distrib, ← card_filter]
  refine Nat.add_le_add (card_le_one.mpr fun x hx y hy => ?_) (card_le_one.mpr fun x hx y hy => ?_)
  all_goals
    simp only [mem_filter, mem_product, mem_range, Nat.lt_succ_iff] at hx hy
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hx
    obtain ⟨⟨h₅, h₆⟩, h₇, h₈⟩ := hy
  · exact Prod.ext_iff.mpr (place_inj_second hfit hend hitem h₄ h₈ (Nat.lt_succ_of_le h₂)
      (Nat.lt_succ_of_le h₆) (h₃.trans h₇.symm))
  · exact Prod.ext_iff.mpr (place_inj_first hfit hend hitem hb h₁ h₅ (Nat.lt_succ_of_le h₂)
      (Nat.lt_succ_of_le h₆) h₄ h₈ (h₃.trans h₇.symm))

/-! ### From a schedule to a split -/

-- The events of the first `t` time slots, counted slot by slot.
private theorem sum_slots (t : ℕ) (I : Finset ℕ) (f : ℕ → ℕ) :
    ∑ u ∈ range t, ∑ c ∈ I, (if f c = u then 1 else 0) = ∑ c ∈ I, if f c < t then 1 else 0 := by
  rw [sum_comm]
  simp

private theorem sum_slots_rows (t n : ℕ) (w : ℕ → ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ u ∈ range t, ∑ r ∈ range n, ∑ c ∈ range (w r), (if f r c = u then 1 else 0) =
      ∑ r ∈ range n, ∑ c ∈ range (w r), if f r c < t then 1 else 0 := by
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_slots t _ (f r)

-- Per time slot, `x` counts the size-`2` tasks, `y` the size-`1` tasks of the items and `z` the
-- clock tasks. When every slot before `T` is full, each clock task has a size-`1` task next to it.
private theorem prefix_counts {x y z : ℕ → ℕ} {T : ℕ} (h : ∀ u, 2 * x u + y u + z u ≤ 2)
    (hz : ∀ u, z u ≤ 1) (hT : 2 * T ≤ ∑ u ∈ range T, (2 * x u + y u + z u)) :
    ∀ t ≤ T, ∑ u ∈ range t, z u ≤ ∑ u ∈ range t, y u ∧
      ∑ u ∈ range t, x u + ∑ u ∈ range t, z u ≤ t := by
  intro t ht
  have hfull := (sum_eq_sum_iff_of_le fun u (_ : u ∈ range T) => h u).mp
    ((sum_le_sum fun u _ => h u).antisymm (by simpa [Nat.mul_comm] using hT))
  have hu : ∀ u ∈ range t, z u ≤ y u ∧ x u + z u ≤ 1 := fun u hu => by
    have := hfull u (mem_range.mpr ((mem_range.mp hu).trans_le ht))
    have := hz u
    omega
  refine ⟨sum_le_sum fun u h => (hu u h).1, ?_⟩
  rw [← sum_add_distrib]
  exact (sum_le_sum fun u h => (hu u h).2).trans_eq (by simp)

private theorem splits_of_feasible {n m b : ℕ} {w : ℕ → ℕ} (hb : 0 < b) (hw : ∀ r < n, 0 < w r)
    (hs : ∑ r ∈ range n, w r = m * b)
    (h : TwoProcessorUnitSizeChainsMaxLatenessFeasible (grid n (2 * b * m) b w)) :
    Splits n m b w := by
  obtain ⟨s, hcap, hch, hdue⟩ := (feasible_iff ..).mp h
  have hT : 2 * b * m = 2 * (m * b) := by rw [Nat.mul_assoc, Nat.mul_comm b]
  have hw₂ : ∀ r < n, 2 * w r ≤ 2 * b * m := fun r hr => by
    have := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_range.mpr hr)
    omega
  have hmono : ∀ r ≤ n, ∀ c c', c < c' → c' ≤ 2 * b * m → s r c < s r c' := by
    intro r hr c c' h
    induction c', h using Nat.le_induction with
    | base => exact fun h => hch r hr c h
    | succ k _ ih => exact fun h => (ih (by omega)).trans (hch r hr k h)
  have hitem : ∀ r < n, ∀ c < 2 * w r, s r c < 2 * b * m := fun r hr c hc => by
    have := hw₂ r hr
    simpa [due, hr, hc] using hdue r hr.le c (by omega)
  have hslot : ∀ u, 2 * ∑ r ∈ range n, ∑ c ∈ range (w r), (if s r c = u then 1 else 0) +
      ∑ r ∈ range n, ∑ c ∈ range (w r), (if s r (w r + c) = u then 1 else 0) +
      ∑ c ∈ range (m * b), (if s n c = u then 1 else 0) ≤ 2 := by
    intro u
    refine le_trans ?_ (hcap u)
    rw [sum_range_succ, mul_sum, ← sum_add_distrib]
    refine Nat.add_le_add (sum_le_sum fun r hr => ?_) ?_
    · have hr := mem_range.mp hr
      have := hw₂ r hr
      refine le_trans (Nat.le_of_eq ?_) (sum_le_sum_of_subset
        (range_subset_range.mpr (show w r + w r ≤ 2 * b * m + 1 by omega)))
      rw [sum_range_add, mul_sum]
      refine congrArg₂ _ (sum_congr rfl fun c hc => ?_) (sum_congr rfl fun c _ => ?_)
      · simp [size, hr, mem_range.mp hc]
      · simp [size]
    · refine le_trans (Nat.le_of_eq (sum_congr rfl fun c _ => ?_)) (sum_le_sum_of_subset
        (range_subset_range.mpr (show m * b ≤ 2 * b * m + 1 by omega)))
      simp [size]
  have hone : ∀ u, ∑ c ∈ range (m * b), (if s n c = u then 1 else 0) ≤ 1 := fun u => by
    rw [← card_filter]
    refine card_le_one.mpr fun c hc c' hc' => ?_
    simp only [mem_filter, mem_range] at hc hc'
    rcases Nat.lt_trichotomy c c' with hlt | rfl | hlt
    · have := hmono n le_rfl _ _ hlt (by omega)
      omega
    · rfl
    · have := hmono n le_rfl _ _ hlt (by omega)
      omega
  -- The clock runs at least `k * b` of its tasks before time `2 * b * k`.
  have hclock : ∀ k ≤ m, k * b ≤
      ∑ u ∈ range (2 * b * k), ∑ c ∈ range (m * b), if s n c = u then 1 else 0 := by
    intro k hk
    have hkm := Nat.mul_le_mul_right b hk
    rw [sum_slots]
    refine le_trans (Nat.le_of_eq ?_) (sum_le_sum_of_subset (range_subset_range.mpr hkm))
    rw [sum_congr rfl fun c hc => ite_eq_left ?_]
    · simp
    · have hc := mem_range.mp hc
      have h₁ := hdue n le_rfl c (by omega)
      rw [due, ite_eq_right (lt_irrefl n)] at h₁
      exact h₁.trans_le (Nat.mul_le_mul_left (2 * b) ((Nat.div_lt_iff_lt_mul hb).mpr hc))
  have hall : ∀ f : ℕ → ℕ → ℕ, (∀ r < n, ∀ c < w r, f r c < 2 * b * m) →
      ∑ u ∈ range (2 * b * m), ∑ r ∈ range n, ∑ c ∈ range (w r),
        (if f r c = u then 1 else 0) = m * b := fun f hf => by
    rw [sum_slots_rows, ← hs]
    refine sum_congr rfl fun r hr => ?_
    rw [sum_congr rfl fun c hc => ite_eq_left (hf r (mem_range.mp hr) c (mem_range.mp hc))]
    simp
  have hfull := prefix_counts hslot hone (T := 2 * b * m) (by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum,
      hall s fun r hr c hc => hitem r hr c (by omega),
      hall (fun r c => s r (w r + c)) fun r hr c hc => hitem r hr _ (by omega)]
    have := hclock m le_rfl
    omega)
  -- An item belongs to the window of `2 * b` slots in which its last size-`2` task runs.
  let g : ℕ → ℕ := fun r => s r (w r - 1) / (2 * b)
  have hg : ∀ r k, g r < k ↔ s r (w r - 1) < 2 * b * k := fun r k => by
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm k]
  -- The items of the first `k` windows have total weight `k * b`.
  have hgroup : ∀ k ≤ m, ∑ r ∈ range n, (if g r < k then w r else 0) = k * b := by
    intro k hk
    obtain ⟨h₁, h₂⟩ := hfull _ (Nat.mul_le_mul_left (2 * b) hk)
    have h₃ := hclock k hk
    rw [sum_slots_rows _ _ _ fun r c => s r (w r + c)] at h₁
    rw [sum_slots_rows] at h₂
    have hx : ∑ r ∈ range n, (if g r < k then w r else 0) ≤
        ∑ r ∈ range n, ∑ c ∈ range (w r), if s r c < 2 * b * k then 1 else 0 := by
      refine sum_le_sum fun r hr => ?_
      have hr := mem_range.mp hr
      split_ifs with hgk
      · rw [hg] at hgk
        rw [sum_congr rfl fun c hc => ite_eq_left ?_]
        · simp
        · have hc := mem_range.mp hc
          have := hw₂ r hr
          rcases Nat.lt_or_ge c (w r - 1) with h | h
          · exact (hmono r hr.le c _ h (by omega)).trans hgk
          · rwa [show c = w r - 1 by omega]
      · exact Nat.zero_le _
    have hy : ∑ r ∈ range n, ∑ c ∈ range (w r), (if s r (w r + c) < 2 * b * k then 1 else 0) ≤
        ∑ r ∈ range n, (if g r < k then w r else 0) := by
      refine sum_le_sum fun r hr => ?_
      have hr := mem_range.mp hr
      split_ifs with hgk
      · exact (sum_le_sum fun c _ => ite_le_one le_rfl zero_le_one).trans_eq (by simp)
      · rw [hg] at hgk
        refine Nat.le_of_eq (sum_eq_zero fun c hc => ite_eq_right ?_)
        have := mem_range.mp hc
        have := hw₂ r hr
        have := hw r hr
        have := hmono r hr.le (w r - 1) (w r + c) (by omega) (by omega)
        omega
    have h₄ : 2 * b * k = 2 * (k * b) := by rw [Nat.mul_assoc, Nat.mul_comm b]
    omega
  refine ⟨g, fun r hr => ?_, fun t ht => ?_⟩
  · have := hw r hr
    exact (hg r m).mpr (hitem r hr _ (by omega))
  · have h₁ := hgroup t ht.le
    have h₂ := hgroup (t + 1) ht
    have h₃ : ∑ r ∈ range n, (if g r < t + 1 then w r else 0) =
        ∑ r ∈ range n, (if g r < t then w r else 0) +
          ∑ r ∈ range n, if g r = t then w r else 0 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun r _ => by split_ifs <;> omega
    rw [Nat.add_one_mul] at h₂
    omega

/-! ### 3-PARTITION as a split -/

private theorem splits_congr {n m b : ℕ} {w w' : ℕ → ℕ} (h : ∀ r < n, w r = w' r) :
    Splits n m b w ↔ Splits n m b w' := by
  refine exists_congr fun g => and_congr_right fun _ => forall₂_congr fun t _ => ?_
  rw [sum_congr rfl fun r hr => by rw [h r (mem_range.mp hr)]]

private theorem sum_groups {n m : ℕ} {g : ℕ → ℕ} (hg : ∀ r < n, g r < m) (w : ℕ → ℕ) :
    ∑ t ∈ range m, ∑ r ∈ range n, (if g r = t then w r else 0) = ∑ r ∈ range n, w r := by
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr (hg r (mem_range.mp hr)))]

private theorem sum_of_splits {n m b : ℕ} {w : ℕ → ℕ} (h : Splits n m b w) :
    ∑ r ∈ range n, w r = m * b := by
  obtain ⟨g, hg, hsum⟩ := h
  rw [← sum_groups hg, sum_congr rfl fun t ht => hsum t (mem_range.mp ht)]
  simp

private theorem length_filter_range (n t : ℕ) (g : ℕ → ℕ) :
    ((List.range n).filter fun j => g j == t).length = ∑ j ∈ range n, if g j = t then 1 else 0 := by
  rw [← card_filter]
  rfl

-- With `B + 1` added to every item, a group of weight `4 * B + 3` has room for three items only.
private theorem threePartition_iff_splits (a : List ℕ) (B : ℕ) :
    ThreePartition.WellFormed (a, B) ∧ ThreePartitionFeasible (a, B) ↔
      Splits a.length (a.length / 3) (4 * B + 3) fun r => a.getD r 0 + B + 1 := by
  have hpad : ∀ (g : ℕ → ℕ) (t : ℕ),
      ∑ r ∈ range a.length, (if g r = t then a.getD r 0 + B + 1 else 0) =
        ∑ r ∈ range a.length, (if g r = t then a.getD r 0 else 0) +
          (B + 1) * ∑ r ∈ range a.length, (if g r = t then 1 else 0) := fun g t => by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => by split_ifs <;> omega
  constructor
  · rintro ⟨-, l, -, hlt, hgroup⟩
    refine ⟨fun r => l.getD r 0, hlt, fun t ht => ?_⟩
    obtain ⟨hc, hsum⟩ := hgroup t ht
    rw [length_filter_range _ _ fun j => l.getD j 0] at hc
    rw [hpad, hc, hsum]
    omega
  · rintro ⟨g, hlt, hgroup⟩
    simp only [hpad] at hgroup
    have hle : ∀ t ∈ range (a.length / 3),
        ∑ r ∈ range a.length, (if g r = t then 1 else 0) ≤ 3 := fun t ht => by
      have h := hgroup t (mem_range.mp ht)
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (a := B + 1) (by omega))
    have hcount := sum_groups hlt fun _ => 1
    have hsum := sum_le_sum hle
    simp only [sum_const, card_range, smul_eq_mul, Nat.mul_one] at hcount hsum
    have h3 : a.length % 3 = 0 := by omega
    have hthree := (sum_eq_sum_iff_of_le hle).mp (by
      simp only [sum_const, card_range, smul_eq_mul]
      omega)
    have hassign : ∀ (t : ℕ) (f : ℕ → ℕ), ∑ j ∈ range a.length,
        (if ((List.range a.length).map g).getD j 0 = t then f j else 0) =
          ∑ j ∈ range a.length, (if g j = t then f j else 0) := fun t f =>
      sum_congr rfl fun j hj => by simp [mem_range.mp hj]
    refine ⟨h3, (List.range a.length).map g, by simp, fun j hj => ?_, fun t ht => ?_⟩
    · simpa [show j < a.length from hj] using hlt j hj
    · have h := hgroup t ht
      rw [hthree t (mem_range.mpr ht)] at h
      rw [length_filter_range _ _ fun j => ((List.range a.length).map g).getD j 0]
      exact ⟨(hassign t fun _ => 1).trans (hthree t (mem_range.mpr ht)),
        (hassign t fun j => a.getD j 0).trans (by omega)⟩

/-! ### Polynomial time -/

private theorem polyRaw_grid {α : Type} [BitstringEncoding α] {n T b : α → ℕ} {w : α → ℕ → ℕ}
    (hn : PolyRaw n) (hT : PolyRaw T) (hb : PolyRaw b) (hw : PolyRaw fun p : α × ℕ => w p.1 p.2)
    (q : Polynomial ℕ) (hq : ∀ a, (n a + 1) * (T a + 1) ≤ q.eval (bitEncode a).length) :
    PolyRaw fun a => grid (n a) (T a) (b a) (w a) := by
  have hN : PolyRaw fun a => n a + 1 := .natAdd hn (.const 1)
  have hn' : PolyRaw fun p : α × ℕ => n p.1 := .comp .fst hn
  have hT' : PolyRaw fun p : α × ℕ => T p.1 := .comp .fst hT
  have hb' : PolyRaw fun p : α × ℕ => b p.1 := .comp .fst hb
  have hW : PolyRaw fun p : α × ℕ => T p.1 + 1 := .natAdd hT' (.const 1)
  have hr : PolyRaw fun p : α × ℕ => p.2 / (T p.1 + 1) := .natDiv .snd hW
  have hc : PolyRaw fun p : α × ℕ => p.2 % (T p.1 + 1) :=
    .comp (.pair .snd hW) BinaryNatArith.natMod_raw
  have hwr : PolyRaw fun p : α × ℕ => w p.1 (p.2 / (T p.1 + 1)) := .comp (.pair .fst hr) hw
  have hsize : PolyRaw fun p : α × ℕ =>
      size (n p.1) (w p.1) (p.2 / (T p.1 + 1)) (p.2 % (T p.1 + 1)) :=
    (PolyRaw.ite (.boolOp and (.comp (.pair hr hn') .natLt) (.comp (.pair hc hwr) .natLt))
      (.const 2) (.const 1)).congr fun p => by simp [size]
  have hdue : PolyRaw fun p : α × ℕ =>
      due (n p.1) (T p.1) (b p.1) (w p.1) (p.2 / (T p.1 + 1)) (p.2 % (T p.1 + 1)) :=
    (PolyRaw.ite (.comp (.pair hr hn') .natLt)
      (.ite (.comp (.pair hc (.natMul (.const 2) hwr)) .natLt) hT'
        (.natAdd (.natAdd hT' (.natAdd (.natMul hr hW) hc)) (.const 1)))
      (.natMul (.natMul (.const 2) hb') (.natAdd (.natDiv hc hb') (.const 1)))).congr
        fun p => by simp only [decide_eq_true_eq]; rfl
  have harc : PolyRaw fun p : α × ℕ => p.2 + p.2 / T p.1 := .natAdd .snd (.natDiv .snd hT')
  exact .pair (.listMap (.range (.natMul hN (.natAdd hT (.const 1))) q hq)
      (.pair hsize (.pair hdue (.const 0))))
    (.pair (.listMap (.range (.natMul hN hT) q fun a =>
      (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (hq a))
      (.pair harc (.natAdd harc (.const 1)))) (.const (0, 0)))

-- A bit string whose length bounds the numbers of the 3-PARTITION instance after it.
private abbrev Input := List Bool × (List ℕ × ℕ)

private def target (u : Input) : ℕ := 4 * min u.2.2 u.1.length + 3

-- The sum of the items of `l`, each enlarged by `B + 1`, counted in unary.
private def weight (u : Input) (l : List ℕ) : ℕ :=
  (l.flatMap fun v => List.range (min v u.1.length + min u.2.2 u.1.length + 1)).length

private def build (u : Input) : TwoProcessorUnitSizeChainsMaxLatenessInstance :=
  if weight u u.2.1 = u.2.1.length / 3 * target u then
    grid u.2.1.length (2 * target u * (u.2.1.length / 3)) (target u)
      fun r => weight u ((u.2.1.drop r).take 1)
  else ([], [], (0, 0))

private theorem polyRaw_build : PolyRaw build := by
  have hU : PolyRaw fun u : Input => u.1.length := .comp .fst .length
  have ha : PolyRaw fun u : Input => u.2.1 := .snd_fst
  have hn : PolyRaw fun u : Input => u.2.1.length := .comp ha .length
  have hmin : ∀ {γ : Type} [BitstringEncoding γ] {f g : γ → ℕ}, PolyRaw f → PolyRaw g →
      PolyRaw fun c => min (f c) (g c) := fun hf hg =>
    (PolyRaw.natSub hf (.natSub hf hg)).congr fun _ => by omega
  have hB : PolyRaw fun u : Input => min u.2.2 u.1.length := hmin .snd_snd hU
  have ht : PolyRaw target := .natAdd (.natMul (.const 4) hB) (.const 3)
  have hm : PolyRaw fun u : Input => u.2.1.length / 3 := .natDiv hn (.const 3)
  have hlen : ∀ u : Input, u.1.length + u.2.1.length ≤ (bitEncode u).length := fun u => by
    have h₁ := PolyRaw.length_le_encode_list u.1
    have h₂ := PolyRaw.length_le_encode_list u.2.1
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  have hu : ∀ {f : Input → ℕ}, PolyRaw f → PolyRaw fun q : (Input × List ℕ) × ℕ => f q.1.1 :=
    fun hf => .comp (f := fun q : (Input × List ℕ) × ℕ => q.1.1) (.comp .fst .fst) hf
  have hw : PolyRaw fun p : Input × List ℕ => weight p.1 p.2 :=
    .comp (.listFlatMap (h := fun p : Input × List ℕ => p.2)
      (f := fun p v => List.range (min v p.1.1.length + min p.1.2.2 p.1.1.length + 1)) .snd
      (.range (.natAdd (.natAdd (hmin .snd (hu hU)) (hu hB)) (.const 1))
        (2 * Polynomial.X + 1) fun q => by
          have := PolyRaw.length_le_encode_list q.1.1.1
          simp only [PolyRaw.encode_prod, List.length_append, length_delimit, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
          omega)) .length
  have hd : PolyRaw fun p : Input × ℕ => (p.1.2.1.drop p.2).take 1 :=
    .comp (f := fun p : Input × ℕ => (p.1.2.1, p.2))
      (.pair (.comp (f := fun p : Input × ℕ => p.1) .fst ha) .snd) .dropTakeOne
  have hw₁ : PolyRaw fun p : Input × ℕ => weight p.1 ((p.1.2.1.drop p.2).take 1) :=
    .comp (f := fun p : Input × ℕ => (p.1, (p.1.2.1.drop p.2).take 1)) (.pair .fst hd) hw
  have hw₂ : PolyRaw fun u : Input => weight u u.2.1 :=
    .comp (f := fun u : Input => (u, u.2.1)) (.pair .id ha) hw
  have htest : PolyRaw fun u : Input =>
      decide (weight u u.2.1 = u.2.1.length / 3 * target u) :=
    .comp (f := fun u : Input => (weight u u.2.1, u.2.1.length / 3 * target u))
      (.pair hw₂ (.natMul hm ht)) .natEq
  have hq : ∀ u : Input, (u.2.1.length + 1) * (2 * target u * (u.2.1.length / 3) + 1) ≤
      ((Polynomial.X + 1) * (2 * (4 * Polynomial.X + 3) * Polynomial.X + 1) :
        Polynomial ℕ).eval (bitEncode u).length := fun u => by
    have := hlen u
    simp only [target, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat]
    gcongr <;> omega
  have hgrid := polyRaw_grid (w := fun u r => weight u ((u.2.1.drop r).take 1)) hn
    (.natMul (.natMul (.const 2) ht) hm) ht hw₁ _ hq
  exact (PolyRaw.ite htest hgrid (.const ([], [], (0, 0)))).congr fun u => by
    simp only [build, decide_eq_true_eq]

private theorem build_correct {U : List Bool} {a : List ℕ} {B : ℕ} (ha : ∀ v ∈ a, v ≤ U.length)
    (hB : B ≤ U.length) :
    WellFormed (build (U, a, B)) ∧
        TwoProcessorUnitSizeChainsMaxLatenessFeasible (build (U, a, B)) ↔
      ThreePartition.WellFormed (a, B) ∧ ThreePartitionFeasible (a, B) := by
  have hweight : ∀ l : List ℕ, (∀ v ∈ l, v ≤ U.length) →
      weight (U, a, B) l = (l.map fun v => v + B + 1).sum := fun l hl => by
    simp only [weight, List.length_flatMap, List.length_range]
    refine congrArg List.sum (List.map_congr_left fun v hv => ?_)
    rw [Nat.min_eq_left (hl v hv), Nat.min_eq_left hB]
  have ht : target (U, a, B) = 4 * B + 3 := by simp only [target, Nat.min_eq_left hB]
  have hitem : ∀ r < a.length, weight (U, a, B) ((a.drop r).take 1) = a.getD r 0 + B + 1 :=
    fun r hr => by
      rw [hweight _ fun v hv => ha v (List.mem_of_mem_drop (List.mem_of_mem_take hv)),
        List.drop_eq_getElem_cons hr]
      simp [hr]
  have hsum : weight (U, a, B) a = ∑ r ∈ range a.length, (a.getD r 0 + B + 1) := by
    rw [hweight a ha, ← Fin.sum_univ_eq_sum_range fun r => a.getD r 0 + B + 1,
      ← Fin.sum_univ_fun_getElem]
    simp
  rw [threePartition_iff_splits]
  unfold build
  simp only [ht, hsum]
  split_ifs with h
  · rw [and_iff_right (grid_wellFormed ..), ← splits_congr hitem]
    refine ⟨splits_of_feasible (by omega) (fun r hr => by rw [hitem r hr]; omega) ?_,
      feasible_of_splits (by omega)⟩
    rw [← h]
    exact sum_congr rfl fun r hr => hitem r (mem_range.mp hr)
  · exact ⟨fun h' => absurd rfl h'.1.1, fun h' => absurd (sum_of_splits h') h⟩

/-- **SAT reduces to MULTIPROCESSOR-TASK SCHEDULING `P2|chains;p_i=1;size_i|L_max`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker, Knust, Roper and Zinder (2000), as recorded in the
Brucker-Knust classification. -/
public theorem satDec_polyManyOneRed_twoProcessorUnitSizeChainsMaxLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorUnitSizeChainsMaxLatenessDec := by
  obtain ⟨f, hf, he, p, hp⟩ := satDec_polyManyOneRed_threePartition_bounded
  let U : List Bool → List Bool := fun x => List.replicate (p.eval x.length) true
  have hbuild := PolyRaw.decodeElim (α := Input)
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool)
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
    polyRaw_build ([], [], (0, 0))
  refine ⟨fun x => bitEncode ((bitDecode (α := Input) (delimit (bitEncode (U x)) ++ f x)).elim
    ([], [], (0, 0)) build),
    ((polyPack ((polyReplicate p).comp polyEncode) hf).comp hbuild).comp polyEncode, fun x => ?_⟩
  have hdec : bitDecode (α := Input) (delimit (bitEncode (U x)) ++ f x) =
      (bitDecode (α := ThreePartitionInstance) (f x)).map fun i => (U x, i) := by
    cases h : bitDecode (α := Input) (delimit (bitEncode (U x)) ++ f x) with
    | none =>
      have h' := decode_pair_isSome (α := List Bool) (β := List ℕ × ℕ)
        (delimit (bitEncode (U x)) ++ f x)
      rw [h] at h'
      cases hx : bitDecode (α := ThreePartitionInstance) (f x) <;> simp_all
    | some i =>
      obtain ⟨h₁, h₂⟩ := decode_pair_fields h
      simp_all
  rw [he, Bool.eq_iff_iff]
  simp only [twoProcessorUnitSizeChainsMaxLatenessDec, bitDecode_bitEncode, decide_eq_true_eq,
    hdec, threePartitionDec]
  cases hx : bitDecode (α := ThreePartitionInstance) (f x) with
  | none => simp [WellFormed]
  | some i =>
    obtain ⟨a, B⟩ := i
    obtain ⟨ha, hB⟩ := hp x _ hx
    simp only [Option.map_some, Option.elim_some, decide_eq_true_eq]
    exact (build_correct (by simpa [U] using ha) (by simpa [U] using hB)).symm

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLateness
