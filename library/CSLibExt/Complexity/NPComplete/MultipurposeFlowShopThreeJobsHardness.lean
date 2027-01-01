/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Data.List.Nodup
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# SAT reduces to MPM FLOW SHOP WITH THREE JOBS

This module proves `satDec_polyManyOneRed_multipurposeFlowShopThreeJobs`: SAT has a
polynomial-time many-one reduction to `FMPM|n = 3|C_max`. The reduction goes through binary
PARTITION, and its second part, from PARTITION to the shop, is derived here.

Let `a_0, …, a_{n-1}` be the items, let `b` be a bound and put `f = n b`. Item `i` gets five
consecutive stages and, for itself alone, the four machines `U = 4 i`, `V = 4 i + 1`, `4 i + 2`
and `4 i + 3`. The processing times of the three jobs in these stages are:

| machines    | job 0   | job 1   | job 2 |
| ----------- | ------- | ------- | ----- |
| `{U}`       | `f`     | `0`     | `0`   |
| `{V}`       | `0`     | `f`     | `0`   |
| `{4 i + 2}` | `0`     | `0`     | `f`   |
| `{U, V}`    | `f + b` | `f + b` | `a_i` |
| `{4 i + 3}` | `0`     | `0`     | `f`   |

The makespan bound is `n (2 f + b) + b`, so jobs 0 and 1 can each wait for at most `b` time units.
Job 2 has little slack too: it cannot process item `i` before jobs 0 and 1 have started on `U`
and `V`, nor after they are done there. In between, the item takes `a_i` time units on `U` or `V`
and delays the job that uses this machine next by as much. Jobs 0 and 1 may exchange the two
machines, but then they only exchange their delays. So a schedule splits the items into two parts
of sum at most `b`, and every such split gives a schedule (`shop_feasible_iff`). For `b` half the
sum of the items, rounded down, this is PARTITION.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobs

/-! ### The shop of a list of items -/

-- The machine sets of the five stages of item `i`.
private def block (i : ℕ) : List (List ℕ) :=
  [[4 * i], [4 * i + 1], [4 * i + 2], [4 * i, 4 * i + 1], [4 * i + 3]]

-- The processing times of each job in the five stages of an item `a`.
private def times (f b a : ℕ) : Fin 3 → List ℕ
  | 0 => [f, 0, 0, f + b, 0]
  | 1 => [0, f, 0, f + b, 0]
  | 2 => [0, 0, f, a, f]

-- The shop of the items `as` with the bound `b`: the table above for each item in turn.
private def shop (as : List ℕ) (b : ℕ) : MultipurposeFlowShopThreeJobsInstance :=
  let f := as.length * b
  (4 * as.length, (List.range as.length).flatMap block,
    [as.flatMap fun a => times f b a 0, as.flatMap fun a => times f b a 1,
      as.flatMap fun a => times f b a 2],
    as.length * (2 * f + b) + b)

-- Lookup in a list that is made of blocks of five entries.
section Blocks

variable {α β : Type} {g : α → List β}

private theorem length_blocks (hg : ∀ x, (g x).length = 5) (l : List α) :
    (l.flatMap g).length = 5 * l.length := by
  simp [List.length_flatMap, hg, Nat.mul_comm]

private theorem drop_blocks (hg : ∀ x, (g x).length = 5) (l : List α) (i : ℕ) :
    (l.flatMap g).drop (5 * i) = (l.drop i).flatMap g := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ, ← List.drop_drop, ih, ← List.drop_drop]
    cases l.drop i with
    | nil => rfl
    | cons x t => exact List.drop_left' (hg x)

private theorem getD_blocks (hg : ∀ x, (g x).length = 5) (d : β) {l : List α} {i k : ℕ}
    (hi : i < l.length) (hk : k < 5) :
    (l.flatMap g).getD (5 * i + k) d = (g l[i]).getD k d := by
  rw [List.getD_eq_getElem?_getD, ← List.getElem?_drop, drop_blocks hg,
    List.drop_eq_getElem_cons hi, List.flatMap_cons, List.getElem?_append_left (by rwa [hg]),
    List.getD_eq_getElem?_getD]

end Blocks

variable {as : List ℕ} {b i k : ℕ}

private theorem length_stages (as : List ℕ) (b : ℕ) : (shop as b).2.1.length = 5 * as.length :=
  (length_blocks (g := block) (fun _ => rfl) _).trans (by rw [List.length_range])

private theorem get_stage (hi : i < as.length) (hk : k < 5)
    (h : 5 * i + k < (shop as b).2.1.length) :
    (shop as b).2.1.get ⟨5 * i + k, h⟩ = (block i).getD k [] := by
  rw [List.get_eq_getElem, ← List.getD_eq_getElem _ [] h]
  exact (getD_blocks (g := block) (fun _ => rfl) [] (by simpa using hi) hk).trans (by simp)

private theorem get_time (hi : i < as.length) (hk : k < 5)
    (h : 5 * i + k < (shop as b).2.1.length) (j : Fin 3) :
    processingTime (shop as b) j ⟨5 * i + k, h⟩ = (times (as.length * b) b as[i] j).getD k 0 := by
  fin_cases j <;> exact getD_blocks (fun _ => rfl) 0 hi hk

-- The machines of different items are different.
private theorem mem_block {x : ℕ} {M : List ℕ} (h : M ∈ block i) (hx : x ∈ M) : x / 4 = i := by
  simp only [block, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;> omega

private theorem nodup_stages (n : ℕ) :
    (((List.range n).flatMap block).map List.toFinset).Nodup := by
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij M hi hj => ?_⟩
  · have pair (z : ℕ) : ({z} : Finset ℕ) ≠ {4 * i, 4 * i + 1} := fun h => by
      simpa using congrArg Finset.card h
    simp [block, pair, (pair _).symm]
  · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hi
    obtain ⟨B, hB, h⟩ := List.mem_map.mp hj
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil A (by rintro rfl; simp [block] at hA)
    have hx' : x ∈ B := by rwa [← List.mem_toFinset, h, List.mem_toFinset]
    exact hij ((mem_block hA hx).symm.trans (mem_block hB hx'))

private theorem shop_wellFormed (h : as ≠ []) (b : ℕ) : WellFormed (shop as b) := by
  have hr := length_stages as b
  have hn := List.length_pos_iff.mpr h
  refine ⟨⟨List.ne_nil_of_length_pos (by omega), fun M hM x hx => ?_, nodup_stages _⟩, rfl, ?_⟩
  · obtain ⟨i, hi, hM⟩ := List.mem_flatMap.mp hM
    have := mem_block hM hx
    have := List.mem_range.mp hi
    change x < 4 * as.length
    omega
  · intro row hrow
    simp only [shop, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rw [hr]
    rcases hrow with rfl | rfl | rfl <;> exact length_blocks (fun _ => rfl) _

/-! ### Schedules, block by block -/

private theorem Ico_disjoint_Ico {p q r s : ℕ} :
    Disjoint (Finset.Ico p q) (Finset.Ico r s) ↔ min q s ≤ max p r := by
  rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico]

-- A schedule of the shop: `S j i k` and `M j i k` are the start time and the machine of job `j` in
-- stage `k < 5` of the block of item `i`, and `S j i 5` is its start time in the next block or,
-- after the last one, a time by which it is done.
private structure Plan (as : List ℕ) (b : ℕ) (S M : Fin 3 → ℕ → ℕ → ℕ) : Prop where
  next (j : Fin 3) (i : ℕ) : S j i 5 = S j (i + 1) 0
  done (j : Fin 3) : S j as.length 0 ≤ (shop as b).2.2.2
  machine {i : ℕ} (hi : i < as.length) (j : Fin 3) (k : ℕ) (hk : k < 5 := by omega) :
    M j i k ∈ (block i).getD k []
  bound {i : ℕ} (hi : i < as.length) (j : Fin 3) (k : ℕ) (hk : k < 5 := by omega) :
    S j i k + (times (as.length * b) b as[i] j).getD k 0 ≤ (shop as b).2.2.2
  run {i : ℕ} (hi : i < as.length) (j : Fin 3) (k k' : ℕ) (hk : k < 5 := by omega)
    (hk' : k' = k + 1 := by omega) :
    S j i k + (times (as.length * b) b as[i] j).getD k 0 ≤ S j i k'
  apart {i : ℕ} (hi : i < as.length) (j j' : Fin 3) (k k' : ℕ) (hne : (j, k) ≠ (j', k'))
    (he : M j i k = M j' i k') (hk : k < 5 := by omega) (hk' : k' < 5 := by omega) :
    min (S j i k + (times (as.length * b) b as[i] j).getD k 0)
      (S j' i k' + (times (as.length * b) b as[i] j').getD k' 0) ≤ max (S j i k) (S j' i k')

private theorem exists_plan (h : MultipurposeFlowShopThreeJobsFeasible (shop as b)) :
    ∃ S M, Plan as b S M := by
  obtain ⟨σ, a, ⟨hμ, hc, hd⟩, hK⟩ := h
  have hr := length_stages as b
  -- Time stands at the makespan bound after the last stage.
  let S (j : Fin 3) (i k : ℕ) : ℕ :=
    if h : 5 * i + k < (shop as b).2.1.length then σ j ⟨_, h⟩ else (shop as b).2.2.2
  let M (j : Fin 3) (i k : ℕ) : ℕ :=
    if h : 5 * i + k < (shop as b).2.1.length then a j ⟨_, h⟩ else 0
  have hS (j : Fin 3) {i k : ℕ} (h : 5 * i + k < (shop as b).2.1.length) :
      S j i k = σ j ⟨_, h⟩ := dite_eq_left h
  have hM (j : Fin 3) {i k : ℕ} (h : 5 * i + k < (shop as b).2.1.length) :
      M j i k = a j ⟨_, h⟩ := dite_eq_left h
  have bound {i : ℕ} (hi : i < as.length) (j : Fin 3) (k : ℕ) (hk : k < 5) :
      S j i k + (times (as.length * b) b as[i] j).getD k 0 ≤ (shop as b).2.2.2 := by
    have h : 5 * i + k < (shop as b).2.1.length := by omega
    rw [hS j h, ← get_time hi hk h]
    exact (Finset.le_sup (f := fun s => σ j s + processingTime (shop as b) j s)
      (Finset.mem_univ ⟨_, h⟩)).trans (hK j)
  refine ⟨S, M, fun _ _ => rfl, fun j => (dite_eq_right (by omega)).le, ?_, bound, ?_, ?_⟩
  · intro i hi j k hk
    have h : 5 * i + k < (shop as b).2.1.length := by omega
    rw [hM j h, ← get_stage hi hk h]
    exact hμ j ⟨_, h⟩
  · rintro i hi j k _ hk rfl
    by_cases h' : 5 * i + (k + 1) < (shop as b).2.1.length
    · have h : 5 * i + k < (shop as b).2.1.length := by omega
      rw [hS j h, hS j h', ← get_time hi hk h]
      exact hc j ⟨_, h⟩ h'
    · rw [show S j i (k + 1) = _ from dite_eq_right h']
      exact bound hi j k hk
  · intro i hi j j' k k' hne he hk hk'
    have h : 5 * i + k < (shop as b).2.1.length := by omega
    have h' : 5 * i + k' < (shop as b).2.1.length := by omega
    rw [hM j h, hM j' h'] at he
    rw [hS j h, hS j' h', ← get_time hi hk h, ← get_time hi hk' h', ← Ico_disjoint_Ico]
    refine hd j ⟨_, h⟩ j' ⟨_, h'⟩ (fun e => hne ?_) (Fin.ext he)
    have e₂ : 5 * i + k = 5 * i + k' := congrArg (fun q => q.2.val) e
    exact Prod.ext (congrArg (fun q => q.1) e) (by omega)

private theorem Plan.feasible {S M : Fin 3 → ℕ → ℕ → ℕ} (h : Plan as b S M) :
    MultipurposeFlowShopThreeJobsFeasible (shop as b) := by
  have hr := length_stages as b
  have split (s : Stage (shop as b)) : ∃ i k, ∃ h : 5 * i + k < (shop as b).2.1.length,
      i < as.length ∧ k < 5 ∧ s = ⟨5 * i + k, h⟩ := by
    have := s.isLt
    exact ⟨s.val / 5, s.val % 5, by omega, by omega, by omega, Fin.ext (by dsimp only; omega)⟩
  have at_ (F : ℕ → ℕ → ℕ) {i k : ℕ} (hk : k < 5) :
      F ((5 * i + k) / 5) ((5 * i + k) % 5) = F i k := by
    rw [show (5 * i + k) / 5 = i by omega, show (5 * i + k) % 5 = k by omega]
  have own {i k : ℕ} (hi : i < as.length) (hk : k < 5) (j : Fin 3) : M j i k / 4 = i :=
    mem_block (by
      rw [List.getD_eq_getElem _ _ (show k < (block i).length from hk)]
      exact List.getElem_mem _) (h.machine hi j k)
  refine ⟨fun j s => S j (s.val / 5) (s.val % 5), fun j s => ⟨M j (s.val / 5) (s.val % 5), ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨i, k, h', hi, hk, rfl⟩ := split s
    have := own hi hk j
    rw [at_ (M j) hk]
    change _ < 4 * as.length
    omega
  · intro (j : Fin 3) s
    obtain ⟨i, k, h', hi, hk, rfl⟩ := split s
    dsimp only
    rw [get_stage hi hk h', at_ (M j) hk]
    exact h.machine hi j k
  · intro (j : Fin 3) s hs
    obtain ⟨i, k, h', hi, hk, rfl⟩ := split s
    dsimp only
    rw [get_time hi hk h', at_ (S j) hk]
    refine (h.run hi j k (k + 1)).trans_eq ?_
    rcases Nat.lt_or_ge (k + 1) 5 with hk' | hk'
    · exact (at_ (S j) hk').symm
    · obtain rfl : k = 4 := by omega
      exact (h.next j i).trans (at_ (S j) (i := i + 1) (k := 0) (by omega)).symm
  · intro (j : Fin 3) s (j' : Fin 3) s' hne he
    obtain ⟨i, k, h₁, hi, hk, rfl⟩ := split s
    obtain ⟨i', k', h₂, hi', hk', rfl⟩ := split s'
    have he := congrArg Fin.val he
    dsimp only at he ⊢
    rw [at_ (M j) hk, at_ (M j') hk'] at he
    obtain rfl : i = i' := (own hi hk j).symm.trans (he ▸ own hi' hk' j')
    rw [get_time hi hk h₁, get_time hi hk' h₂, at_ (S j) hk, at_ (S j') hk', Ico_disjoint_Ico]
    refine h.apart hi j j' k k' (fun e => hne ?_) he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rfl
  · intro (j : Fin 3)
    refine Finset.sup_le fun s _ => ?_
    obtain ⟨i, k, h', hi, hk, rfl⟩ := split s
    dsimp only
    rw [get_time hi hk h', at_ (S j) hk]
    exact h.bound hi j k

/-! ### From a schedule to a split of the items -/

-- `Split as i o p q`: the first `i` items split into two lists whose sums are at most `p - o` and
-- `q - o`.
private def Split (as : List ℕ) (i o p q : ℕ) : Prop :=
  ∃ s r : List ℕ, s.Sublist (as.take i) ∧ r.Sublist (as.take i) ∧
    s.sum + r.sum = (as.take i).sum ∧ o + s.sum ≤ p ∧ o + r.sum ≤ q

private theorem Split.symm {o p q : ℕ} : Split as i o p q → Split as i o q p := by
  rintro ⟨s, r, hs, hr, he, hp, hq⟩
  exact ⟨r, s, hr, hs, by omega, hq, hp⟩

private theorem Split.step {o p q c p' q' : ℕ} (h : Split as i o p q) (hi : i < as.length)
    (hp : p + c + as[i] ≤ p') (hq : q + c ≤ q') : Split as (i + 1) (o + c) p' q' := by
  obtain ⟨s, r, hs, hr, he, hp₀, hq₀⟩ := h
  have ht : as.take (i + 1) = as.take i ++ [as[i]] := List.take_succ_eq_append_getElem hi
  refine ⟨s ++ [as[i]], r, ht ▸ hs.append (.refl _), ht ▸ hr.trans (List.sublist_append_left _ _),
    ?_, ?_, by omega⟩ <;> simp only [ht, List.sum_append, List.sum_singleton] <;> omega

variable {S M : Fin 3 → ℕ → ℕ → ℕ}

-- The way of a job through the five stages of a block.
private theorem Plan.way (h : Plan as b S M) (hi : i < as.length) (j : Fin 3) :
    let t := times (as.length * b) b as[i] j
    S j i 0 + t.getD 0 0 ≤ S j i 1 ∧ S j i 1 + t.getD 1 0 ≤ S j i 2 ∧
      S j i 2 + t.getD 2 0 ≤ S j i 3 ∧ S j i 3 + t.getD 3 0 ≤ S j i 4 ∧
      S j i 4 + t.getD 4 0 ≤ S j (i + 1) 0 :=
  ⟨h.run hi j 0 1, h.run hi j 1 2, h.run hi j 2 3, h.run hi j 3 4, h.next j i ▸ h.run hi j 4 5⟩

-- A job that spends at least `c` time units in every block enters block `i` at the time `c * i` at
-- the earliest, and early enough to leave time for the remaining blocks.
private theorem Plan.window (h : Plan as b S M) {j : Fin 3} {c : ℕ}
    (hc : ∀ i < as.length, S j i 0 + c ≤ S j (i + 1) 0) (hi : i ≤ as.length) :
    c * i ≤ S j i 0 ∧ S j i 0 + c * as.length ≤ (shop as b).2.2.2 + c * i := by
  have key (i d : ℕ) (hd : i + d ≤ as.length) : S j i 0 + c * d ≤ S j (i + d) 0 := by
    induction d with
    | zero => simp
    | succ d ih =>
      have := ih (by omega)
      have := hc (i + d) (by omega)
      rw [Nat.mul_succ, ← Nat.add_assoc i]
      omega
  have := h.done j
  have h₁ := key 0 i (by omega)
  have h₂ := key i (as.length - i) (by omega)
  have h₃ : c * as.length = c * i + c * (as.length - i) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hi]
  rw [Nat.zero_add] at h₁
  rw [Nat.add_sub_cancel' hi] at h₂
  omega

-- In every block, one of the jobs 0 and 1 waits for the length of the item. The two jobs may
-- exchange the machines `4 * i` and `4 * i + 1`, and with them the delays that they have so far.
private theorem Plan.delay (h : Plan as b S M) (hi : i < as.length) {c : ℕ}
    (hc : c = 2 * (as.length * b) + b) :
    (S 0 i 0 + c + as[i] ≤ S 0 (i + 1) 0 ∧ S 1 i 0 + c ≤ S 1 (i + 1) 0) ∨
      (S 1 i 0 + c + as[i] ≤ S 1 (i + 1) 0 ∧ S 0 i 0 + c ≤ S 0 (i + 1) 0) ∨
      (S 0 i 0 + c + as[i] ≤ S 1 (i + 1) 0 ∧ S 1 i 0 + c ≤ S 0 (i + 1) 0) ∨
      (S 1 i 0 + c + as[i] ≤ S 0 (i + 1) 0 ∧ S 0 i 0 + c ≤ S 1 (i + 1) 0) := by
  have way {i : ℕ} (hi : i < as.length) :=
    And.intro (h.way hi 0) (And.intro (h.way hi 1) (h.way hi 2))
  have a₁ := h.apart hi 0 1 3 3 (by simp)
  have a₂ := h.apart hi 0 1 0 3 (by simp)
  have a₃ := h.apart hi 1 0 1 3 (by simp)
  have a₄ := h.apart hi 0 2 0 3 (by simp)
  have a₅ := h.apart hi 1 2 1 3 (by simp)
  have a₆ := h.apart hi 0 2 3 3 (by simp)
  have a₇ := h.apart hi 1 2 3 3 (by simp)
  have m₀ : M 0 i 0 = 4 * i := by simpa [block] using h.machine hi 0 0
  have m₁ : M 1 i 1 = 4 * i + 1 := by simpa [block] using h.machine hi 1 1
  have m (j : Fin 3) : M j i 3 = 4 * i ∨ M j i 3 = 4 * i + 1 := by
    simpa [block] using h.machine hi j 3
  have hK : (shop as b).2.2.2 = c * as.length + b := by subst hc; simp only [shop]; ring
  have hK' : (shop as b).2.2.2 = 2 * (as.length * b) * as.length + as.length * b + b := by
    simp only [shop]; ring
  have hb : b * i + b ≤ as.length * b :=
    (Nat.mul_le_mul_left b hi).trans_eq (Nat.mul_comm b as.length)
  have hci : c * i = 2 * (as.length * b) * i + b * i := hc ▸ Nat.add_mul _ _ _
  simp only [times, List.getD_cons_zero, List.getD_cons_succ, m₀, m₁]
    at way a₁ a₂ a₃ a₄ a₅ a₆ a₇
  generalize as.length * b = f at *
  -- The times at which the jobs can enter and leave the block.
  have window {i : ℕ} (hi : i ≤ as.length) := And.intro
    (h.window (j := 0) (c := c) (fun i hi => by have := way hi; omega) hi) <| And.intro
    (h.window (j := 1) (c := c) (fun i hi => by have := way hi; omega) hi)
    (h.window (j := 2) (c := 2 * f) (fun i hi => by have := way hi; omega) hi)
  have enter := window hi.le
  have leave := window (show i + 1 ≤ as.length from hi)
  rw [Nat.mul_succ, Nat.mul_succ] at leave
  have way := way hi
  rcases Nat.eq_zero_or_pos as[i] with ha | ha
  · omega
  -- These times leave only one order for the operations on `4 * i` and on `4 * i + 1`.
  have b₁ (e : M 0 i 3 = M 1 i 3) : False := by have := a₁ e; omega
  have b₂ (e : 4 * i = M 1 i 3) : S 0 i 0 + f ≤ S 1 i 3 := by have := a₂ e; omega
  have b₃ (e : 4 * i + 1 = M 0 i 3) : S 1 i 1 + f ≤ S 0 i 3 := by have := a₃ e; omega
  have b₄ (e : 4 * i = M 2 i 3) : S 0 i 0 + f ≤ S 2 i 3 := by have := a₄ e; omega
  have b₅ (e : 4 * i + 1 = M 2 i 3) : S 1 i 1 + f ≤ S 2 i 3 := by have := a₅ e; omega
  have b₆ (e : M 0 i 3 = M 2 i 3) : S 2 i 3 + as[i] ≤ S 0 i 3 := by have := a₆ e; omega
  have b₇ (e : M 1 i 3 = M 2 i 3) : S 2 i 3 + as[i] ≤ S 1 i 3 := by have := a₇ e; omega
  clear window enter leave a₁ a₂ a₃ a₄ a₅ a₆ a₇ hK hK' hb hci
  rcases m 0 with e₀ | e₀ <;> rcases m 1 with e₁ | e₁ <;> rcases m 2 with e₂ | e₂ <;>
    simp only [e₀, e₁, e₂, forall_const] at b₁ b₂ b₃ b₄ b₅ b₆ b₇ <;> omega

private theorem split_of_plan (h : Plan as b S M) :
    ∃ s : List ℕ, s.Sublist as ∧ s.sum ≤ b ∧ as.sum ≤ s.sum + b := by
  have key (i : ℕ) (hi : i ≤ as.length) :
      Split as i ((2 * (as.length * b) + b) * i) (S 0 i 0) (S 1 i 0) := by
    induction i with
    | zero => exact ⟨[], [], by simp, by simp, by simp, by simp, by simp⟩
    | succ i ih =>
      have ih := ih (Nat.le_of_succ_le hi)
      rcases h.delay hi rfl with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ih.step hi h h'
      · exact (ih.symm.step hi h h').symm
      · exact (ih.step hi h h').symm
      · exact ih.symm.step hi h h'
  obtain ⟨s, r, hs, -, he, hp, hq⟩ := key as.length le_rfl
  have hK : (shop as b).2.2.2 = (2 * (as.length * b) + b) * as.length + b := by
    simp only [shop]; ring
  have := h.done 0
  have := h.done 1
  rw [List.take_length] at hs he
  exact ⟨s, hs, by omega, by omega⟩

/-! ### From a split of the items to a schedule -/

-- The start times of the jobs in a block that starts at time `o`, and the times when they are ready
-- for the next one. Jobs 0 and 1 have waited for `x` and `y` time units before the block and for
-- `x'` and `y'` after it; job 2 is ready `z` time units after the start of this block and `z'`
-- after the start of the next one.
private def starts (o f b x x' y y' z z' a : ℕ) : Fin 3 → List ℕ
  | 0 => [o + x, o + x + f, o + x + f, o + f + x', o + (2 * f + b) + x', o + (2 * f + b) + x']
  | 1 => [o + y, o + y, o + y + f, o + f + y', o + (2 * f + b) + y', o + (2 * f + b) + y']
  | 2 => [o + z, o + z, o + z, o + f + z, o + f + z + a, o + (2 * f + b) + z']

-- The machines of the jobs in block `i`. Job 2 takes the machine of job `c` for the item.
private def machines (i c : ℕ) : Fin 3 → List ℕ
  | 0 => [4 * i, 4 * i + 1, 4 * i + 2, 4 * i, 4 * i + 3]
  | 1 => [4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 1, 4 * i + 3]
  | 2 => [4 * i, 4 * i + 1, 4 * i + 2, 4 * i + c, 4 * i + 3]

section Block

variable {o f x x' y y' z z' a c : ℕ}

private theorem machines_mem (hc : c ≤ 1) (j : Fin 3) (hk : k < 5) :
    (machines i c j).getD k 0 ∈ (block i).getD k [] := by
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  all_goals fin_cases j <;> interval_cases k <;> simp [machines, block]

private theorem block_run
    (h : c = 0 ∧ z = x ∧ x' = x + a ∧ y' = y ∨ c = 1 ∧ z = y ∧ x' = x ∧ y' = y + a)
    (hx : x' ≤ b) (hy : y' ≤ b) (j : Fin 3) (hk : k < 5) :
    (starts o f b x x' y y' z z' a j).getD k 0 + (times f b a j).getD k 0 ≤ o + (2 * f + b) + b ∧
      (starts o f b x x' y y' z z' a j).getD k 0 + (times f b a j).getD k 0 ≤
        (starts o f b x x' y y' z z' a j).getD (k + 1) 0 := by
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals
    interval_cases k <;>
      simp only [starts, times, List.getD_cons_zero, List.getD_cons_succ] <;> omega

private theorem block_apart
    (h : c = 0 ∧ z = x ∧ x' = x + a ∧ y' = y ∨ c = 1 ∧ z = y ∧ x' = x ∧ y' = y + a)
    (j j' : Fin 3) {k k' : ℕ} (hk : k < 5) (hk' : k' < 5) (hne : (j, k) ≠ (j', k'))
    (he : (machines i c j).getD k 0 = (machines i c j').getD k' 0) :
    min ((starts o f b x x' y y' z z' a j).getD k 0 + (times f b a j).getD k 0)
        ((starts o f b x x' y y' z z' a j').getD k' 0 + (times f b a j').getD k' 0) ≤
      max ((starts o f b x x' y y' z z' a j).getD k 0)
        ((starts o f b x x' y y' z z' a j').getD k' 0) := by
  -- Only seven of the fifteen operations take time.
  have busy (j : Fin 3) (k : ℕ) (hk : k < 5) : (times f b a j).getD k 0 = 0 ∨
      (j, k) ∈ ([(0, 0), (0, 3), (1, 1), (1, 3), (2, 2), (2, 3), (2, 4)] : List (Fin 3 × ℕ)) := by
    fin_cases j <;> interval_cases k <;> simp [times]
  rcases busy j k hk with h₁ | h₁
  · omega
  rcases busy j' k' hk' with h₂ | h₂
  · omega
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h₁ h₂
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [machines, starts, times, List.getD_cons_zero, List.getD_cons_succ] at he ⊢ <;>
    first | omega | exact absurd rfl hne

end Block

-- The delays of jobs 0 and 1 for the split of the items into the sublist `s` and the rest.
private theorem exists_delays {s : List ℕ} (h : s.Sublist as) : ∃ X Y : ℕ → ℕ,
    (∀ i, X i ≤ s.sum ∧ Y i + s.sum ≤ as.sum) ∧ ∀ i (hi : i < as.length),
      (X (i + 1) = X i + as[i] ∧ Y (i + 1) = Y i) ∨
        (X (i + 1) = X i ∧ Y (i + 1) = Y i + as[i]) := by
  induction h with
  | slnil => exact ⟨fun _ => 0, fun _ => 0, by simp, by simp⟩
  | cons a _ ih =>
    obtain ⟨X, Y, hb, hs⟩ := ih
    refine ⟨fun i => X (i - 1), fun | 0 => Y 0 | i + 1 => a + Y i, ?_, ?_⟩
    · rintro (_ | i) <;> [have := hb 0; have := hb i] <;> simp <;> omega
    · rintro (_ | i) hi
      · simp [Nat.add_comm]
      · simpa [Nat.add_assoc] using hs i (by simpa using hi)
  | cons_cons a _ ih =>
    obtain ⟨X, Y, hb, hs⟩ := ih
    refine ⟨fun | 0 => X 0 | i + 1 => a + X i, fun i => Y (i - 1), ?_, ?_⟩
    · rintro (_ | i) <;> [have := hb 0; have := hb i] <;> simp <;> omega
    · rintro (_ | i) hi
      · simp [Nat.add_comm]
      · simpa [Nat.add_assoc] using hs i (by simpa using hi)

private theorem exists_plan_of_split {s : List ℕ} (hs : s.Sublist as) (hb : s.sum ≤ b)
    (hb' : as.sum ≤ s.sum + b) : ∃ S M, Plan as b S M := by
  obtain ⟨X, Y, hXY, hstep⟩ := exists_delays hs
  let f := as.length * b
  let c (i : ℕ) := if X (i + 1) = X i then 1 else 0
  let Z (i : ℕ) := if X (i + 1) = X i then Y i else X i
  have choice {i : ℕ} (hi : i < as.length) :
      c i = 0 ∧ Z i = X i ∧ X (i + 1) = X i + as.getD i 0 ∧ Y (i + 1) = Y i ∨
        c i = 1 ∧ Z i = Y i ∧ X (i + 1) = X i ∧ Y (i + 1) = Y i + as.getD i 0 := by
    have := hstep i hi
    simp only [c, Z, List.getD_eq_getElem _ _ hi]
    split <;> omega
  have hx (i : ℕ) : X i ≤ b := (hXY i).1.trans hb
  have hy (i : ℕ) : Y i ≤ b := by have := hXY i; omega
  have hz (i : ℕ) : Z i ≤ b := by simp only [Z]; split; exacts [hy i, hx i]
  have hK (i : ℕ) (hi : i ≤ as.length) : (2 * f + b) * i + b ≤ (shop as b).2.2.2 :=
    Nat.add_le_add_right ((Nat.mul_le_mul_left _ hi).trans_eq (Nat.mul_comm _ as.length)) b
  refine ⟨fun j i k => (starts ((2 * f + b) * i) f b (X i) (X (i + 1)) (Y i) (Y (i + 1)) (Z i)
    (Z (i + 1)) (as.getD i 0) j).getD k 0, fun j i k => (machines i (c i) j).getD k 0,
    fun j i => ?_, fun j => ?_, fun hi j k hk => machines_mem (by have := choice hi; omega) j hk,
    fun {i} hi j k hk => ?_, fun hi j k _ hk hk' => ?_, fun hi j j' k k' hne he hk hk' => ?_⟩
  · fin_cases j <;> rfl
  · refine le_trans ?_ (hK _ le_rfl)
    fin_cases j
    exacts [Nat.add_le_add_left (hx _) _, Nat.add_le_add_left (hy _) _,
      Nat.add_le_add_left (hz _) _]
  · rw [← List.getD_eq_getElem as 0 hi]
    exact (block_run (choice hi) (hx _) (hy _) j hk).1.trans (hK (i + 1) hi)
  · rw [← List.getD_eq_getElem as 0 hi, hk']
    exact (block_run (choice hi) (hx _) (hy _) j hk).2
  · rw [← List.getD_eq_getElem as 0 hi]
    exact block_apart (choice hi) j j' hk hk' hne he

private theorem shop_feasible_iff (as : List ℕ) (b : ℕ) :
    MultipurposeFlowShopThreeJobsFeasible (shop as b) ↔
      ∃ s : List ℕ, s.Sublist as ∧ s.sum ≤ b ∧ as.sum ≤ s.sum + b := by
  constructor
  · intro h
    obtain ⟨_, _, h⟩ := exists_plan h
    exact split_of_plan h
  · rintro ⟨s, hs, hb, hb'⟩
    obtain ⟨_, _, h⟩ := exists_plan_of_split hs hb hb'
    exact h.feasible

/-! ### The reduction from PARTITION -/

open BitstringEncoding Partition Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open PolyRaw (const cons fst listFlatMap natAdd natDiv natMul pair singleton snd)

-- An item `0` in front gives the shop a stage even when there are no items.
private def ofPartition (as : List ℕ) : MultipurposeFlowShopThreeJobsInstance :=
  shop (0 :: as) (as.sum / 2)

private theorem ofPartition_correct (as : List ℕ) :
    WellFormed (ofPartition as) ∧ MultipurposeFlowShopThreeJobsFeasible (ofPartition as) ↔
      PartitionFeasible as := by
  rw [ofPartition, and_iff_right (shop_wellFormed (List.cons_ne_nil _ _) _), shop_feasible_iff]
  constructor
  · rintro ⟨s, hs, h, h'⟩
    rw [List.sum_cons, Nat.zero_add] at h'
    rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
    · exact ⟨s, hs, by omega⟩
    · rw [List.sum_cons] at h h'
      exact ⟨r, hr, by omega⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs.cons 0, by omega, by rw [List.sum_cons]; omega⟩

private theorem polyBlock : PolyRaw block := by
  have at_ (r : ℕ) : PolyRaw fun i => 4 * i + r := natAdd (natMul (const 4) PolyRaw.id) (const r)
  exact cons (singleton (at_ 0)) (cons (singleton (at_ 1)) (cons (singleton (at_ 2))
    (cons (cons (at_ 0) (singleton (at_ 1))) (singleton (singleton (at_ 3))))))

private theorem polyShop : PolyRaw fun q : List ℕ × ℕ => shop q.1 q.2 := by
  have n : PolyRaw fun q : List ℕ × ℕ => q.1.length := fst.comp PolyRaw.length
  have f : PolyRaw fun q : List ℕ × ℕ => q.1.length * q.2 := natMul n snd
  have row (j : Fin 3) : PolyRaw fun q : List ℕ × ℕ =>
      q.1.flatMap fun a => times (q.1.length * q.2) q.2 a j := by
    refine listFlatMap (f := fun (q : List ℕ × ℕ) a => times (q.1.length * q.2) q.2 a j) fst ?_
    have f' := (fst (β := ℕ)).comp f
    have b' := (fst (β := ℕ)).comp (snd (α := List ℕ) (β := ℕ))
    have z := const (α := (List ℕ × ℕ) × ℕ) 0
    fin_cases j
    · exact cons f' (cons z (cons z (cons (natAdd f' b') (singleton z))))
    · exact cons z (cons f' (cons z (cons (natAdd f' b') (singleton z))))
    · exact cons z (cons z (cons f' (cons snd (singleton f'))))
  exact pair (natMul (const 4) n) (pair (listFlatMap (f := fun _ => block)
    (fst.comp PolyRaw.rangeLength) (snd.comp polyBlock))
      (pair (cons (row 0) (cons (row 1) (singleton (row 2))))
        (natAdd (natMul n (natAdd (natMul (const 2) f) snd)) snd)))

-- The PARTITION membership machine writes the sum of the items in its first frame.
private theorem polySum : PolyRaw fun as : List ℕ => as.sum := by
  refine ⟨fun x => FrameLoop.firstFrame (reduceToSubsetSum x),
    MembershipMachine.isPolyTime_reduceToSubsetSum.comp FrameLoop.polyFirstFrame, fun as => ?_⟩
  simp [reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS]

private theorem polyOfPartition : PolyRaw ofPartition :=
  (pair (cons (const 0) PolyRaw.id) (natDiv polySum (const 2))).comp polyShop

-- A bit string that is not a list of numbers is sent to an instance without a stage.
private theorem partition_reduction :
    Cslib.Complexity.PolyManyOneRed partitionDec multipurposeFlowShopThreeJobsDec := by
  refine ⟨fun x => bitEncode ((bitDecode (α := List ℕ) x).elim (0, [], [], 0) ofPartition),
    (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
      (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat) polyOfPartition _).comp polyEncode,
    fun x => ?_⟩
  cases hx : bitDecode (α := List ℕ) x with
  | none => simp [partitionDec, hx, multipurposeFlowShopThreeJobsDec, WellFormed]
  | some as => simp [partitionDec, hx, multipurposeFlowShopThreeJobsDec, ofPartition_correct]

/-- **SAT reduces to `FMPM|n = 3|C_max`.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Brucker (2007), Chapter 10; Brucker, Jurisch and Krämer
(1997); Brucker and Knust, *Complexity results for scheduling problems*. -/
public theorem satDec_polyManyOneRed_multipurposeFlowShopThreeJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeFlowShopThreeJobsDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    partition_reduction

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobs
