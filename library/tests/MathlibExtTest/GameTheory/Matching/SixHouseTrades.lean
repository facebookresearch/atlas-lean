/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.HousingRoundGuarantees
public import MathlibExt.GameTheory.Matching.TopTradingCycles
public import MathlibExt.GameTheory.Matching.StableMechanism
public import Mathlib.Data.Fin.VecNotation

/-!
# Week 9 worked market: top trading cycles with six agents

Agents and houses `0, …, 5` are the guide's `1, …, 6`; agent `i` owns house `i`.
Best-first rankings (guide numbering): `1 : 2,1,3,4,5,6`; `2 : 1,2,3,4,5,6`; `3 : 3,1,2,4,5,6`;
`4 : 1,5,4,2,3,6`; `5 : 2,4,5,1,3,6`; `6 : 1,2,4,5,6,3`. Rounds are counted from `0` here
(the guide counts from `1`).
-/

@[expose] public section

namespace MatchingMarketsSixHouses

open MathlibExt.GameTheory.Matching
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)
open Function

/-- `rk i h` is the position of house `h` in agent `i`'s list (`0` is best). -/
def rk : Fin 6 → Fin 6 → ℕ :=
  ![![1, 0, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 5], ![1, 2, 0, 3, 4, 5],
    ![0, 3, 4, 2, 1, 5], ![3, 0, 4, 1, 2, 5], ![0, 1, 5, 2, 3, 4]]

theorem rk_injective (i : Fin 6) : Injective (rk i) := by revert i; decide

/-- The six-agent market with identity endowment. -/
def M : HousingMarket (Fin 6) (Fin 6) where
  endowment := Equiv.refl _
  pref i := rankOrder (rk i) (rk_injective i)

/-- The rank tables are the guide's lists. -/
theorem lists : (List.finRange 6).map (fun i => (List.finRange 6).map (fun h => rk i h)) =
    [[1,0,2,3,4,5],[0,1,2,3,4,5],[1,2,0,3,4,5],[0,3,4,2,1,5],[3,0,4,1,2,5],[0,1,5,2,3,4]] := by
  decide

/-- A pointer is determined by a predicate describing the remaining agents. -/
theorem topOwner_of {R : Set (Fin 6)} {P : Fin 6 → Prop} (hR : ∀ k, k ∈ R ↔ P k)
    (i j : Fin 6) (hj : P j) (h : ∀ k, P k → k ≠ j → rk i j < rk i k) : M.topOwner R i = j :=
  M.topOwner_eq i ((hR j).2 hj) fun k hk hne => h k ((hR k).1 hk) hne

theorem remaining_zero : M.ttcRemaining 0 = Set.univ := rfl

/-! ## Round 0: pointers and cycles -/

/-- Round-0 pointers: `0→1, 1→0, 2→2, 3→0, 4→1, 5→0`. -/
def f0 : Fin 6 → Fin 6 := ![1, 0, 2, 0, 1, 0]

theorem topOwner_univ : M.topOwner Set.univ = f0 := by
  funext i
  exact topOwner_of (P := fun _ => True) (fun k => by simp) i (f0 i) trivial (by revert i; decide)

theorem iter_f0 : ∀ n : ℕ, ∀ x : Fin 6, x ≠ 2 → f0^[n+1] x = 0 ∨ f0^[n+1] x = 1 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    intro x hx
    show f0^[n+1] (f0 x) = 0 ∨ f0^[n+1] (f0 x) = 1
    exact ih (f0 x) (by revert x; decide)

theorem not_periodic_f0 {x : Fin 6} (hx : x = 3 ∨ x = 4 ∨ x = 5) : x ∉ periodicPts f0 := by
  rintro ⟨n, hn, hp⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := iter_f0 m x (by rcases hx with rfl | rfl | rfl <;> decide)
  have hp' : f0^[m+1] x = x := hp
  rw [hp'] at h
  rcases hx with rfl | rfl | rfl <;> revert h <;> decide

/-- Round 0 removes the two cycles `{0,1}` and the self-cycle `{2}`. -/
theorem cycles0 : M.topCycleAgents Set.univ = {0, 1, 2} := by
  ext x
  simp only [HousingMarket.topCycleAgents, topOwner_univ, Set.mem_inter_iff, Set.mem_univ,
    true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra hne
    exact not_periodic_f0
      ((by decide : ∀ y : Fin 6, ¬(y = 0 ∨ y = 1 ∨ y = 2) → y = 3 ∨ y = 4 ∨ y = 5) x hne) hx
  · rintro (rfl | rfl | rfl)
    · exact mk_mem_periodicPts (by omega : 0 < 2) (by decide : f0^[2] 0 = 0)
    · exact mk_mem_periodicPts (by omega : 0 < 2) (by decide : f0^[2] 1 = 1)
    · exact mk_mem_periodicPts (by omega : 0 < 1) (by decide : f0^[1] 2 = 2)

theorem remaining_one : M.ttcRemaining 1 = {3, 4, 5} := by
  have h := M.ttcRemaining_succ 0
  rw [show (0 : ℕ) + 1 = 1 from rfl, remaining_zero, cycles0] at h
  rw [h]
  ext x
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide

/-- Agent `3` (the guide's agent 4) is on no round-0 cycle. -/
theorem three_not_in_first_cycles : (3 : Fin 6) ∉ M.topCycleAgents Set.univ := by
  rw [cycles0]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide

/-! ## Round 1 -/

theorem mem_one (k : Fin 6) : k ∈ M.ttcRemaining 1 ↔ (k = 3 ∨ k = 4 ∨ k = 5) := by
  rw [remaining_one]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Round-1 pointers after recomputation: `3→4, 4→3, 5→3`. -/
theorem own1_3 : M.topOwner (M.ttcRemaining 1) 3 = 4 := topOwner_of mem_one 3 4 (by decide) (by decide)
theorem own1_4 : M.topOwner (M.ttcRemaining 1) 4 = 3 := topOwner_of mem_one 4 3 (by decide) (by decide)
theorem own1_5 : M.topOwner (M.ttcRemaining 1) 5 = 3 := topOwner_of mem_one 5 3 (by decide) (by decide)

theorem iter_g1 (n : ℕ) : ∀ y : Fin 6, (y = 3 ∨ y = 4) →
    ((M.topOwner (M.ttcRemaining 1))^[n] y = 3 ∨ (M.topOwner (M.ttcRemaining 1))^[n] y = 4) := by
  induction n with
  | zero => intro y hy; exact hy
  | succ n ih =>
    intro y hy
    show (M.topOwner (M.ttcRemaining 1))^[n] (M.topOwner (M.ttcRemaining 1) y) = 3 ∨
      (M.topOwner (M.ttcRemaining 1))^[n] (M.topOwner (M.ttcRemaining 1) y) = 4
    rcases hy with rfl | rfl
    · rw [own1_3]; exact ih 4 (Or.inr rfl)
    · rw [own1_4]; exact ih 3 (Or.inl rfl)

theorem cycles1 : M.topCycleAgents (M.ttcRemaining 1) = {3, 4} := by
  ext x
  simp only [HousingMarket.topCycleAgents, Set.mem_inter_iff, mem_one, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hper⟩
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      obtain ⟨n, hn, hp⟩ := hper
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hp' : (M.topOwner (M.ttcRemaining 1))^[m] (M.topOwner (M.ttcRemaining 1) 5) = 5 := hp
      rw [own1_5] at hp'
      rcases iter_g1 m 3 (Or.inl rfl) with h | h <;> rw [hp'] at h <;> revert h <;> decide
  · rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, mk_mem_periodicPts (by omega : 0 < 2) ?_⟩
      show M.topOwner (M.ttcRemaining 1) (M.topOwner (M.ttcRemaining 1) 3) = 3
      rw [own1_3, own1_4]
    · refine ⟨Or.inr (Or.inl rfl), mk_mem_periodicPts (by omega : 0 < 2) ?_⟩
      show M.topOwner (M.ttcRemaining 1) (M.topOwner (M.ttcRemaining 1) 4) = 4
      rw [own1_4, own1_3]

theorem remaining_two : M.ttcRemaining 2 = {5} := by
  have h := M.ttcRemaining_succ 1
  rw [show (1 : ℕ) + 1 = 2 from rfl, cycles1, remaining_one] at h
  rw [h]
  ext x
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide

/-! ## Round 2 -/

theorem mem_two (k : Fin 6) : k ∈ M.ttcRemaining 2 ↔ k = 5 := by
  rw [remaining_two]; rfl

theorem own2_5 : M.topOwner (M.ttcRemaining 2) 5 = 5 := topOwner_of mem_two 5 5 rfl (by decide)

theorem cycles2 : M.topCycleAgents (M.ttcRemaining 2) = {5} := by
  ext x
  simp only [HousingMarket.topCycleAgents, Set.mem_inter_iff, mem_two, Set.mem_singleton_iff]
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl, mk_mem_periodicPts (by omega : 0 < 1) own2_5⟩

theorem remaining_three : M.ttcRemaining 3 = ∅ := by
  have h := M.ttcRemaining_succ 2
  rw [show (2 : ℕ) + 1 = 3 from rfl, cycles2, remaining_two, Set.sdiff_self] at h
  exact h

/-! ## Rounds, number of rounds, allocation -/

theorem rounds : M.ttcRounds = 3 := by
  unfold HousingMarket.ttcRounds
  apply le_antisymm (Nat.sInf_le remaining_three)
  apply le_csInf ⟨3, remaining_three⟩
  intro k hk
  rw [Set.mem_ofPred_eq] at hk
  by_contra hlt
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · rw [remaining_zero] at hk; exact Set.univ_nonempty.ne_empty hk
  · rw [remaining_one] at hk; exact (Set.insert_nonempty _ _).ne_empty hk
  · rw [remaining_two] at hk; exact (Set.singleton_nonempty _).ne_empty hk

theorem round_eq {i : Fin 6} {r : ℕ} (hin : i ∈ M.ttcRemaining r)
    (hout : i ∉ M.ttcRemaining (r + 1)) : M.ttcRound i = r := by
  have anti : Antitone M.ttcRemaining := antitone_nat_of_succ_le (fun t => by
    rw [M.ttcRemaining_succ]; exact Set.sdiff_subset)
  unfold HousingMarket.ttcRound
  apply le_antisymm (Nat.sInf_le hout)
  apply le_csInf ⟨r, hout⟩
  intro k hk
  rw [Set.mem_ofPred_eq] at hk
  by_contra hlt
  exact hk (anti (by omega : k + 1 ≤ r) hin)

/-- Exit rounds (from `0`): agents `0,1,2` in round 0, `3,4` in round 1, `5` in round 2. -/
theorem round_values :
    M.ttcRound 0 = 0 ∧ M.ttcRound 1 = 0 ∧ M.ttcRound 2 = 0 ∧
      M.ttcRound 3 = 1 ∧ M.ttcRound 4 = 1 ∧ M.ttcRound 5 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply round_eq <;>
    simp only [remaining_zero, show (0 : ℕ) + 1 = 1 from rfl, show (1 : ℕ) + 1 = 2 from rfl,
      show (2 : ℕ) + 1 = 3 from rfl, remaining_one, remaining_two, remaining_three,
      Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false] <;>
    decide

/-- The TTC allocation: guide agents `1:h2, 2:h1, 3:h3, 4:h5, 5:h4, 6:h6`. -/
theorem allocation :
    M.ttcAllocation 0 = 1 ∧ M.ttcAllocation 1 = 0 ∧ M.ttcAllocation 2 = 2 ∧
      M.ttcAllocation 3 = 4 ∧ M.ttcAllocation 4 = 3 ∧ M.ttcAllocation 5 = 5 := by
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := round_values
  have key (i : Fin 6) : M.ttcAllocation i = M.topOwner (M.ttcRemaining (M.ttcRound i)) i := by
    rw [M.ttcAllocation_apply]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [key, r0, remaining_zero, topOwner_univ]; rfl
  · rw [key, r1, remaining_zero, topOwner_univ]; rfl
  · rw [key, r2, remaining_zero, topOwner_univ]; rfl
  · rw [key, r3, own1_3]
  · rw [key, r4, own1_4]
  · rw [key, r5, own2_5]


open MathlibExt.GameTheory.Matching MathlibExt.GameTheory.Matching.HousingMarket
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)
open Function

theorem pref_lt_iff (i a b : Fin 6) : (M.pref i).lt a b ↔ rk i a < rk i b := Iff.rfl

/-! ## Exercise 9.3 -/


/-- 9.3(a) on the worked market: agents `0, 1, 2` (round-0 cycles) get their first choices. -/
theorem first_round_favorites :
    rk 0 (M.ttcAllocation 0) = 0 ∧ rk 1 (M.ttcAllocation 1) = 0 ∧ rk 2 (M.ttcAllocation 2) = 0 := by
  obtain ⟨a0, a1, a2, -⟩ := allocation
  rw [a0, a1, a2]
  decide

/-- Boundary of 9.3(a): the round-0 hypothesis is needed. Agent `3` is on no round-0 cycle and
gets its second choice, not its favorite. -/
theorem agent3_not_favorite :
    (3 : Fin 6) ∉ M.topCycleAgents (M.ttcRemaining 0) ∧ rk 3 (M.ttcAllocation 3) = 1 := by
  refine ⟨three_not_in_first_cycles, ?_⟩
  rw [allocation.2.2.2.1]
  decide

/-- **9.3(b) is false.** Agent `5` (guide agent 6) receives its fifth choice, so not one of its top
two houses. -/
theorem agent5_fifth_choice : rk 5 (M.ttcAllocation 5) = 4 ∧ ¬ rk 5 (M.ttcAllocation 5) < 2 := by
  rw [allocation.2.2.2.2.2]
  decide

/-- **9.3(c) is false.** In round `0` agent `3` points at agent `0`, who is on a cycle, yet `0`
leaves in round `0` and `3` in round `1`. -/
theorem pointer_into_cycle_leaves_later :
    M.topOwner (M.ttcRemaining 0) 3 = 0 ∧ (0 : Fin 6) ∈ M.topCycleAgents (M.ttcRemaining 0) ∧
      M.ttcRound 0 = 0 ∧ M.ttcRound 3 = 1 := by
  obtain ⟨r0, -, -, r3, -, -⟩ := round_values
  refine ⟨?_, ?_, r0, r3⟩
  · rw [remaining_zero, topOwner_univ]
    rfl
  · rw [remaining_zero, cycles0]
    simp

/-! ## Exercise 10.1 -/

/-- Rankings of the two-agent market: each agent prefers the other's house to its own. -/
def rk2 : Fin 2 → Fin 2 → ℕ := ![![1, 0], ![0, 1]]

theorem rk2_injective (i : Fin 2) : Injective (rk2 i) := by revert i; decide

/-- Two agents, agent `i` owns house `i`, and each ranks the other's house first. -/
def twoMarket : HousingMarket (Fin 2) (Fin 2) where
  endowment := Equiv.refl _
  pref i := rankOrder (rk2 i) (rk2_injective i)

instance (i : Fin 2) : DecidableRel (twoMarket.pref i).lt :=
  fun a b => inferInstanceAs (Decidable (rk2 i a < rk2 i b))

/-- The endowment allocation is individually rational: nobody prefers its own house to itself. -/
theorem endowment_ir (i : Fin 2) :
    ¬ (twoMarket.pref i).lt (twoMarket.endowment i) (twoMarket.endowment i) :=
  (twoMarket.pref i).irrefl _

/-- The grand coalition strictly blocks the endowment allocation by swapping original houses. -/
theorem swap_strictlyBlocks : twoMarket.StrictlyBlocks twoMarket.endowment Finset.univ := by
  refine ⟨Finset.univ_nonempty, Equiv.subtypeEquiv (Equiv.swap 0 1) (fun _ => by simp), ?_⟩
  rintro ⟨i, -⟩
  show (twoMarket.pref i).lt (Equiv.swap (0 : Fin 2) 1 i) i
  revert i
  decide

/-- Hence it weakly blocks too. -/
theorem swap_weaklyBlocks : twoMarket.WeaklyBlocks twoMarket.endowment Finset.univ :=
  swap_strictlyBlocks.weaklyBlocks


/-- Exercise 10.1, first part: individually rational, blocked by both agents, and by no singleton. -/
theorem two_agent_summary :
    (∀ i, ¬ (twoMarket.pref i).lt (twoMarket.endowment i) (twoMarket.endowment i)) ∧
      twoMarket.StrictlyBlocks twoMarket.endowment Finset.univ ∧
      (∀ i, ¬ twoMarket.WeaklyBlocks twoMarket.endowment {i}) ∧
      (∀ i, ¬ twoMarket.StrictlyBlocks twoMarket.endowment {i}) :=
  ⟨endowment_ir, swap_strictlyBlocks, twoMarket.not_weaklyBlocks_endowment_singleton,
    fun i h => twoMarket.not_weaklyBlocks_endowment_singleton i h.weaklyBlocks⟩

/-- Exercise 10.1, second part: the library's separating example, `(1,2,0)` in the weak core but
not the strict core, with the weak block by `{0,1}`. -/
theorem library_separation :
    finRotate 3 ∈ threeAgentMarket.weakCore \ threeAgentMarket.strictCore ∧
      threeAgentMarket.WeaklyBlocks (finRotate 3) {0, 1} :=
  ⟨rotation_mem_weakCore_diff_strictCore, pair_weaklyBlocks_rotation⟩

/-! ## Exercise 10.2 -/

/-- The coalition `{3, 5}` (guide `{4, 6}`) can only trade its original houses `3` and `5`
(guide `h4`, `h6`); house `4` (guide `h5`) is not among them. -/
theorem coalition_houses (σ : Equiv.Perm ({3, 5} : Finset (Fin 6)))
    (i : ({3, 5} : Finset (Fin 6))) :
    (M.endowment (σ i) = 3 ∨ M.endowment (σ i) = 5) ∧ M.endowment (σ i) ≠ 4 := by
  have h' : (σ i : Fin 6) ∈ ({3, 5} : Finset (Fin 6)) := (σ i).property
  rw [Finset.mem_insert, Finset.mem_singleton] at h'
  show ((σ i : Fin 6) = 3 ∨ (σ i : Fin 6) = 5) ∧ (σ i : Fin 6) ≠ 4
  rcases h' with e | e <;> rw [e] <;> decide

/-- Exercise 10.2: `{3, 5}` does not weakly (hence not strictly) block the TTC allocation. Agent
`3` holds house `4`, its second choice, and both original houses of the coalition are worse. -/
theorem coalition_no_weak_block : ¬ M.WeaklyBlocks M.ttcAllocation {3, 5} := by
  rintro ⟨-, σ, hall, -⟩
  have h := hall ⟨3, by decide⟩
  have h4 : M.ttcAllocation ((⟨3, by decide⟩ : ({3, 5} : Finset (Fin 6))) : Fin 6) = 4 :=
    allocation.2.2.2.1
  rw [h4, pref_lt_iff] at h
  rcases (coalition_houses σ ⟨3, by decide⟩).1 with e | e <;> rw [e] at h <;> revert h <;> decide

theorem coalition_no_strict_block : ¬ M.StrictlyBlocks M.ttcAllocation {3, 5} :=
  fun h => coalition_no_weak_block h.weaklyBlocks

/-! ## Exercise 10.3 -/

/-- **Exercise 10.3, from truthful preferences and strategy-proofness.** For every market `N` that
changes only agent `5`'s report (guide agent 6), agent `5` receives none of houses `0, 1, 3, 4`
(guide `h1, h2, h4, h5`): those are exactly the houses it truly prefers to its truthful house `5`.
Strategy-proofness alone leaves houses `5` and `2` possible. -/
theorem agent5_no_better_house (N : HousingMarket (Fin 6) (Fin 6))
    (hE : N.endowment = M.endowment) (hP : ∀ x, x ≠ 5 → N.pref x = M.pref x) :
    N.ttcAllocation 5 = 5 ∨ N.ttcAllocation 5 = 2 := by
  have hsp := ttcAllocation_strategyproof M N 5 hE hP
  rw [allocation.2.2.2.2.2, pref_lt_iff] at hsp
  revert hsp
  generalize N.ttcAllocation 5 = h
  revert h
  decide

/-- The same houses stated one by one. -/
theorem agent5_not_h1_h2_h4_h5 (N : HousingMarket (Fin 6) (Fin 6))
    (hE : N.endowment = M.endowment) (hP : ∀ x, x ≠ 5 → N.pref x = M.pref x) :
    N.ttcAllocation 5 ≠ 0 ∧ N.ttcAllocation 5 ≠ 1 ∧ N.ttcAllocation 5 ≠ 3 ∧
      N.ttcAllocation 5 ≠ 4 := by
  rcases agent5_no_better_house N hE hP with e | e <;> rw [e] <;> decide

/-- A separate argument rules out house `2` too: agent `2` ranks its own house first under every
report of agent `5`, so it is a self-cycle in round `0` and trades with itself. -/
theorem agent5_not_h3 (N : HousingMarket (Fin 6) (Fin 6))
    (hE : N.endowment = M.endowment) (hP : ∀ x, x ≠ 5 → N.pref x = M.pref x) :
    N.ttcAllocation 5 ≠ 2 := by
  have hown : N.topOwner Set.univ 2 = 2 := by
    rw [topOwner_congr M N hE ⟨0, Set.mem_univ 0⟩ (hP 2 (by decide)), topOwner_univ]
    rfl
  have hcyc : (2 : Fin 6) ∈ N.topCycleAgents (N.ttcRemaining 0) := by
    refine (N.mem_topCycleAgents_iff').mpr ⟨Set.mem_univ 2, ?_⟩
    exact mk_mem_periodicPts (by omega : 0 < 1)
      (show (N.topOwner (N.ttcRemaining 0))^[1] 2 = 2 from hown)
  have htrade2 : N.ttcTrade 2 = 2 := by
    rw [N.ttcTrade_eq_of_mem_topCycleAgents hcyc]
    exact hown
  have hal : N.ttcAllocation 5 = N.ttcTrade 5 := by
    rw [N.ttcAllocation_apply]
    show N.endowment (N.ttcTrade 5) = _
    rw [hE]
    rfl
  intro h
  rw [hal, ← htrade2] at h
  exact absurd (N.ttcTrade_bijective.1 h) (by decide)

/-- Combining both: under every report agent `5` receives house `5` (guide `h6`). -/
theorem agent5_always_h6 (N : HousingMarket (Fin 6) (Fin 6))
    (hE : N.endowment = M.endowment) (hP : ∀ x, x ≠ 5 → N.pref x = M.pref x) :
    N.ttcAllocation 5 = 5 :=
  (agent5_no_better_house N hE hP).resolve_right (agent5_not_h3 N hE hP)

end MatchingMarketsSixHouses
