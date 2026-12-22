/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Games.LockSharingDeadlockAvoidance
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for deadlock avoidance control: the dining philosophers

The dining philosophers of Gimbert, Mascle, Muscholl and Walukiewicz (arXiv:2204.12409v6,
Example 2.1 and Figure 1) as a lock-sharing system with `n` philosophers and `n` forks, the locks.
Philosopher `p` sits between its left fork `p` and its right fork `p + 1` (modulo `n`). It thinks,
on an uncontrollable loop; it becomes hungry, uncontrollably; it chooses, controllably, which fork
to take first; it takes the two forks in that order, eats, releases the left fork and then the
right one, and thinks again. Every action except the choice of the first fork is uncontrollable.

With two philosophers:
* the control strategy in which each philosopher takes its lower-numbered fork first is winning, so
  the deadlock avoidance control problem of the system holds;
* the control strategy in which each philosopher takes its left fork first is not winning: after
  both become hungry and take their left forks, each needs the fork the other one owns, the run of
  the source's discussion after Example 2.1.
-/

namespace CSLibExtTest.Computability.Games.LockSharingDeadlockAvoidance

open Cslib.Games.LockSharing Cslib.LockSharingDeadlockAvoidanceWanted

/-! ## The dining philosophers -/

-- The states of a philosopher: thinking, hungry, having chosen to take the left or the right fork
-- first, owning that first fork, eating, and owning the right fork only after releasing the left.
private inductive Phil
  | thinking | hungry | wantL | hasL | wantR | hasR | eating | leaving
  deriving DecidableEq

-- The actions: thinking, becoming hungry, choosing the left or the right fork first, and taking
-- or releasing the left or the right fork.
private inductive Move
  | think | hunger | left | right | acqL | acqR | relL | relR
  deriving DecidableEq

private instance : Fintype Phil where
  elems := {.thinking, .hungry, .wantL, .hasL, .wantR, .hasR, .eating, .leaving}
  complete s := by cases s <;> simp

private instance : Fintype Move where
  elems := {.think, .hunger, .left, .right, .acqL, .acqR, .relL, .relR}
  complete a := by cases a <;> simp

variable {n : ℕ} [NeZero n]

-- The transitions of philosopher `p`, whose left fork is `p` and right fork `p + 1`.
private def transition (p : Fin n) : Phil → Move → Option (LockOp (Fin n) × Phil)
  | .thinking, .think => some (.nop, .thinking)
  | .thinking, .hunger => some (.nop, .hungry)
  | .hungry, .left => some (.nop, .wantL)
  | .hungry, .right => some (.nop, .wantR)
  | .wantL, .acqL => some (.acq p, .hasL)
  | .hasL, .acqR => some (.acq (p + 1), .eating)
  | .wantR, .acqR => some (.acq (p + 1), .hasR)
  | .hasR, .acqL => some (.acq p, .eating)
  | .eating, .relL => some (.rel p, .leaving)
  | .leaving, .relR => some (.rel (p + 1), .thinking)
  | _, _ => none

-- Philosopher `p` as a process, using its two forks.
private def philosopher (p : Fin n) : Process Phil Move (Fin n) where
  uses := {p, p + 1}
  delta := transition p
  init := .thinking
  delta_mem := by
    intro s a op s' h t ht
    cases s <;> cases a <;>
      simp only [transition, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, -⟩ := h <;> simp_all [LockOp.lock?]

-- The dining philosophers: only the choice of the first fork is controllable.
private abbrev dining (n : ℕ) [NeZero n] :
    LockSharingSystem (Fin n) (Fin n) (fun _ => Phil) (fun _ => Move) where
  proc := philosopher
  control := fun _ a => a = .left ∨ a = .right
  locks_cover := fun t => ⟨t, Set.mem_insert _ _⟩

-- The control strategy in which philosopher `p`, once hungry, takes first the fork that `first p`
-- names (`.left` or `.right`); it allows every other possible action.
private def firstFork (first : Fin n → Move) : ControlStrategy (dining n) := fun p =>
  { act := fun x => {a | PossibleAfter (philosopher p) x.1 a ∧
      (a = .left ∨ a = .right → a = first p)}
    mem_possible := fun _ _ h => h.1
    uncont_mem := fun _ _ hc hpos => ⟨hpos, fun h => absurd h hc⟩ }

private theorem mem_act {first : Fin n → Move} {p : Fin n}
    {x : Σ c : LocalConfig ((dining n).proc p), LocalRun ((dining n).proc p) c} {a : Move} :
    a ∈ (firstFork first p).act x ↔
      PossibleAfter (philosopher p) x.1 a ∧ (a = .left ∨ a = .right → a = first p) :=
  Iff.rfl

-- Each philosopher takes its lower-numbered fork first.
private def lowerFirst (p : Fin n) : Move := if p < p + 1 then .left else .right

/-! ## Owned forks -/

-- The forks a philosopher owns in each state.
private def heldOf (p : Fin n) : Phil → Set (Fin n)
  | .hasL => {p}
  | .hasR => {p + 1}
  | .eating => {p, p + 1}
  | .leaving => {p + 1}
  | _ => ∅

private theorem heldOf_subset (p : Fin n) (s : Phil) : heldOf p s ⊆ {p, p + 1} := by
  cases s <;> simp [heldOf, Set.subset_def]

-- The local configuration of philosopher `p` in the state `s`, owning the forks of `s`.
private def cfg (p : Fin n) (s : Phil) : LocalConfig (philosopher p) :=
  ⟨s, heldOf p s, heldOf_subset p s⟩

-- When a philosopher owns the forks of its state, each transition is a local step to the
-- configuration that owns the forks of the next state, provided the two forks differ.
private theorem localStep_cfg {p : Fin n} (hn : p ≠ p + 1) {c : LocalConfig (philosopher p)}
    (hc : c.held = heldOf p c.state) {a : Move} {op : LockOp (Fin n)} {s' : Phil}
    (h : transition p c.state a = some (op, s')) : LocalStep (philosopher p) c (cfg p s') a op := by
  refine ⟨s', h, rfl, ?_⟩
  rcases c with ⟨s, B, hB⟩
  simp only at hc h ⊢
  subst hc
  cases s <;> cases a <;>
    simp only [transition, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h
  case thinking.think => rfl
  case thinking.hunger => rfl
  case hungry.left => rfl
  case hungry.right => rfl
  case wantL.acqL =>
    exact ⟨Set.mem_insert _ _, Set.notMem_empty _, (insert_empty_eq p).symm⟩
  case hasL.acqR =>
    exact ⟨Set.mem_insert_of_mem _ rfl, fun h => hn h.symm, Set.pair_comm _ _⟩
  case wantR.acqR =>
    exact ⟨Set.mem_insert_of_mem _ rfl, Set.notMem_empty _, (insert_empty_eq (p + 1)).symm⟩
  case hasR.acqL => exact ⟨Set.mem_insert _ _, hn, rfl⟩
  case eating.relL =>
    refine ⟨Set.mem_insert _ _, Set.mem_insert _ _, ?_⟩
    ext x
    simp only [cfg, heldOf, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_insert_iff]
    constructor
    · rintro rfl
      exact ⟨Or.inr rfl, fun h => hn h.symm⟩
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
  case leaving.relR =>
    refine ⟨Set.mem_insert_of_mem _ rfl, rfl, ?_⟩
    simp [cfg, heldOf]

/-! ## The invariant of a strategy -/

-- A philosopher owns the forks of its state, and is on the branch of a first fork only if its
-- strategy chose that fork.
private def LocalInv (first : Fin n → Move) (p : Fin n) (c : LocalConfig (philosopher p)) :
    Prop :=
  c.held = heldOf p c.state ∧ (c.state = .wantL ∨ c.state = .hasL → first p = .left) ∧
    (c.state = .wantR ∨ c.state = .hasR → first p = .right)

-- A step whose action the strategy allows keeps the invariant.
private theorem LocalInv.step {first : Fin n → Move} {p : Fin n} (hn : p ≠ p + 1)
    {c c' : LocalConfig (philosopher p)} {a : Move} {op : LockOp (Fin n)}
    (hc : LocalInv first p c) (h : LocalStep (philosopher p) c c' a op)
    (hchoice : a = .left ∨ a = .right → a = first p) : LocalInv first p c' := by
  obtain ⟨hheld, hL, hR⟩ := hc
  obtain ⟨s', hδ, hs, hlock⟩ := h
  rcases c with ⟨s, B, hB⟩
  rcases c' with ⟨s'', B', hB'⟩
  simp only at hheld hL hR hδ hs hlock
  subst hs hheld
  unfold LocalInv
  simp only
  change transition p s a = some (op, _) at hδ
  cases s <;> cases a <;>
    simp only [transition, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hδ <;>
    obtain ⟨rfl, rfl⟩ := hδ <;> simp only at hlock
  case thinking.think => exact ⟨hlock, by simp, by simp⟩
  case thinking.hunger => exact ⟨hlock, by simp, by simp⟩
  case hungry.left => exact ⟨hlock, fun _ => (hchoice (Or.inl rfl)).symm, by simp⟩
  case hungry.right => exact ⟨hlock, by simp, fun _ => (hchoice (Or.inr rfl)).symm⟩
  case wantL.acqL => exact ⟨by rw [hlock.2.2]; simp [heldOf], fun _ => hL (Or.inl rfl), by simp⟩
  case hasL.acqR => exact ⟨by rw [hlock.2.2]; exact Set.pair_comm _ _, by simp, by simp⟩
  case wantR.acqR => exact ⟨by rw [hlock.2.2]; simp [heldOf], by simp, fun _ => hR (Or.inl rfl)⟩
  case hasR.acqL => exact ⟨hlock.2.2, by simp, by simp⟩
  case eating.relL =>
    refine ⟨?_, by simp, by simp⟩
    rw [hlock.2.2]
    ext x
    simp only [heldOf, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_insert_iff]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · rintro rfl
      exact ⟨Or.inr rfl, fun h => hn h.symm⟩
  case leaving.relR => exact ⟨by rw [hlock.2.2]; simp [heldOf], by simp, by simp⟩

-- Every philosopher satisfies the local invariant.
private def Inv (first : Fin n → Move) (G : GlobalConfig (dining n)) : Prop :=
  ∀ p, LocalInv first p (G.configs p)

-- Every configuration that a run respecting the strategy reaches satisfies the invariant.
private theorem inv_of_respects {first : Fin n → Move} (hn : ∀ p : Fin n, p ≠ p + 1)
    {G : GlobalConfig (dining n)} {r : GlobalRun (dining n) G}
    (h : Respects (dining n) (firstFork first) G r) : Inv first G := by
  induction h with
  | nil =>
    intro p
    refine ⟨rfl, ?_, ?_⟩ <;> simp [initGlobalConfig, initLocalConfig, philosopher]
  | @cons G G' r hr p a op hstep hmem ih =>
    intro q
    by_cases hq : q = p
    · subst hq
      exact (ih q).step (hn q) hstep.1 (mem_act.1 hmem).2
    · rw [hstep.2 q hq]
      exact ih q

/-! ## Moves that avoid a deadlock -/

-- A step of one philosopher that the strategy allows, to a configuration whose forks no other
-- philosopher owns, shows that the run does not lead to a deadlock.
private theorem not_leadsToDeadlock_of_step {first : Fin n → Move}
    {G : GlobalConfig (dining n)} {r : GlobalRun (dining n) G} {p : Fin n} {a : Move}
    {op : LockOp (Fin n)} {c : LocalConfig ((dining n).proc p)}
    (hstep : LocalStep ((dining n).proc p) (G.configs p) c a op)
    (hdisj : ∀ q, q ≠ p → Disjoint c.held (G.configs q).held)
    (hchoice : a = .left ∨ a = .right → a = first p) :
    ¬ LeadsToDeadlock (dining n) (firstFork first) r := by
  intro h
  refine h ⟨p, a, op,
    { configs := Function.update G.configs p c
      disjoint := fun q₁ q₂ hne => ?_ }, ⟨?_, fun q hq => ?_⟩, mem_act.2 ⟨⟨op, c, hstep⟩, hchoice⟩⟩
  · by_cases h₁ : q₁ = p
    · subst h₁
      rw [Function.update_self, Function.update_of_ne (Ne.symm hne)]
      exact hdisj q₂ (Ne.symm hne)
    · by_cases h₂ : q₂ = p
      · subst h₂
        rw [Function.update_self, Function.update_of_ne h₁]
        exact (hdisj q₁ h₁).symm
      · rw [Function.update_of_ne h₁, Function.update_of_ne h₂]
        exact G.disjoint q₁ q₂ hne
  · simpa using hstep
  · simp [Function.update_of_ne hq]

-- A philosopher that is thinking, hungry, eating or leaving can always move.
private theorem not_leadsToDeadlock_of_busy {first : Fin n → Move} (hn : ∀ p : Fin n, p ≠ p + 1)
    {G : GlobalConfig (dining n)} (hG : Inv first G) (r : GlobalRun (dining n) G) (p : Fin n)
    (hfirst : first p = .left ∨ first p = .right)
    (hs : (G.configs p).state = .thinking ∨ (G.configs p).state = .hungry ∨
      (G.configs p).state = .eating ∨ (G.configs p).state = .leaving) :
    ¬ LeadsToDeadlock (dining n) (firstFork first) r := by
  obtain ⟨hheld, -, -⟩ := hG p
  have mono : ∀ s', heldOf p s' ⊆ (G.configs p).held →
      ∀ q, q ≠ p → Disjoint (cfg p s').held (G.configs q).held := fun s' hsub q hq =>
    (G.disjoint p q (Ne.symm hq)).mono_left hsub
  rcases hs with hs | hs | hs | hs
  · refine not_leadsToDeadlock_of_step (a := .think) (op := .nop) (localStep_cfg (hn p) hheld ?_)
      (mono .thinking ?_) (by simp)
    · rw [hs]; rfl
    · simp [heldOf]
  · rcases hfirst with hf | hf
    · refine not_leadsToDeadlock_of_step (a := .left) (op := .nop)
        (localStep_cfg (hn p) hheld ?_)
        (mono .wantL ?_) (fun _ => hf.symm)
      · rw [hs]; rfl
      · simp [heldOf]
    · refine not_leadsToDeadlock_of_step (a := .right) (op := .nop)
        (localStep_cfg (hn p) hheld ?_)
        (mono .wantR ?_) (fun _ => hf.symm)
      · rw [hs]; rfl
      · simp [heldOf]
  · refine not_leadsToDeadlock_of_step (a := .relL) (op := .rel p)
      (localStep_cfg (hn p) hheld ?_)
      (mono .leaving ?_) (by simp)
    · rw [hs]; rfl
    · rw [hheld, hs]
      simp [heldOf]
  · refine not_leadsToDeadlock_of_step (a := .relR) (op := .rel (p + 1))
      (localStep_cfg (hn p) hheld ?_)
      (mono .thinking ?_) (by simp)
    · rw [hs]; rfl
    · simp [heldOf]

/-! ## Two philosophers -/

private theorem two_ne : ∀ p : Fin 2, p ≠ p + 1 := by decide

private theorem eq_one_of_ne_zero : ∀ q : Fin 2, q ≠ 0 → q = 1 := by decide

private theorem eq_zero_of_ne_one : ∀ q : Fin 2, q ≠ 1 → q = 0 := by decide

-- With two philosophers, taking the lower-numbered fork first never deadlocks.
private theorem lowerFirst_winning : Winning (dining 2) (firstFork lowerFirst) := by
  intro G r hr
  have hG := inv_of_respects two_ne hr
  have hf : ∀ p : Fin 2, lowerFirst p = .left ∨ lowerFirst p = .right := by decide
  have e0 : lowerFirst (0 : Fin 2) = .left := by decide
  have e1 : lowerFirst (1 : Fin 2) = .right := by decide
  obtain ⟨h0, hL0, hR0⟩ := hG 0
  obtain ⟨h1, hL1, hR1⟩ := hG 1
  rw [e0] at hR0
  rw [e1] at hL1
  by_cases b0 : (G.configs 0).state = .thinking ∨ (G.configs 0).state = .hungry ∨
      (G.configs 0).state = .eating ∨ (G.configs 0).state = .leaving
  · exact not_leadsToDeadlock_of_busy two_ne hG r 0 (hf 0) b0
  by_cases b1 : (G.configs 1).state = .thinking ∨ (G.configs 1).state = .hungry ∨
      (G.configs 1).state = .eating ∨ (G.configs 1).state = .leaving
  · exact not_leadsToDeadlock_of_busy two_ne hG r 1 (hf 1) b1
  -- philosopher 0 is on its left branch and philosopher 1 on its right branch
  have s0 : (G.configs 0).state = .wantL ∨ (G.configs 0).state = .hasL := by
    rcases hs : (G.configs 0).state <;> simp_all
  have s1 : (G.configs 1).state = .wantR ∨ (G.configs 1).state = .hasR := by
    rcases hs : (G.configs 1).state <;> simp_all
  rcases s0 with s0 | s0 <;> rcases s1 with s1 | s1
  · -- philosopher 0 takes fork `0`, which philosopher 1 does not own
    refine not_leadsToDeadlock_of_step (p := 0) (a := .acqL) (op := .acq 0)
      (localStep_cfg (two_ne 0) h0 (by rw [s0]; rfl)) ?_ (by simp)
    intro q hq
    obtain rfl := eq_one_of_ne_zero q hq
    rw [h1, s1]
    simp [cfg, heldOf]
  · -- philosopher 1 owns fork `0` and takes fork `1`, which philosopher 0 does not own
    refine not_leadsToDeadlock_of_step (p := 1) (a := .acqL) (op := .acq 1)
      (localStep_cfg (two_ne 1) h1 (by rw [s1]; rfl)) ?_ (by simp)
    intro q hq
    obtain rfl := eq_zero_of_ne_one q hq
    rw [h0, s0]
    simp [cfg, heldOf]
  · -- philosopher 0 owns fork `0` and takes fork `1`, which philosopher 1 does not own
    refine not_leadsToDeadlock_of_step (p := 0) (a := .acqR) (op := .acq (0 + 1))
      (localStep_cfg (two_ne 0) h0 (by rw [s0]; rfl)) ?_ (by simp)
    intro q hq
    obtain rfl := eq_one_of_ne_zero q hq
    rw [h1, s1]
    simp [cfg, heldOf]
  · -- both would own fork `0`
    exfalso
    have hd := G.disjoint 0 1 (by decide)
    rw [h0, h1, s0, s1] at hd
    exact Set.disjoint_left.1 hd (show (0 : Fin 2) ∈ heldOf 0 .hasL from rfl)
      (show (0 : Fin 2) ∈ heldOf 1 .hasR from rfl)

-- So the deadlock avoidance control problem of two dining philosophers holds.
example : (deadlockAvoidanceControl (dining 2) inferInstance inferInstance
    (fun _ => inferInstance) (fun _ => inferInstance)).1 :=
  (deadlockAvoidanceControl (dining 2) _ _ _ _).2.2 ⟨_, lowerFirst_winning⟩

/-! ## Taking the left fork first deadlocks -/

-- The global configuration in which philosopher `p` is in the state `s p` and owns its forks.
private def global (s : Fin 2 → Phil)
    (h : Disjoint (heldOf (0 : Fin 2) (s 0)) (heldOf 1 (s 1))) : GlobalConfig (dining 2) where
  configs p := cfg p (s p)
  disjoint p q hpq := by
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · exact h
    · exact h.symm
    · exact absurd rfl hpq

private def C₁ : GlobalConfig (dining 2) := global ![.hungry, .thinking] (by simp [heldOf])
private def C₂ : GlobalConfig (dining 2) := global ![.hungry, .hungry] (by simp [heldOf])
private def C₃ : GlobalConfig (dining 2) := global ![.wantL, .hungry] (by simp [heldOf])
private def C₄ : GlobalConfig (dining 2) := global ![.wantL, .wantL] (by simp [heldOf])
private def C₅ : GlobalConfig (dining 2) := global ![.hasL, .wantL] (by simp [heldOf])
private def C₆ : GlobalConfig (dining 2) := global ![.hasL, .hasL] (by simp [heldOf])

-- A global step of philosopher `p` between configurations that differ only at `p`.
private theorem globalStep {G G' : GlobalConfig (dining 2)} {p : Fin 2} {a : Move}
    {op : LockOp (Fin 2)} (hc : (G.configs p).held = heldOf p (G.configs p).state)
    (hδ : transition p (G.configs p).state a = some (op, (G'.configs p).state))
    (hG' : G'.configs p = cfg p (G'.configs p).state)
    (hother : ∀ q, q ≠ p → G'.configs q = G.configs q) : GlobalStep (dining 2) G G' p a op := by
  refine ⟨?_, hother⟩
  rw [hG']
  exact localStep_cfg (two_ne p) hc hδ

-- The configurations of the two philosophers other than `p` agree.
private theorem other {G G' : GlobalConfig (dining 2)} {p : Fin 2}
    (h : G'.configs (p + 1) = G.configs (p + 1)) : ∀ q, q ≠ p → G'.configs q = G.configs q := by
  intro q hq
  fin_cases p <;> fin_cases q
  all_goals first | exact absurd rfl hq | exact h

private theorem step₁ : GlobalStep (dining 2) (initGlobalConfig _) C₁ 0 .hunger .nop :=
  globalStep rfl rfl rfl (other rfl)
private theorem step₂ : GlobalStep (dining 2) C₁ C₂ 1 .hunger .nop :=
  globalStep rfl rfl rfl (other rfl)
private theorem step₃ : GlobalStep (dining 2) C₂ C₃ 0 .left .nop :=
  globalStep rfl rfl rfl (other rfl)
private theorem step₄ : GlobalStep (dining 2) C₃ C₄ 1 .left .nop :=
  globalStep rfl rfl rfl (other rfl)
private theorem step₅ : GlobalStep (dining 2) C₄ C₅ 0 .acqL (.acq 0) :=
  globalStep rfl rfl rfl (other rfl)
private theorem step₆ : GlobalStep (dining 2) C₅ C₆ 1 .acqL (.acq 1) :=
  globalStep rfl rfl rfl (other rfl)

-- Both philosophers become hungry, choose their left fork and take it.
private def leftRun : GlobalRun (dining 2) C₆ :=
  .cons (.cons (.cons (.cons (.cons (.cons .nil 0 .hunger .nop step₁) 1 .hunger .nop step₂)
    0 .left .nop step₃) 1 .left .nop step₄) 0 .acqL (.acq 0) step₅) 1 .acqL (.acq 1) step₆

-- The run respects the strategy in which each philosopher takes its left fork first,
private theorem leftRun_respects : Respects (dining 2) (firstFork fun _ => .left) C₆ leftRun :=
  .cons (.cons (.cons (.cons (.cons (.cons .nil
    (mem_act.2 ⟨⟨_, _, step₁.1⟩, by simp⟩))
    (mem_act.2 ⟨⟨_, _, step₂.1⟩, by simp⟩))
    (mem_act.2 ⟨⟨_, _, step₃.1⟩, fun _ => rfl⟩))
    (mem_act.2 ⟨⟨_, _, step₄.1⟩, fun _ => rfl⟩))
    (mem_act.2 ⟨⟨_, _, step₅.1⟩, by simp⟩))
    (mem_act.2 ⟨⟨_, _, step₆.1⟩, by simp⟩)

-- and leads to a deadlock: each philosopher needs the fork the other one owns.
private theorem leftRun_deadlock :
    LeadsToDeadlock (dining 2) (firstFork fun _ => .left) leftRun := by
  rintro ⟨p, a, op, G', ⟨⟨s', hδ, -, hlock⟩, hother⟩, -⟩
  have hs : (C₆.configs p).state = .hasL := by fin_cases p <;> rfl
  have hheld : (C₆.configs (p + 1)).held = {p + 1} := by fin_cases p <;> rfl
  change transition p (C₆.configs p).state a = some (op, s') at hδ
  rw [hs] at hδ
  cases a <;> simp only [transition, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hδ
  obtain ⟨rfl, -⟩ := hδ
  obtain ⟨-, -, hnew⟩ := hlock
  have hd := G'.disjoint p (p + 1) (two_ne p)
  rw [hother (p + 1) (two_ne p).symm, hheld, hnew] at hd
  exact Set.disjoint_left.1 hd (Set.mem_insert _ _) rfl

-- So taking the left fork first is not a winning strategy.
example : ¬ Winning (dining 2) (firstFork fun _ => .left) :=
  fun h => h C₆ leftRun leftRun_respects leftRun_deadlock

end CSLibExtTest.Computability.Games.LockSharingDeadlockAvoidance
