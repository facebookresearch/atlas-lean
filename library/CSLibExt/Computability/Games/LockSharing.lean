/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Lock-sharing systems
-/
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Basic.Finite.Defs

@[expose] public section

namespace Cslib.Games.LockSharing

/-!
# Lock-sharing systems

A lock-sharing system is a parallel composition of processes that never
communicate but acquire and release locks from a shared pool.

A process (`Process`) is an automaton with states, actions, a set of locks,
a partial transition function to operation-state pairs, and an initial state.
Local configurations (`LocalConfig`) pair a state with the set of locks owned;
local steps (`LocalStep`) follow the transition function with the lock-update
rules, blocking on acquiring an owned lock or releasing an unowned one; local
runs (`LocalRun`) are finite step sequences from the initial configuration.

A lock-sharing system (`LockSharingSystem`) is a family of processes whose
states and actions are distinguished by the process index, a partition of all
actions into controllable and uncontrollable ones, and a shared lock pool
covered by the processes' lock sets. Global configurations (`GlobalConfig`)
combine one local configuration per process with pairwise disjoint owned-lock
sets; global steps (`GlobalStep`) advance one process; global runs
(`GlobalRun`) are finite step sequences from the initial configuration.

A local strategy (`LocalStrategy`) maps each local run to a set of actions
possible after it, containing every possible uncontrollable action; a control
strategy (`ControlStrategy`) is one local strategy per process. A global run
respects (`Respects`) a control strategy when each step's action was allowed
by the acting process's strategy from its local run at that point
(`GlobalRun.toLocal`). A run leads to a deadlock (`LeadsToDeadlock`) when no
enabled next action is permitted; if the run so far respects the strategy,
this holds exactly when the run cannot be prolonged to a longer respecting run.
A strategy is winning (`Winning`) when no run respecting it leads to a
deadlock.

Source: H. Gimbert, C. Mascle, A. Muscholl and I. Walukiewicz, "Distributed
controller synthesis for deadlock avoidance", *Logical Methods in Computer
Science* 21(3), paper 24, 2025, doi:10.46298/lmcs-21(3:24)2025; the
Preliminaries section of arXiv:2204.12409v6.
-/

/-- **Lock operations.** Lock operations over a lock type `T`: acquiring a lock, releasing a
lock, or doing nothing. For a process using locks `T_p`, only operations mentioning locks in
`T_p` may occur in transitions (see `Process.delta_mem`). -/
inductive LockOp (T : Type) : Type where
  /-- Acquire the lock `t`. -/
  | acq : T → LockOp T
  /-- Release the lock `t`. -/
  | rel : T → LockOp T
  /-- Perform no lock operation. -/
  | nop : LockOp T

/-- **The lock of an operation.** The lock mentioned by an operation, if any. -/
def LockOp.lock? {T : Type} : LockOp T → Option T
  | .acq t => some t
  | .rel t => some t
  | .nop => none

/-- **Processes.** A process is an automaton with states `S`, actions `Act`, a set `uses` of
locks it may use, a partial transition function `delta` from state-action pairs to
operation-state pairs, and an initial state `init`. Transitions mention only the process's own
locks. -/
structure Process (S Act T : Type) where
  /-- The locks the process may acquire and release. -/
  uses : Set T
  /-- The partial transition function: `delta s a = some (op, s')` when action
  `a` in state `s` performs `op` and moves to `s'`, and `none` when `a` is
  impossible in `s`. -/
  delta : S → Act → Option (LockOp T × S)
  /-- The initial state. -/
  init : S
  /-- Transitions mention only the process's own locks. -/
  delta_mem : ∀ (s : S) (a : Act) (op : LockOp T) (s' : S),
    delta s a = some (op, s') → ∀ (t : T), op.lock? = some t → t ∈ uses

/-- **Local configurations.** A local configuration of a process is a state and the set of locks
the process owns, which is a subset of the locks it uses (`held ⊆ A.uses`). -/
structure LocalConfig {S Act T : Type} (A : Process S Act T) where
  /-- The current state. -/
  state : S
  /-- The locks the process currently owns. -/
  held : Set T
  /-- Owned locks are among the process's locks. -/
  held_subset : held ⊆ A.uses

/-- **Initial local configurations.** The initial local configuration of a process is its
initial state with no locks. -/
def initLocalConfig {S Act T : Type} (A : Process S Act T) : LocalConfig A where
  state := A.init
  held := ∅
  held_subset := Set.empty_subset _

/-- **Local steps.** A local step `(s, B) →[(a, op)] (s', B')`: the transition function maps
`(s, a)` to `(op, s')`, and the owned locks update according to `op`: unchanged for `nop`,
gaining `t` for `acq t` (which requires `t ∉ B`), and losing `t` for `rel t` (which requires
`t ∈ B`). A process that tries to acquire a lock it owns, or to release one it does not own, has
no step: it blocks. -/
def LocalStep {S Act T : Type} (A : Process S Act T)
    (c c' : LocalConfig A) (a : Act) (op : LockOp T) : Prop :=
  ∃ s' : S, A.delta c.state a = some (op, s') ∧ c'.state = s' ∧
    match op with
    | .nop => c'.held = c.held
    | .acq t => t ∈ A.uses ∧ t ∉ c.held ∧ c'.held = insert t c.held
    | .rel t => t ∈ A.uses ∧ t ∈ c.held ∧ c'.held = c.held \ {t}

/-- **Local runs.** Finite local runs are finite sequences of local steps from the initial local
configuration. -/
inductive LocalRun {S Act T : Type} (A : Process S Act T) :
    LocalConfig A → Type where
  /-- The empty run at the initial configuration. -/
  | nil : LocalRun A (initLocalConfig A)
  /-- Extend a run by one local step. -/
  | cons : ∀ {c c' : LocalConfig A}, LocalRun A c → (a : Act) →
      (op : LockOp T) → LocalStep A c c' a op → LocalRun A c'

/-- **Possible actions.** An action is possible at a local configuration when some lock
operation and some local step with that action leave it. -/
def PossibleAfter {S Act T : Type} (A : Process S Act T)
    (c : LocalConfig A) (a : Act) : Prop :=
  ∃ (op : LockOp T) (c' : LocalConfig A), LocalStep A c c' a op

/-- **Lock-sharing systems.** A lock-sharing system is a family of processes whose states and
actions are distinguished by the process index (process `p` has states `S p` and actions
`Act p`; two processes may have the same underlying types, and it is the occurrences tagged by
the index that are disjoint), a partition of all actions into controllable actions (`control`)
and uncontrollable ones (its complement), and a shared pool `T` of locks, which processes may
share: every lock is used by some process, so `T` is the union of the processes' lock sets. -/
structure LockSharingSystem (P T : Type) (S Act : P → Type) where
  /-- The process of each index. -/
  proc : (p : P) → Process (S p) (Act p) T
  /-- The controllable actions; the uncontrollable (environment) actions are
  those with `¬ control p a`. -/
  control : (p : P) → Act p → Prop
  /-- Every lock is used by some process. -/
  locks_cover : ∀ t : T, ∃ p : P, t ∈ (proc p).uses

/-- **Global configurations.** A global configuration is a local configuration per process, with
pairwise disjoint owned-lock sets, so each lock is held by at most one process. -/
structure GlobalConfig {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act) where
  /-- The local configuration of each process. -/
  configs : (p : P) → LocalConfig (Sys.proc p)
  /-- Owned-lock sets are pairwise disjoint. -/
  disjoint : ∀ (p q : P), p ≠ q → Disjoint (configs p).held (configs q).held

/-- **Initial global configurations.** In the initial global configuration every process is in
its initial local configuration. The owned-lock sets are all empty, hence disjoint. -/
def initGlobalConfig {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act) : GlobalConfig Sys where
  configs := fun p => initLocalConfig (Sys.proc p)
  disjoint := fun _ _ _ => by simp [initLocalConfig]

/-- **Global steps.** A global step is a step of one process: process `p` takes a local step
with `(a, op)` while every other process keeps its local configuration. The result is a global
configuration, so its owned-lock sets are disjoint: in particular, a process acquiring a lock
held by another process has no global step. -/
def GlobalStep {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act)
    (G G' : GlobalConfig Sys) (p : P) (a : Act p) (op : LockOp T) : Prop :=
  LocalStep (Sys.proc p) (G.configs p) (G'.configs p) a op ∧
    ∀ q : P, q ≠ p → G'.configs q = G.configs q

/-- **Global runs.** Global runs are finite sequences of global steps from the initial global
configuration. -/
inductive GlobalRun {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act) : GlobalConfig Sys → Type where
  /-- The empty run at the initial global configuration. -/
  | nil : GlobalRun Sys (initGlobalConfig Sys)
  /-- Extend a run by one global step. -/
  | cons : ∀ {G G' : GlobalConfig Sys}, GlobalRun Sys G → (p : P) →
      (a : Act p) → (op : LockOp T) → GlobalStep Sys G G' p a op →
      GlobalRun Sys G'

/-- **Projection of a global run.** The local run of one process within a global run: the
subsequence of its own steps. Needs decidable equality on processes to tell a process's own
steps from the others'. -/
noncomputable def GlobalRun.toLocal {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act) [DecidableEq P]
    {G : GlobalConfig Sys} (r : GlobalRun Sys G) (p : P) :
    LocalRun (Sys.proc p) (G.configs p) := by
  induction r with
  | nil => exact LocalRun.nil
  | cons _r q a op hstep ih =>
    by_cases heq : q = p
    · subst heq
      exact LocalRun.cons ih a op hstep.1
    · have hqq := hstep.2 p (fun e => heq e.symm)
      rw [hqq]
      exact ih

/-- **Local strategies.** A local strategy maps each local run to a set of actions possible
after it, containing every possible uncontrollable action. -/
structure LocalStrategy {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act) (p : P) where
  /-- The actions allowed after each local run. -/
  act : (x : Σ c : LocalConfig (Sys.proc p), LocalRun (Sys.proc p) c) →
    Set (Act p)
  /-- Allowed actions are possible after the run. -/
  mem_possible : ∀ (x) (a : Act p), a ∈ act x →
    PossibleAfter (Sys.proc p) x.1 a
  /-- Every possible uncontrollable action is allowed. -/
  uncont_mem : ∀ (x) (a : Act p), ¬ Sys.control p a →
    PossibleAfter (Sys.proc p) x.1 a → a ∈ act x

/-- **Control strategies.** A control strategy is one local strategy per process, so each
process decides only from its own local run. -/
def ControlStrategy {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act) : Type :=
  ∀ p : P, LocalStrategy Sys p

/-- **Runs respecting a control strategy.** A global run respects a control strategy when every
step's action was allowed by the acting process's strategy from its local run at that point. -/
inductive Respects {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act) [DecidableEq P]
    (σ : ControlStrategy Sys) : (G : GlobalConfig Sys) →
    GlobalRun Sys G → Prop where
  /-- The empty run respects every strategy. -/
  | nil : Respects Sys σ (initGlobalConfig Sys) GlobalRun.nil
  /-- A step extends a respected run when its action is allowed. -/
  | cons : ∀ {G G' : GlobalConfig Sys} {r : GlobalRun Sys G},
      Respects Sys σ G r → ∀ {p : P} {a : Act p} {op : LockOp T}
      {h : GlobalStep Sys G G' p a op},
      a ∈ (σ p).act ⟨_, GlobalRun.toLocal Sys r p⟩ →
      Respects Sys σ G' (GlobalRun.cons r p a op h)

/-- **Runs leading to a deadlock.** A run leads to a deadlock under a control strategy when no
enabled next action is permitted: no process has a global step from the run's end configuration
whose action its local strategy allows after its local run. The predicate does not ask whether
the run so far respects the strategy. Gimbert, Mascle, Muscholl and Walukiewicz (Definition 2.2)
define this notion only for runs that respect the strategy: such a run leads to a deadlock when
it cannot be prolonged to a longer run that respects it. -/
def LeadsToDeadlock {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act) [DecidableEq P]
    (σ : ControlStrategy Sys) {G : GlobalConfig Sys}
    (r : GlobalRun Sys G) : Prop :=
  ¬ ∃ (p : P) (a : Act p) (op : LockOp T) (G' : GlobalConfig Sys),
    GlobalStep Sys G G' p a op ∧
      a ∈ (σ p).act ⟨_, GlobalRun.toLocal Sys r p⟩

/-- **Winning control strategies.** A control strategy is winning when no run respecting it
leads to a deadlock. -/
def Winning {P T : Type} {S Act : P → Type}
    (Sys : LockSharingSystem P T S Act) [DecidableEq P]
    (σ : ControlStrategy Sys) : Prop :=
  ∀ (G : GlobalConfig Sys) (r : GlobalRun Sys G),
    Respects Sys σ G r → ¬ LeadsToDeadlock Sys σ r

end Cslib.Games.LockSharing
