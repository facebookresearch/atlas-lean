/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Basic
public import CSLibExt.Databases.TwoPhaseLocking
public import CSLibExt.Scheduling.RealTime.SemaphoreProgram

/-!
# Interleaving two finite control graphs with reentrant locks

Each thread keeps an unbounded count for each lock. The control graphs use the three labels
of `Semaphore.Instruction`, with `cpu` for internal edges. The sum of the two label types
records which thread moves.

`CountStep.holdsBefore_iff` relates positive counts to exclusive ownership in a lock history.
`interleaving_mutual_exclusion` rules out simultaneous ownership in reachable states.
-/

@[expose] public section

namespace Cslib.ReentrantLocks

open Cslib.Scheduling.RealTime.Semaphore
open Cslib.Databases

variable {L V W : Type*}

/-- The acting thread changes its counts from `h` to `h'` while its peer has counts `k`.
An internal edge preserves all counts. Acquisition requires a positive local count or two zero
counts and adds one. Release requires a positive local count and subtracts one. Both operations
preserve the local counts of all other locks.

Source: Rémi Bonnet, Rohit Chadha, P. Madhusudan, and Mahesh Viswanathan, "Reachability under
Contextual Locking", Logical Methods in Computer Science 9(3), Article 21 (2013),
doi:10.2168/LMCS-9(3:21)2013, arXiv:1308.2349v3, Section 4, pp. 12–13, reentrant transition
semantics restricted to threads with no stack operations (not read; unverified). -/
def CountStep (h k : L → ℕ) (op : Instruction L) (h' : L → ℕ) : Prop :=
  match op with
  | .cpu => h' = h
  | .acquire a =>
    (0 < h a ∨ h a = 0 ∧ k a = 0) ∧ h' a = h a + 1 ∧ ∀ b, b ≠ a → h' b = h b
  | .release a => 0 < h a ∧ h' a + 1 = h a ∧ ∀ b, b ≠ a → h' b = h b

private theorem holdsBefore_append {n : ℕ} (s : List (Action n L))
    (i : Fin n) (b : L) (e : Action n L) :
    HoldsBefore (s ++ [e]) i b .exclusive (s ++ [e]).length ↔
      e = .lock i b .exclusive ∨ e ≠ .unlock i b ∧ HoldsBefore s i b .exclusive s.length := by
  rw [List.length_append, List.length_singleton]
  constructor
  · rintro ⟨q, hq, ⟨m, atq, cover⟩, keep⟩
    rcases Nat.lt_succ_iff.mp hq |>.eq_or_lt with rfl | lt
    · rw [List.getElem?_concat_length] at atq
      cases m
      · cases cover
      · exact Or.inl (Option.some.inj atq)
    · rw [List.getElem?_append_left lt] at atq
      refine Or.inr ⟨?_, q, lt, ⟨m, atq, cover⟩, ?_⟩
      · simpa using keep s.length (Nat.lt_succ_self _) lt
      · intro r hr qr
        simpa only [List.getElem?_append_left hr] using keep r (Nat.lt_succ_of_lt hr) qr
  · rintro (rfl | ⟨hne, q, hq, ⟨m, atq, cover⟩, keep⟩)
    · exact ⟨s.length, Nat.lt_succ_self _, ⟨.exclusive, List.getElem?_concat_length, trivial⟩,
        fun r hr h => by omega⟩
    · refine ⟨q, Nat.lt_succ_of_lt hq, ⟨m, ?_, cover⟩, ?_⟩
      · rwa [List.getElem?_append_left hq]
      · intro r hr qr
        rcases Nat.lt_succ_iff.mp hr |>.eq_or_lt with rfl | lt
        · simpa using hne
        · rw [List.getElem?_append_left lt]
          exact keep r lt qr

/-- Suppose the exclusive locks held by `i` at the end of history `s` are exactly those with
positive counts in `h`. After a count step, the same equivalence holds for `h'` if we record
each acquisition as an exclusive lock and only the last release as an unlock. An internal step
or a partial release leaves the history unchanged. -/
theorem CountStep.holdsBefore_iff {h k h' : L → ℕ} {op : Instruction L}
    (step : CountStep h k op h') {n : ℕ} (s : List (Action n L)) (i : Fin n)
    (recorded : ∀ b, HoldsBefore s i b .exclusive s.length ↔ 0 < h b) :
    let next := match op with
      | .cpu => s
      | .acquire a => s ++ [.lock i a .exclusive]
      | .release a => if h' a = 0 then s ++ [.unlock i a] else s
    ∀ b, HoldsBefore next i b .exclusive next.length ↔ 0 < h' b := by
  cases op with
  | cpu =>
    change h' = h at step
    exact step.symm ▸ recorded
  | acquire a =>
    intro next b
    simp only [CountStep] at step
    dsimp only [next]
    rw [holdsBefore_append, recorded]
    by_cases hb : b = a
    · subst b
      simp [step.2.1]
    · simp [Ne.symm hb, step.2.2 b hb]
  | release a =>
    intro next b
    simp only [CountStep] at step
    dsimp only [next]
    split
    · rw [holdsBefore_append, recorded]
      by_cases hb : b = a
      · subst b
        simp [‹h' a = 0›]
      · simp [Ne.symm hb, step.2.2 b hb]
    · rw [recorded]
      by_cases hb : b = a
      · subst b
        have := step.1
        omega
      · rw [step.2.2 b hb]

/-- A configuration pairs the two threads' local states. Each consists of a vertex and one
natural number per lock. The threads can have different vertex types.

Source: Rémi Bonnet, Rohit Chadha, P. Madhusudan, and Mahesh Viswanathan, "Reachability under
Contextual Locking", Logical Methods in Computer Science 9(3), Article 21 (2013),
doi:10.2168/LMCS-9(3:21)2013, arXiv:1308.2349v3, Section 4, pp. 12–13, reentrant transition
semantics restricted to threads with no stack operations (not read; unverified). -/
abbrev Config (V W L : Type*) := (V × (L → ℕ)) × (W × (L → ℕ))

/-- Interleaving of two finite control graphs with a finite set of reentrant locks. The first
component gives the initial vertices with all counts zero. In the second component, a label
`inl op` or `inr op` chooses which thread takes an edge labeled `op` and updates its counts by
`CountStep`. The other thread keeps its vertex and all its counts.

The finiteness assumptions restrict the model to finite control graphs and a finite lock set.
The initial state and transition rules use only the designated vertices, edges, and counts.

Source: Rémi Bonnet, Rohit Chadha, P. Madhusudan, and Mahesh Viswanathan, "Reachability under
Contextual Locking", Logical Methods in Computer Science 9(3), Article 21 (2013),
doi:10.2168/LMCS-9(3:21)2013, arXiv:1308.2349v3, Section 4, pp. 12–13, reentrant transition
semantics restricted to threads with no stack operations (not read; unverified). -/
def interleaving [_locks : Finite L] [_left : Finite V] [_right : Finite W]
    (A : LTS V (Instruction L)) (B : LTS W (Instruction L)) (v : V) (w : W) :
    Config V W L × LTS (Config V W L) (Instruction L ⊕ Instruction L) :=
  (((v, fun _ => 0), (w, fun _ => 0)), ⟨fun x label y =>
    match label with
    | .inl op => A.Tr x.1.1 op y.1.1 ∧ CountStep x.1.2 x.2.2 op y.1.2 ∧ y.2 = x.2
    | .inr op => B.Tr x.2.1 op y.2.1 ∧ CountStep x.2.2 x.1.2 op y.2.2 ∧ y.1 = x.1⟩)

private theorem CountStep.preserve {h k h' : L → ℕ} {op : Instruction L}
    (step : CountStep h k op h') (excl : ∀ a, h a = 0 ∨ k a = 0) :
    ∀ a, h' a = 0 ∨ k a = 0 := by
  intro b
  cases op with
  | cpu =>
    change h' = h at step
    rw [step]
    exact excl b
  | acquire a | release a =>
    simp only [CountStep] at step
    by_cases hb : b = a
    · subst b
      have := excl a
      omega
    · rw [step.2.2 b hb]
      exact excl b

/-- For two finite control graphs and a finite set of locks, every configuration reachable
from the designated vertices with zero initial counts has, for each lock, at least one
thread whose count for that lock is zero. -/
theorem interleaving_mutual_exclusion [Finite L] [Finite V] [Finite W]
    (A : LTS V (Instruction L)) (B : LTS W (Instruction L)) (v : V) (w : W) {y : Config V W L}
    (reach : (interleaving A B v w).2.CanReach (interleaving A B v w).1 y) :
    ∀ a, y.1.2 a = 0 ∨ y.2.2 a = 0 := by
  let exclusive (x : Config V W L) := ∀ a, x.1.2 a = 0 ∨ x.2.2 a = 0
  have inv : (interleaving A B v w).2.TrInv exclusive := by
    intro x label z h hx
    cases label with
    | inl op =>
      rcases h with ⟨_, step, eq⟩
      unfold exclusive
      rw [eq]
      exact step.preserve hx
    | inr op =>
      rcases h with ⟨_, step, eq⟩
      intro a
      rw [eq]
      exact (step.preserve (fun b => (hx b).symm) a).symm
  obtain ⟨trace, steps⟩ := reach
  exact LTS.mtrInv_of_trInv inv _ trace _ steps (fun _ => Or.inl rfl)

end Cslib.ReentrantLocks
