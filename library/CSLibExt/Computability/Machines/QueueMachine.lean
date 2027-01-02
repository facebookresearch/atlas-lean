/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.Sequential
public import CSLibExt.Computability.Machines.TagSystem
public import Mathlib.Computability.StateTransition

@[expose] public section

namespace Cslib

/-- **Deterministic queue machine.** For finite types $Q$ of states and $\Gamma$ of queue
symbols, a machine has an input alphabet $\Sigma \subseteq \Gamma$, a marker outside
$\Sigma$, a start state, and a total transition table. The control is a Mealy machine whose
transition at each state and symbol returns a successor state and a finite word over $\Gamma$.
The word may be empty.

Source: Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, "On the boundary between
decidability and undecidability of asynchronous session subtyping", Theoretical Computer
Science 722, 19–51 (2018), doi:10.1016/j.tcs.2018.02.010, arXiv:1703.00659v3, Section 4.3,
Definition 4.7 (not read; unverified). -/
structure QueueMachine (Q Γ : Type*) [Finite Q] [Finite Γ] where
  /-- The symbols allowed in an input word. -/
  input : Set Γ
  /-- The queue symbol placed after the input. -/
  marker : Γ
  /-- The marker does not belong to the input alphabet. -/
  marker_notMem : marker ∉ input
  /-- The start state and the total table of state changes and output words. -/
  control : Automata.MealyMachine Q Γ (List Γ)

namespace QueueMachine

variable {Q Γ : Type*} [Finite Q] [Finite Γ] (M : QueueMachine Q Γ)

/-- **One queue-machine step.** The leftmost symbol is the head. An empty queue has no
successor. From state $q$ with queue $au$, if the table entry for $(q,a)$ is $(r,v)$, the
next state is $r$ and the next queue is $uv$. In particular, an empty output leaves the
entire suffix $u$ in the queue.

Source: Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, "On the boundary between
decidability and undecidability of asynchronous session subtyping", Theoretical Computer
Science 722, 19–51 (2018), doi:10.1016/j.tcs.2018.02.010, arXiv:1703.00659v3, Section 4.3,
Definition 4.7 (not read; unverified). -/
def step : Q × List Γ → Option (Q × List Γ)
  | (_, []) => none
  | (q, a :: u) =>
    let (r, v) := M.control.step q a
    some (r, u ++ v)

/-- **Single-consuming queue machine.** Whenever a table entry outputs the empty word,
every transition from its successor state outputs a nonempty word. This tests every state
and queue symbol, including states unreachable from the start.

Source: Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, "On the boundary between
decidability and undecidability of asynchronous session subtyping", Theoretical Computer
Science 722, 19–51 (2018), doi:10.1016/j.tcs.2018.02.010, arXiv:1703.00659v3, Section 4.3,
Definition 4.7 (not read; unverified). -/
def IsSingleConsuming : Prop :=
  ∀ q a, (M.control.step q a).2 = [] → ∀ b, (M.control.step (M.control.step q a).1 b).2 ≠ []

/-- A deterministic queue machine is single consuming exactly when no two consecutive
steps both strictly decrease the queue length, starting from any configuration. -/
theorem isSingleConsuming_iff :
    M.IsSingleConsuming ↔ ∀ x y z, M.step x = some y → M.step y = some z →
      ¬(y.2.length < x.2.length ∧ z.2.length < y.2.length) := by
  constructor
  · rintro h ⟨q, _ | ⟨a, u⟩⟩ y z hxy hyz ⟨h₁, h₂⟩
    · cases hxy
    simp only [step, Option.some.injEq] at hxy
    subst y
    have ha : (M.control.step q a).2 = [] := by
      simpa [Nat.lt_one_iff] using h₁
    rw [ha, List.append_nil] at hyz h₂
    cases u with
    | nil => cases hyz
    | cons b v =>
      simp only [step, Option.some.injEq] at hyz
      subst z
      apply h q a ha b
      simpa [Nat.lt_one_iff] using h₂
  · intro h q a ha b hb
    -- Starting at q with two symbols tests the two entries even when q is unreachable.
    have hbad := h (q, [a, b]) ((M.control.step q a).1, [b])
      ((M.control.step (M.control.step q a).1 b).1, []) (by simp [step, ha]) (by simp [step, hb])
    simp at hbad

/-- A queue-machine configuration has no successor exactly when its queue is empty. -/
theorem step_eq_none_iff (x : Q × List Γ) : M.step x = none ↔ x.2 = [] := by
  rcases x with ⟨q, _ | ⟨a, u⟩⟩ <;> simp [step]

/-- Fix a control state $q$. Projecting a queue-machine step onto its queue agrees with
one step of the tag system that deletes one symbol and appends the output of the table
at $q$ for that symbol. Both steps are undefined on the empty word. -/
theorem map_snd_step_eq_tagSystem_step (q : Q) (w : List Γ) :
    (M.step (q, w)).map Prod.snd =
      (TagSystem.mk 1 (by decide) (fun a => (M.control.step q a).2)).step w := by
  cases w <;> simp [step, TagSystem.step]

/-- **Termination on a queue-machine input.** Start in the initial control state with the
input word followed by one marker. The run terminates if it reaches an empty queue in
some state after finitely many steps. The initial queue for empty input consists of the
marker alone.

Source: Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, "On the boundary between
decidability and undecidability of asynchronous session subtyping", Theoretical Computer
Science 722, 19–51 (2018), doi:10.1016/j.tcs.2018.02.010, arXiv:1703.00659v3, Section 4.3,
Definition 4.7 (not read; unverified). -/
def Terminates (x : List M.input) : Prop :=
  ∃ q, StateTransition.Reaches M.step (M.control.start, x.map Subtype.val ++ [M.marker]) (q, [])

/-- The queue machine terminates on a given input exactly when the partial evaluation
of its step function is defined at the initial state with the marked input. -/
theorem terminates_iff_eval_dom (x : List M.input) :
    M.Terminates x ↔
      (StateTransition.eval M.step (M.control.start, x.map Subtype.val ++ [M.marker])).Dom := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨(q, []), StateTransition.mem_eval.mpr ⟨hq, rfl⟩⟩
  · rintro ⟨⟨q, w⟩, hw⟩
    obtain ⟨hr, hs⟩ := StateTransition.mem_eval.mp hw
    have h : w = [] := (M.step_eq_none_iff _).mp hs
    exact ⟨q, h ▸ hr⟩

end QueueMachine
end Cslib
