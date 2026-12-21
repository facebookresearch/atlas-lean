/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Shuffle
public import Mathlib.Data.List.Basic

@[expose] public section

namespace Cslib.Parallel.Interleaving

open Cslib.Language (IsShuffle)

/-- Operations of one thread on a single atomic register:
`write v` stores `v`, `read` observes (modeled as the identity
step here: reads do not change the register). An execution is an
interleaving: a sequence of thread-tagged operations. -/
inductive RegOp
  | write (v : ℕ) : RegOp
  | read : RegOp

/-- Applying one operation to the register state. -/
def RegOp.apply (s : ℕ) : RegOp → ℕ
  | .write v => v
  | .read => s

/-- Running an interleaved, thread-tagged trace: only operations
act on the register, in trace order. -/
def runTrace (init : ℕ) (trace : List (ℕ × RegOp)) : ℕ :=
  trace.foldl (fun s step => step.2.apply s) init

/-- The projection of a trace onto thread `t`: its operations in
order. -/
def project (t : ℕ) (trace : List (ℕ × RegOp)) : List RegOp :=
  (trace.filter (fun step => step.1 = t)).map Prod.snd

/-- Composition of executions: running `xs ++ ys` from `init` is
running `ys` from the state that `xs` reaches from `init`. -/
theorem runTrace_append (init : ℕ) (xs ys : List (ℕ × RegOp)) :
    runTrace init (xs ++ ys) = runTrace (runTrace init xs) ys := by
  simp only [runTrace]
  exact List.foldl_append

/-- In a shuffle `w` of `u` and `v` where every element of `u` satisfies `p`
and no element of `v` does, filtering `w` by `p` recovers `u`. -/
private theorem filter_isShuffle_of_forall {α : Type*} {u v w : List α} (p : α → Bool)
    (h : IsShuffle u v w) (hu : ∀ a ∈ u, p a) (hv : ∀ a ∈ v, ¬ p a) :
    w.filter p = u := by
  induction h with
  | nil => rfl
  | left a _ ih =>
    simp [ih (fun b hb => hu b (List.mem_cons_of_mem a hb)) hv, hu a List.mem_cons_self]
  | right a _ ih =>
    simp [ih hu (fun b hb => hv b (List.mem_cons_of_mem a hb)), hv a List.mem_cons_self]

/-- Helper for `project_shuffle_left`: in a shuffle of a trace
`tr₀` whose steps are all tagged `0` with a trace `tr₁` whose tags
avoid `0`, the steps tagged `0` are exactly `tr₀`, in order. -/
theorem filter_shuffle_left {tr₀ tr₁ trace : List (ℕ × RegOp)}
    (h0 : ∀ step ∈ tr₀, step.1 = 0)
    (h1' : ∀ step ∈ tr₁, step.1 ≠ 0)
    (h : IsShuffle tr₀ tr₁ trace) :
    (trace.filter (fun step => step.1 = 0)) = tr₀ :=
  filter_isShuffle_of_forall (fun step => step.1 = 0) h
    (fun step hstep => by simp [h0 step hstep]) (fun step hstep => by simp [h1' step hstep])

/-- If `w` is a shuffle of `u` and `v`, it is also a shuffle of `v` and `u`. -/
private theorem isShuffle_symm {α : Type*} {u v w : List α} (h : IsShuffle u v w) :
    IsShuffle v u w := by
  induction h with
  | nil => exact .nil
  | left a _ ih => exact .right a ih
  | right a _ ih => exact .left a ih

/-- Helper for `project_shuffle_right`: in a shuffle of a trace
`tr₀` whose tags avoid `1` with a trace `tr₁`, the steps tagged `1`
are exactly the steps of `tr₁` tagged `1`, in order. -/
theorem filter_shuffle_right {tr₀ tr₁ trace : List (ℕ × RegOp)}
    (h0' : ∀ step ∈ tr₀, step.1 ≠ 1)
    (h1 : ∀ step ∈ tr₁, step.1 = 1)
    (h : IsShuffle tr₀ tr₁ trace) :
    (trace.filter (fun step => step.1 = 1)) =
      tr₁.filter (fun step => step.1 = 1) := by
  have h1p : ∀ step ∈ tr₁, decide (step.1 = 1) = true := fun step hstep => by
    simp [h1 step hstep]
  rw [filter_isShuffle_of_forall (fun step => step.1 = 1) (isShuffle_symm h) h1p
    (fun step hstep => by simp [h0' step hstep]), List.filter_eq_self.mpr h1p]

/-- Interleaving projection onto thread `0`: in a shuffle of a trace
`tr₀` whose steps are all tagged `0` with a trace `tr₁` whose tags
avoid `0`, projecting onto thread `0` recovers the operations of
`tr₀`, in order. -/
theorem project_shuffle_left {tr₀ tr₁ trace : List (ℕ × RegOp)}
    (h0 : ∀ step ∈ tr₀, step.1 = 0)
    (h1' : ∀ step ∈ tr₁, step.1 ≠ 0)
    (h : IsShuffle tr₀ tr₁ trace) :
    project 0 trace = tr₀.map Prod.snd := by
  rw [project, filter_shuffle_left h0 h1' h]

/-- Interleaving projection onto thread `1`: in a shuffle of a trace
`tr₀` whose tags avoid `1` with a trace `tr₁` whose steps are all
tagged `1`, projecting onto thread `1` recovers the operations of
`tr₁`, in order. -/
theorem project_shuffle_right {tr₀ tr₁ trace : List (ℕ × RegOp)}
    (h0' : ∀ step ∈ tr₀, step.1 ≠ 1)
    (h1 : ∀ step ∈ tr₁, step.1 = 1)
    (h : IsShuffle tr₀ tr₁ trace) :
    project 1 trace = tr₁.map Prod.snd := by
  rw [project, filter_shuffle_right h0' h1 h, List.filter_eq_self.mpr]
  intro step hstep
  simp [h1 step hstep]

end Cslib.Parallel.Interleaving
