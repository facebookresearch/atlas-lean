/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Amortized_Complexity/Amortized_Framework.thy` (Archive of Formal Proofs, entry `Amortized Complexity`, https://isa-afp.org/entries/Amortized_Complexity.html):
Copyright (c) 2014 Tobias Nipkow. All rights reserved.
Licensed under the BSD License.
Authors: Tobias Nipkow
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The generic amortized framework

A generic potential-method framework for operations of arbitrary
arity. An `AmortizedData` structure records an arity, execution,
invariant, natural-number cost, real-valued potential `Phi`, and
real-valued amortized bound `U`, together with the invariant,
nonnegative-potential, and per-operation bound proofs. Operation
histories are rose trees. For a well-formed history, `t_sum_a_sum`
is the telescoping identity, `t_sum_le_a_sum` and `a_sum_le_U_sum`
bound its actual and amortized costs, and `t_sum_le_U_sum` combines
them. `AmortizedTransfer` and `amortizedTransfer` transfer such a
structure along a map between state types, with potential
`Phi ∘ hom`.

The sums are over a single operation history: every occurrence in
the history counts once. They say nothing about an arbitrary
persistent execution that reuses a state at no cost. Execution,
cost, and bound functions are total; particular instances may give
fallback values to argument lists whose length is not the arity,
and the history theorems assume well-formedness where stated.

References: T. Nipkow, "Amortized Complexity", Archive of Formal
Proofs (2014, BSD), `thys/Amortized_Complexity/Amortized_Framework.thy`
(https://isa-afp.org/entries/Amortized_Complexity.html); T. Nipkow
(ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach*, ACM Books, 2025, §19.1, for a textbook treatment of the
potential method. Names follow the terminology of the cited
formalization where that aids traceability.
-/

@[expose] public section

set_option autoImplicit false

universe u v w

namespace Cslib.Algorithms.Lean
namespace Amortized

/- ## The generic amortized framework (`Amortized_Framework.thy`) -/

/-- An amortized structure with operation type `Op` and state type
`State`, in independent universes. Its data are `arity : Op → ℕ`,
`exec : Op → List State → State`, `inv : State → Prop`,
`cost : Op → List State → ℕ`, `Phi : State → ℝ`, and
`U : Op → List State → ℝ`. Its proof fields say that, whenever every
state in `ss` satisfies `inv` and `ss.length = arity f`, execution
preserves the invariant and
`(cost f ss : ℝ) + Phi (exec f ss) - (ss.map Phi).sum ≤ U f ss`;
they also say that `Phi` is nonnegative on invariant states.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`, locale `Amortized`.) -/
structure AmortizedData (Op : Type u) (State : Type v) where
  arity : Op → ℕ
  exec : Op → List State → State
  inv : State → Prop
  cost : Op → List State → ℕ
  Phi : State → ℝ
  U : Op → List State → ℝ
  inv_exec : ∀ {f ss}, (∀ s ∈ ss, inv s) → ss.length = arity f → inv (exec f ss)
  ppos : ∀ {s}, inv s → 0 ≤ Phi s
  U_bound : ∀ {f ss}, (∀ s ∈ ss, inv s) → ss.length = arity f →
    (cost f ss : ℝ) + Phi (exec f ss) - (ss.map Phi).sum ≤ U f ss

/-- A finite rose tree over `Op`: its only constructor is
`T f ts`, where `f : Op` and `ts` is a finite list of rose trees.
In this framework such a tree represents an operation history.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`.) -/
inductive RoseTree (Op : Type u) where
  | T : Op → List (RoseTree Op) → RoseTree Op

variable {Op : Type u} {State : Type v} (A : AmortizedData Op State)

/-- Well-formedness of a history for `A`, defined by
`wf A (.T f ts) ↔ ts.length = A.arity f ∧ ∀ t ∈ ts, wf A t`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`.) -/
def wf : RoseTree Op → Prop
  | .T f ts => ts.length = A.arity f ∧ ∀ t ∈ ts, wf t

theorem wf_mk (f : Op) (ts : List (RoseTree Op)) :
    wf A (.T f ts) ↔ ts.length = A.arity f ∧ ∀ t ∈ ts, wf A t := by simp [wf]

/-- The state obtained from a history for `A`, defined recursively by
`state A (.T f ts) = A.exec f (ts.map (state A))`. This definition
does not assume that the history is well-formed.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`.) -/
def state : RoseTree Op → State
  | .T f ts => A.exec f (ts.map state)

theorem state_mk (f : Op) (ts : List (RoseTree Op)) :
    state A (.T f ts) = A.exec f (ts.map (state A)) := by simp [state]

/-- The number of nodes in a rose tree, defined by
`roseSize (.T f ts) = 1 + (ts.map roseSize).sum`. -/
def roseSize : RoseTree Op → ℕ
  | .T _ ts => 1 + (ts.map roseSize).sum

theorem roseSize_mk (f : Op) (ts : List (RoseTree Op)) :
    roseSize (.T f ts) = 1 + (ts.map roseSize).sum := by simp [roseSize]

theorem roseSize_mem_lt {ts : List (RoseTree Op)} {t : RoseTree Op} (ht : t ∈ ts)
    (f : Op) : roseSize t < roseSize (.T f ts) := by
  rw [roseSize_mk]
  have h2 : roseSize t ≤ (ts.map roseSize).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ht)
  omega

/-- Rose-tree induction: for every predicate `P` on `RoseTree Op`, if
`P (.T f ts)` follows from `∀ t ∈ ts, P t` for every `f` and `ts`,
then `P ot` holds for every rose tree `ot`. -/
theorem rose_induct {P : RoseTree Op → Prop}
    (h : ∀ f ts, (∀ t ∈ ts, P t) → P (.T f ts)) : ∀ ot, P ot := by
  intro ot
  have key : ∀ n, ∀ ot : RoseTree Op, roseSize ot = n → P ot := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro ot hsize
      cases ot with
      | T f ts =>
        apply h f ts
        intro t ht
        apply ih (roseSize t) (by have := roseSize_mem_lt ht f; omega) t rfl
  exact key (roseSize ot) ot rfl

/-- For every amortized structure `A` and every well-formed history
`ot` for `A`, `A.inv (state A ot)`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`, `inv_state`.) -/
theorem inv_state {ot : RoseTree Op} (h : wf A ot) : A.inv (state A ot) := by
  induction ot using rose_induct with
  | _ f ts ih =>
    rw [wf_mk] at h
    rw [state_mk]
    apply A.inv_exec
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      exact ih t ht (h.2 t ht)
    · rw [List.length_map]; exact h.1

/-- The amortized cost of applying `f` to the argument states `ss` in
`A`: `acost A f ss = (A.cost f ss : ℝ) + A.Phi (A.exec f ss) -
(ss.map A.Phi).sum`. The potentials of all argument states are
subtracted; no invariant or arity hypothesis is part of the
definition. (T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`.) -/
def acost (f : Op) (ss : List State) : ℝ :=
  (A.cost f ss : ℝ) + A.Phi (A.exec f ss) - (ss.map A.Phi).sum

/-- The total amortized cost of a history for `A`, defined by
`acost_sum A (.T f ts) = acost A f (ts.map (state A)) +
(ts.map (acost_sum A)).sum`. This definition does not assume
well-formedness. (T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`.) -/
def acost_sum : RoseTree Op → ℝ
  | .T f ts => acost A f (ts.map (state A)) + (ts.map acost_sum).sum

/-- The total actual cost of a history for `A`, as a real number,
defined by `cost_sum A (.T f ts) =
(A.cost f (ts.map (state A)) : ℝ) + (ts.map (cost_sum A)).sum`.
This definition does not assume well-formedness.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`.) -/
def cost_sum : RoseTree Op → ℝ
  | .T f ts => (A.cost f (ts.map (state A)) : ℝ) + (ts.map cost_sum).sum

/-- The total bound assigned to a history for `A`, defined by
`U_sum A (.T f ts) = A.U f (ts.map (state A)) +
(ts.map (U_sum A)).sum`. This definition does not assume
well-formedness. (T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`.) -/
def U_sum : RoseTree Op → ℝ
  | .T f ts => A.U f (ts.map (state A)) + (ts.map U_sum).sum

theorem acost_sum_mk (f : Op) (ts : List (RoseTree Op)) :
    acost_sum A (.T f ts) = acost A f (ts.map (state A)) + (ts.map (acost_sum A)).sum := by
  simp [acost_sum]

theorem cost_sum_mk (f : Op) (ts : List (RoseTree Op)) :
    cost_sum A (.T f ts) = (A.cost f (ts.map (state A)) : ℝ) + (ts.map (cost_sum A)).sum := by
  simp [cost_sum]

theorem U_sum_mk (f : Op) (ts : List (RoseTree Op)) :
    U_sum A (.T f ts) = A.U f (ts.map (state A)) + (ts.map (U_sum A)).sum := by
  simp [U_sum]

private theorem sum_map_sub' (ts : List (RoseTree Op)) (g h : RoseTree Op → ℝ) :
    (ts.map (fun t => g t - h t)).sum = (ts.map g).sum - (ts.map h).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [List.map_cons, List.sum_cons, ih]; ring

/-- For every amortized structure `A` and every well-formed operation
history `ot` for `A`,
`cost_sum A ot = acost_sum A ot - A.Phi (state A ot)`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`, `t_sum_a_sum`.) -/
theorem t_sum_a_sum {ot : RoseTree Op} (hw : wf A ot) :
    cost_sum A ot = acost_sum A ot - A.Phi (state A ot) := by
  induction ot using rose_induct with
  | _ f ts ih =>
    rw [wf_mk] at hw
    rw [cost_sum_mk, acost_sum_mk, state_mk]
    have hIH : ∀ t ∈ ts, cost_sum A t = acost_sum A t - A.Phi (state A t) :=
      fun t ht => ih t ht (hw.2 t ht)
    have hsum : (ts.map (cost_sum A)).sum =
        (ts.map (acost_sum A)).sum - (ts.map (fun t => A.Phi (state A t))).sum := by
      have h1 : ts.map (cost_sum A) =
          ts.map (fun t => acost_sum A t - A.Phi (state A t)) := by
        apply List.map_congr_left; intro t ht; exact hIH t ht
      rw [h1, sum_map_sub' ts (acost_sum A) (fun t => A.Phi (state A t))]
    have hmap : (ts.map (state A)).map A.Phi = ts.map (fun t => A.Phi (state A t)) := by
      rw [List.map_map]; rfl
    have hacost : acost A f (ts.map (state A)) =
        (A.cost f (ts.map (state A)) : ℝ) + A.Phi (A.exec f (ts.map (state A))) -
          ((ts.map (state A)).map A.Phi).sum := rfl
    rw [hacost, hsum, hmap]
    ring

/-- For every amortized structure `A` and every well-formed operation
history `ot` for `A`, `cost_sum A ot ≤ acost_sum A ot`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`, `t_sum_le_a_sum`.) -/
theorem t_sum_le_a_sum {ot : RoseTree Op} (hw : wf A ot) :
    cost_sum A ot ≤ acost_sum A ot := by
  have h1 := t_sum_a_sum A hw
  have h2 : 0 ≤ A.Phi (state A ot) := A.ppos (inv_state A hw)
  linarith

/-- For an amortized structure `A`, an operation `f`, and argument
states `ss` that all satisfy `A.inv` and satisfy
`ss.length = A.arity f`, `acost A f ss ≤ A.U f ss`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`, `a_le_U`.) -/
theorem a_le_U {f : Op} {ss : List State} (hall : ∀ s ∈ ss, A.inv s)
    (hlen : ss.length = A.arity f) : acost A f ss ≤ A.U f ss := by
  exact A.U_bound hall hlen

/-- For every amortized structure `A` and every well-formed operation
history `ot` for `A`, `acost_sum A ot ≤ U_sum A ot`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`, `a_sum_le_U_sum`.) -/
theorem a_sum_le_U_sum {ot : RoseTree Op} (hw : wf A ot) :
    acost_sum A ot ≤ U_sum A ot := by
  induction ot using rose_induct with
  | _ f ts ih =>
    rw [wf_mk] at hw
    rw [acost_sum_mk, U_sum_mk]
    have h1 : acost A f (ts.map (state A)) ≤ A.U f (ts.map (state A)) := by
      apply a_le_U A
      · intro s hs
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
        exact inv_state A (hw.2 t ht)
      · rw [List.length_map]; exact hw.1
    have h2 : (ts.map (acost_sum A)).sum ≤ (ts.map (U_sum A)).sum := by
      apply List.sum_le_sum; intro t ht; exact ih t ht (hw.2 t ht)
    linarith

/-- For every amortized structure `A` and every well-formed operation
history `ot` for `A`, `cost_sum A ot ≤ U_sum A ot`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`, `t_sum_le_U_sum`.) -/
theorem t_sum_le_U_sum {ot : RoseTree Op} (hw : wf A ot) :
    cost_sum A ot ≤ U_sum A ot :=
  le_trans (t_sum_le_a_sum A hw) (a_sum_le_U_sum A hw)

/- ## `Amortized2`: transfer of amortized analysis (`Amortized_Framework.thy`) -/

/-- Data transferring an amortized structure `Base` on `S` to a state
type `T`, with `Op`, `S`, and `T` in independent universes. It consists
of `exec'`, `inv'`, natural-number `cost'`, real-valued `U'`, and
`hom : T → S`. Whenever every argument satisfies `inv'` and the
argument list has length `Base.arity f`, the proof fields say that
`hom` commutes with execution, `exec'` preserves `inv'`, and the
cost and bound equal those of `Base` on the mapped arguments; they
also say that `hom` maps `inv'` states to `Base.inv` states.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`, locale `Amortized2`.) -/
structure AmortizedTransfer (Op : Type u) (S : Type v) (T : Type w)
    (Base : AmortizedData Op S) where
  exec' : Op → List T → T
  inv' : T → Prop
  cost' : Op → List T → ℕ
  U' : Op → List T → ℝ
  hom : T → S
  exec'_hom : ∀ {f ts}, (∀ s ∈ ts, inv' s) → ts.length = Base.arity f →
    hom (exec' f ts) = Base.exec f (ts.map hom)
  inv_exec' : ∀ {f ss}, (∀ s ∈ ss, inv' s) → ss.length = Base.arity f →
    inv' (exec' f ss)
  inv_hom : ∀ {t}, inv' t → Base.inv (hom t)
  cost'_hom : ∀ {f ts}, (∀ s ∈ ts, inv' s) → ts.length = Base.arity f →
    cost' f ts = Base.cost f (ts.map hom)
  U'_hom : ∀ {f ts}, (∀ s ∈ ts, inv' s) → ts.length = Base.arity f →
    U' f ts = Base.U f (ts.map hom)

/-- The amortized structure on `T` obtained from
`Tr : AmortizedTransfer Op S T Base`: its arity is `Base.arity`, its
execution, invariant, cost, and bound are `Tr.exec'`, `Tr.inv'`,
`Tr.cost'`, and `Tr.U'`, and its potential is
`fun t => Base.Phi (Tr.hom t)`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`, the `Amortized2` sublocale.) -/
def amortizedTransfer {Op : Type u} {S : Type v} {T : Type w} {Base : AmortizedData Op S}
    (Tr : AmortizedTransfer Op S T Base) : AmortizedData Op T where
  arity := Base.arity
  exec := Tr.exec'
  inv := Tr.inv'
  cost := Tr.cost'
  Phi := fun t => Base.Phi (Tr.hom t)
  U := Tr.U'
  inv_exec := Tr.inv_exec'
  ppos := by
    intro s hs
    exact Base.ppos (Tr.inv_hom hs)
  U_bound := by
    intro f ss hall hlen
    have hA := Base.U_bound (f := f) (ss := ss.map Tr.hom)
      (by intro s hs
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
          exact Tr.inv_hom (hall t ht))
      (by rw [List.length_map]; exact hlen)
    have hcost := Tr.cost'_hom hall hlen
    have hU := Tr.U'_hom hall hlen
    have hexec := Tr.exec'_hom hall hlen
    have hmap : (ss.map (fun t => Base.Phi (Tr.hom t))) =
        (ss.map Tr.hom).map Base.Phi := by rw [List.map_map]; rfl
    change (Tr.cost' f ss : ℝ) + Base.Phi (Tr.hom (Tr.exec' f ss)) -
        (ss.map (fun t => Base.Phi (Tr.hom t))).sum ≤ Tr.U' f ss
    rw [hcost, hU, hmap, hexec]
    exact hA


end Amortized

end Cslib.Algorithms.Lean
