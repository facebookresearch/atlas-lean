/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Bounds.Basic
public import CSLibExt.Computability.Languages.ProjectedParseTripletSeparatorSignatures

/-!
# Sethi–Ullman numbering for spill-free binary expressions

A leaf loads one value. A binary instruction consumes two live operands and leaves its result
in one of their registers. Either subtree can run first, but it must finish before the other
starts. Values already held by the caller remain live throughout. Stack positions below model
live registers, not extra storage in memory.
-/

@[expose] public section

namespace Cslib.Languages.SethiUllman

variable {A B V : Type*}

/-- **Binary expression trees.** Leaves name input values; internal nodes name operations
and distinguish their left and right operands. Each occurrence is evaluated separately.

Source: Hackl, Heuberger and Prodinger, [§2, p. 4](https://arxiv.org/pdf/1602.06200v2#page=4),
for data leaves and operator-labeled internal nodes. -/
abbrev Expr (A B : Type*) := ParseSeparator.Tree B A

deriving instance Repr, DecidableEq for ParseSeparator.Tree

/-- A single occurrence of an input operand. -/
@[match_pattern] abbrev Expr.leaf (input : A) : Expr A B := ParseSeparator.Tree.leaf input

/-- Apply the operator to the left and right expression values. -/
@[match_pattern] abbrev Expr.node (op : B) (left right : Expr A B) : Expr A B :=
  ParseSeparator.Tree.fork op left right

/-- **Ordered expression value.** Interpret each input and operation in a value type,
applying operations in source operand order without assuming commutativity.

Source: Hackl et al., [§2, p. 4](https://arxiv.org/pdf/1602.06200v2#page=4), for binary
expressions; arbitrary interpretations with ordered operands are used here. -/
def Expr.eval (input : A → V) (applyOp : B → V → V → V) : Expr A B → V
  | .leaf a => input a
  | .fork b l r => applyOp b (Expr.eval input applyOp l) (Expr.eval input applyOp r)

/-- **Subtree-contiguous evaluation plans.** A plan decorates every binary operation with
its execution order. The arguments of both binary constructors remain in source order.
Neither recomputation nor spilling is an instruction in these plans.

Source: Hackl et al., [§2, p. 4](https://arxiv.org/pdf/1602.06200v2#page=4), for the binary
register-function setting. The plan language formalizes the restricted orders used here. -/
inductive Plan (A B : Type*) where
  /-- Evaluate a leaf by loading it. -/
  | load (a : A)
  /-- Evaluate the left subtree before the right subtree. -/
  | leftFirst (op : B) (left right : Plan A B)
  /-- Evaluate the right subtree before the left subtree. -/
  | rightFirst (op : B) (left right : Plan A B)
  deriving Repr, DecidableEq

/-- **Source expression of an evaluation plan.** Erase execution-order choices without
reordering the operands of any operator. Equality of source expressions specifies which
plans compete for the same input tree.

Source: Hackl et al., [§2, p. 4](https://arxiv.org/pdf/1602.06200v2#page=4), for expression
trees; order erasure is part of the formalization here. -/
def Plan.source : Plan A B → Expr A B
  | .load a => .leaf a
  | .leftFirst b l r | .rightFirst b l r => .node b l.source r.source

/-- **Spill-free instructions on live values.** A load needs a free register. A binary
instruction consumes the top two values and writes one value back; its order flag is true
when the right operand was evaluated first. No additional result register is reserved.

Source: Hackl et al., [§2, p. 4](https://arxiv.org/pdf/1602.06200v2#page=4), for the register
interpretation. These instructions specify the cost and operand conventions used here. -/
inductive Instr (A B : Type*) where
  /-- Allocate a free register for the input value. -/
  | load (a : A)
  /-- Replace two live operands by one result. -/
  | combine (op : B) (rightFirst : Bool)
  deriving Repr, DecidableEq

/-- **Instructions emitted for a plan.** Emit the first child's entire program, then the
second child's program, then one operator instruction in the specified operand order.

Source: Hackl et al., [§2, p. 4](https://arxiv.org/pdf/1602.06200v2#page=4), for the tree
evaluation model; this translation keeps operand order explicit. -/
def Plan.code : Plan A B → List (Instr A B)
  | .load a => [.load a]
  | .leftFirst b l r => l.code ++ r.code ++ [.combine b false]
  | .rightFirst b l r => r.code ++ l.code ++ [.combine b true]

/-- **Bounded execution without spilling.** The list head is the newest live value. Loads
fail when all registers are occupied; binary operations fail on fewer than two operands.
An initially over-capacity stack fails, even with empty code. Otherwise a combine reuses
an operand register and leaves older values unchanged.

Source: Hackl et al., [§2, p. 4](https://arxiv.org/pdf/1602.06200v2#page=4), for register
requirements. The capacity check and this executable semantics are specified here. -/
def run (input : A → V) (applyOp : B → V → V → V) (cap : ℕ) :
    List (Instr A B) → List V → Option (List V)
  | [], s => if s.length ≤ cap then some s else none
  | .load a :: p, s => if s.length < cap then run input applyOp cap p (input a :: s) else none
  | .combine b flag :: p, x :: y :: s =>
    if s.length + 2 ≤ cap then
      run input applyOp cap p ((if flag then applyOp b x y else applyOp b y x) :: s) else none
  | .combine _ _ :: _, _ => none

private theorem run_overfull (f : A → V) (g : B → V → V → V) (n : ℕ) (p : List (Instr A B))
    (s : List V) (h : n < s.length) : run f g n p s = none := by
  cases p with
  | nil => simp [run, Nat.not_le.mpr h]
  | cons op p => cases op with
    | load a => simp [run, Nat.not_lt.mpr h.le]
    | combine b flag => cases s with
      | nil => rfl
      | cons x xs => cases xs with
        | nil => rfl
        | cons y ys =>
          have no : ¬ ys.length + 2 ≤ n := by simpa using Nat.not_le.mpr h
          simp only [run, ite_eq_right no]

private theorem run_append (f : A → V) (g : B → V → V → V) (n : ℕ) (p q : List (Instr A B))
    (s : List V) : run f g n (p ++ q) s = (run f g n p s).bind (run f g n q) := by
  induction p generalizing s with
  | nil =>
    simp only [List.nil_append, run]; split
    · rfl
    · exact run_overfull f g n q s (by omega)
  | cons h p ih =>
    cases h with
    | load a => simp only [List.cons_append, run]; split <;> simp [ih]
    | combine b flag => cases s with
      | nil => rfl
      | cons x xs => cases xs with
        | nil => rfl
        | cons y ys => simp only [List.cons_append, run]; split <;> simp [ih]

/-- **Peak additional registers of a fixed plan.** The first subtree runs alone; its result
then occupies one register throughout the second. Count the greater of these two demands,
using one register for a leaf.

Source: Hackl et al., [§2, p. 4](https://arxiv.org/pdf/1602.06200v2#page=4), for the register
function. The fixed-order peak and its exact execution meaning are proved here. -/
def Plan.peak : Plan A B → ℕ
  | .load _ => 1
  | .leftFirst _ l r => max l.peak (r.peak + 1)
  | .rightFirst _ l r => max r.peak (l.peak + 1)

private theorem peak_pos (p : Plan A B) : 0 < p.peak := by cases p <;> simp [Plan.peak]

/-- **Exact execution threshold of a fixed plan.** With an arbitrary live register suffix,
the compiled code succeeds exactly at capacities at least the suffix length plus the plan
peak. On success it puts the expression's value above the unchanged suffix.

Source: Hackl et al., [§2, p. 4](https://arxiv.org/pdf/1602.06200v2#page=4), for the register
interpretation. This bounded execution and value-preservation theorem is proved here. -/
theorem Plan.run_code (p : Plan A B) (f : A → V) (g : B → V → V → V) (n : ℕ) (s : List V) :
    run f g n p.code s = if s.length + p.peak ≤ n then some (p.source.eval f g :: s) else none := by
  induction p generalizing s with
  | load a =>
    simp only [Plan.code, run, List.length_cons, Plan.peak, Plan.source, Expr.eval]
    split_ifs <;> first | rfl | omega
  | leftFirst b l r il ir =>
    simp only [Plan.code, List.append_assoc, run_append, il, Plan.peak, Plan.source, Expr.eval]
    split <;> simp only [Option.bind_some, Option.bind_none, ir, List.length_cons]
    all_goals have pos := peak_pos r
    all_goals split_ifs <;> simp_all [run] <;> omega
  | rightFirst b l r il ir =>
    simp only [Plan.code, List.append_assoc, run_append, ir, Plan.peak, Plan.source, Expr.eval]
    split <;> simp only [Option.bind_some, Option.bind_none, il, List.length_cons]
    all_goals have pos := peak_pos l
    all_goals split_ifs <;> simp_all [run] <;> omega

/-- **One-based Sethi–Ullman register requirement.** A leaf requires one register. A node
with equal child requirements needs one extra; otherwise it needs their maximum.

Source: Hackl, Heuberger and Prodinger, [§2, p. 4](https://arxiv.org/pdf/1602.06200v2#page=4),
for the recurrence with leaves numbered zero; Brandenberger, Devroye and Reddad,
[§1, p. 1](https://arxiv.org/pdf/2010.08613v1#page=1), for the one-register shift. -/
def Expr.need : Expr A B → ℕ
  | .leaf _ => 1
  | .fork _ l r => if Expr.need l = Expr.need r then Expr.need l + 1
      else max (Expr.need l) (Expr.need r)

/-- **Evaluate the higher-need subtree first.** Choose left first on ties. A right-first
plan still supplies the two values to the source operator in left–right order.

Source: Brandenberger, Devroye and Reddad, [§1, p. 1](https://arxiv.org/pdf/2010.08613v1#page=1),
for the register interpretation; this plan witnesses optimality for the model here. -/
def Expr.schedule : Expr A B → Plan A B
  | .leaf a => .load a
  | .fork b l r =>
      if Expr.need r ≤ Expr.need l then .leftFirst b (Expr.schedule l) (Expr.schedule r)
      else .rightFirst b (Expr.schedule l) (Expr.schedule r)

/-- **The selected plan preserves the input tree and attains its register label.**
Ignoring the evaluation-order flags recovers the same expression. The peak additional
register count of the selected plan is exactly its one-based register requirement.

Source: Hackl et al., [§2, p. 4](https://arxiv.org/pdf/1602.06200v2#page=4), for the
binary register recurrence. The simultaneous source and peak equalities are proved here. -/
theorem Expr.schedule_spec (t : Expr A B) : t.schedule.source = t ∧ t.schedule.peak = t.need := by
  induction t with
  | leaf a => exact ⟨rfl, rfl⟩
  | fork b l r il ir =>
    simp only [Expr.schedule, Expr.need]; split <;>
      simp only [Plan.source, Plan.peak, il.1, ir.1, il.2, ir.2, true_and] <;> split <;> omega

/-- **No valid child order beats the expression’s register requirement.** Any plan for
a given tree needs at least the one-based register label, irrespective of choices at the
root and at its descendants.

Source: Hackl et al., [§2, p. 4](https://arxiv.org/pdf/1602.06200v2#page=4), for register
minimality; the bound quantifies over the subtree-contiguous plans specified here. -/
theorem Plan.need_le_peak (p : Plan A B) : p.source.need ≤ p.peak := by
  induction p with
  | load => rfl
  | leftFirst b l r il ir => simp only [Plan.source, Expr.need, Plan.peak]; split <;> omega
  | rightFirst b l r il ir => simp only [Plan.source, Expr.need, Plan.peak]; split <;> omega

/-- **Exact capacity for evaluating a binary expression.** There exists a subtree-contiguous
plan for `t` that returns its source value and preserves every preexisting live register if
and only if the total capacity is at least the number of preexisting values plus the
register label.
The result holds for arbitrary, possibly noncommutative binary operations.

Source: Brandenberger et al., [§1, p. 1](https://arxiv.org/pdf/2010.08613v1#page=1), for the
one-based minimum-register interpretation; the bounded execution equivalence is proved here. -/
theorem exists_plan_run_iff (t : Expr A B) (f : A → V) (g : B → V → V → V) (n : ℕ) (s : List V) :
    (∃ p : Plan A B, p.source = t ∧ run f g n p.code s = some (t.eval f g :: s)) ↔
      s.length + t.need ≤ n := by
  constructor
  · rintro ⟨p, rfl, ok⟩
    rw [p.run_code] at ok
    split at ok
    · have := p.need_le_peak; omega
    · contradiction
  · intro hn
    obtain ⟨same, best⟩ := t.schedule_spec
    exact ⟨t.schedule, same, by rw [Plan.run_code, same, best, ite_eq_left hn]⟩

/-- **When is left-first optimal at one binary node?** With optimal child plans fixed,
left-first attains the minimum exactly when the left child needs at least as many
registers as the right. Thus the choice is forced for unequal labels and ties allow either
order, independently of the operator’s semantics.

Source: Hackl et al., [§2, p. 4](https://arxiv.org/pdf/1602.06200v2#page=4), for the
binary register recurrence. The order comparison follows here for the specified machine. -/
theorem optimal_child_orders (b : B) (l r : Expr A B) :
    ((Plan.leftFirst b l.schedule r.schedule).peak = (Expr.node b l r).need ↔ r.need ≤ l.need) ∧
    ((Plan.rightFirst b l.schedule r.schedule).peak = (Expr.node b l r).need ↔
      l.need ≤ r.need) := by
  simp only [Plan.peak, Expr.need, l.schedule_spec.2, r.schedule_spec.2]
  split <;> omega

end Cslib.Languages.SethiUllman
