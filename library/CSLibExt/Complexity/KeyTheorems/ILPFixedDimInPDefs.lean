/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integer linear programming in fixed dimension: the decision problem

Source:
H. W. Lenstra Jr., "Integer programming with a fixed number of variables", Mathematics of
Operations Research 8 (1983), 538-548.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-!
# Integer linear programming in fixed dimension: the decision problem

The instance is a constraint matrix `A` and right-hand side `b` with integer entries encoded as
`(magnitude, sign)` pairs, and the question is whether some integer vector `x` of length `d`
satisfies `A x ≤ b`. Besides the decision problem `ilpFixedDec`, this module names the parts of
its acceptance condition: validity of the instance (`Valid`), satisfaction of the constraints
(`Sat`) and feasibility (`Feas`).
-/

/-- **Integer from magnitude and sign.** A pair $(n, s)$ of a natural number $n$ and a Boolean
sign $s$ decodes to the integer $n$ if $s$ is true and to $-n$ if $s$ is false. -/
def decodeIntILP (p : ℕ × Bool) : ℤ :=
  if p.2 then (p.1 : ℤ) else -(p.1 : ℤ)

open Classical in
/-- **Integer linear-programming feasibility in fixed dimension.** For a natural number $d$, this
decision problem accepts a bitstring $x$ exactly when $x$ decodes, under the canonical bitstring
decoding, to a pair $(A, b)$ such that $A$ is a list of rows, each a list of exactly $d$ integers,
$b$ is a list of integers with as many entries as $A$ has rows, and there is an integer vector
$y \in \mathbb{Z}^d$ with $\sum_{j < d} A_{rj} y_j \le b_r$ for every row index $r$. Each integer
entry is given as a pair $(n, s)$ of a natural number and a sign, standing for $n$ if $s$ is true
and $-n$ otherwise. Every other bitstring is rejected. -/
noncomputable def ilpFixedDec (d : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := List (List (ℕ × Bool)) × List (ℕ × Bool)) x with
  | some i => decide (
      (∀ row ∈ i.1, row.length = d) ∧ i.2.length = i.1.length ∧
      ∃ x : List ℤ, x.length = d ∧
        ∀ r < i.1.length,
          (Finset.range d).sum (fun j =>
            decodeIntILP ((i.1.getD r []).getD j (0, true)) * x.getD j 0) ≤
              decodeIntILP (i.2.getD r (0, true)))
  | none => false

/-! ### Instances, validity and feasibility -/

/-- **Instance of integer linear programming.** A pair $(A, b)$ of a list $A$ of rows, each a list
of pairs of a natural number and a sign, and a list $b$ of such pairs. The pair $(m, s)$ stands for
the integer $m$ if $s$ is true and for $-m$ if $s$ is false. -/
abbrev Inst := List (List (ℕ × Bool)) × List (ℕ × Bool)

/-- **Entry of the constraint matrix.** For an instance $(A, b)$ and natural numbers $r, j$, the
integer $A_{rj}$ decoded from the $j$-th pair of the $r$-th row of $A$, both counted from $0$, and
$0$ when there is no such pair. -/
def ent (i : Inst) (r j : ℕ) : ℤ := decodeIntILP ((i.1.getD r []).getD j (0, true))

/-- **Right-hand side.** For an instance $(A, b)$ and a natural number $r$, the integer $b_r$
decoded from the $r$-th pair of $b$, counted from $0$, and $0$ when there is no such pair. -/
def rhs (i : Inst) (r : ℕ) : ℤ := decodeIntILP (i.2.getD r (0, true))

/-- **Validity in a dimension.** For a natural number $d$, an instance $(A, b)$ is valid in
dimension $d$ when every row of $A$ has exactly $d$ entries and $b$ has as many entries as $A$ has
rows. -/
def Valid (d : ℕ) (i : Inst) : Prop :=
  (∀ row ∈ i.1, row.length = d) ∧ i.2.length = i.1.length

/-- **Satisfied constraints.** For a natural number $d$, an instance $(A, b)$ whose matrix $A$ has
$m$ rows and a list $x$ of integers, the proposition that $\sum_{j < d} A_{rj} x_j \le b_r$ for
every $r < m$, where missing entries of $A$, $b$ and $x$ count as $0$. -/
def Sat (d : ℕ) (i : Inst) (x : List ℤ) : Prop :=
  ∀ r < i.1.length, (Finset.range d).sum (fun j => ent i r j * x.getD j 0) ≤ rhs i r

/-- **Feasibility in a dimension.** For a natural number $d$, an instance $(A, b)$ is feasible in
dimension $d$ when some list $x$ of exactly $d$ integers satisfies $\sum_{j < d} A_{rj} x_j \le b_r$
for every row $r$ of $A$, where missing entries of $A$ and $b$ count as $0$. -/
def Feas (d : ℕ) (i : Inst) : Prop := ∃ x : List ℤ, x.length = d ∧ Sat d i x

/-- **Accepted bitstrings.** For a natural number $d$, the decision problem `ilpFixedDec d` accepts
a bitstring exactly when the bitstring decodes to an instance that is valid and feasible in
dimension $d$. -/
theorem ilpFixedDec_eq_true_iff (d : ℕ) (x : List Bool) :
    ilpFixedDec d x = true ↔
      ∃ i, BitstringEncoding.bitDecode (α := Inst) x = some i ∧ Valid d i ∧ Feas d i := by
  unfold ilpFixedDec
  cases BitstringEncoding.bitDecode (α := Inst) x with
  | none => simp
  | some i =>
    simp only [decide_eq_true_eq, Option.some.injEq, exists_eq_left', Valid, Feas, Sat, ent, rhs,
      and_assoc]

end MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP
