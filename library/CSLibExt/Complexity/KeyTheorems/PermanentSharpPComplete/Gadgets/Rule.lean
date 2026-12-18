/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-!
# The grid rule of Valiant's reduction

The zero-one matrix of the reduction from a dense CNF formula as a grid rule (see
`MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid`). Each cell holds nine fixed
vertices and four ladders. Offset kinds: `0` the clause vertex `ρ` (the clause head in column
`0`, the variable hub in row `0`), `1` and `2` the true and false path vertices of a variable,
`3, …, 6` the exclusive-or gadget, `7, 8` an all-ones two-vertex block, and `9 + 2 e`, `10 + 2 e`
the two ladders realising the edge of weight `-1` number `e` of the gadget.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

open Grid Cslib.Complexity.DenseSAT

/-- **Active vertices.** Consider a vertex of kind $\kappa$ in a cell whose slot is $\sigma$ (empty,
or holding a positive or a negative literal), with flags saying whether the cell lies in row $0$
and whether it lies in column $0$. The vertex is active when $\kappa = 0$ and the cell is not
cell $(0, 0)$; or $\kappa \in \{1, 2\}$ and the cell lies neither in row $0$ nor in column $0$;
or $3 \le \kappa \le 12$ and $\sigma$ holds a literal. -/
def activeKind (sl : Option Bool) (r0 s0 : Bool) (κ : Fin 14) : Prop :=
  (κ = 0 ∧ ¬ (r0 = true ∧ s0 = true)) ∨ ((κ = 1 ∨ κ = 2) ∧ r0 = false ∧ s0 = false) ∨
    (3 ≤ κ ∧ κ ≤ 12 ∧ sl.isSome)

instance (sl : Option Bool) (r0 s0 : Bool) (κ : Fin 14) : Decidable (activeKind sl r0 s0 κ) := by
  unfold activeKind; infer_instance

/-- **Self-loops.** Consider a vertex of kind $\kappa$ in a cell whose slot is $\sigma$, with flags
saying whether the cell lies in row $0$, in column $0$ and in the last column. The vertex carries
a self-loop when it is not active; or $\kappa = 0$ and the cell lies in column $0$ but neither in
row $0$ nor in the last column; or $\kappa = 0$, the cell lies neither in row $0$ nor in column
$0$ and $\sigma$ holds a literal; or $\kappa \in \{1, 2\}$ and the cell lies neither in row $0$
nor in column $0$; or $\kappa \in \{4, 5, 7, 8, \dots, 12\}$ and $\sigma$ holds a literal. -/
def selfLoop (sl : Option Bool) (r0 s0 sLast : Bool) (κ : Fin 14) : Prop :=
  ¬ activeKind sl r0 s0 κ ∨ (κ = 0 ∧ r0 = false ∧ s0 = true ∧ sLast = false) ∨
    (κ = 0 ∧ r0 = false ∧ s0 = false ∧ sl.isSome) ∨
    ((κ = 1 ∨ κ = 2) ∧ r0 = false ∧ s0 = false) ∨
    ((κ = 4 ∨ κ = 5 ∨ (7 ≤ κ ∧ κ ≤ 12)) ∧ sl.isSome)

instance (sl : Option Bool) (r0 s0 sLast : Bool) (κ : Fin 14) :
    Decidable (selfLoop sl r0 s0 sLast κ) := by
  unfold selfLoop; infer_instance

/-- **Edges other than self-loops.** The rule decides whether there is an edge from a vertex of
kind $\kappa$ with ladder index $j$ in cell $(r, s)$, whose slot is $\sigma$, to a vertex of kind
$\kappa'$ with ladder index $j'$ in cell $(r', s')$, whose slot is $\sigma'$. It sees the pairs
$(r, r')$, $(s, s')$ and $(j, j')$ only through their comparison features: whether the second
coordinate is smaller than, equal to or the successor of the first, and whether each coordinate
is the first or the last one. There is such an edge exactly in the following cases, where "the
same literal cell" means $(r', s') = (r, s)$ with $\sigma$ holding a literal.
* $\kappa = 0$, $r \ne 0$, $r' = r$, and either $\kappa' = 0$, $s' = s + 1$ and $\sigma'$ is
  empty; or $\kappa' = 0$, $s' < s$, and either $s' = 0$ and $s$ is not the last column or
  $\sigma'$ holds a literal; or $\kappa' = 3$, $s' = s + 1$ and $\sigma'$ holds a literal.
* $\kappa = 0$, $r = 0$, $s \ne 0$, $r' = 1$, $s' = s$, and either $\kappa' = 1$ and $\sigma'$
  does not hold a positive literal; or $\kappa' = 2$ and $\sigma'$ does not hold a negative
  literal; or $\kappa' = 6$ and $\sigma'$ holds a literal.
* $\kappa = 1$ (respectively $2$), $r \ne 0$, $s \ne 0$, $s' = s$, and either $r' = r + 1$,
  $\kappa' = \kappa$ and $\sigma'$ does not hold a positive (respectively negative) literal; or
  $r$ is the last row, $r' = 0$ and $\kappa' = 0$; or $r' = r + 1$, $\kappa' = 6$ and $\sigma'$
  holds a positive (respectively negative) literal.
* $\kappa = 3$, $(r', s') = (r, s)$, and either $\kappa' = 5$ and $\sigma$ holds a literal; or
  $\kappa' = 1$ and $\sigma$ holds a positive literal; or $\kappa' = 2$ and $\sigma$ holds a
  negative literal.
* In the same literal cell, the kind pairs $\kappa \to \kappa'$: $4 \to 3$, $4 \to 5$, $4 \to 9$
  with $j' = 0$; $5 \to 3$, $5 \to 6$, $5 \to 11$ with $j' = 0$; $6 \to 4$, $6 \to 0$; $7 \to 8$;
  $8 \to 7$; $9 \to 6$, $9 \to 9$ with $j' = j + 1$, $9 \to 10$ with $j' = j$ and $j$ not the
  last ladder index; $10 \to 9$ with $j' = j + 1$; $11 \to 4$, $11 \to 11$ with $j' = j + 1$,
  $11 \to 12$ with $j' = j$ and $j$ not the last ladder index; $12 \to 11$ with $j' = j + 1$.

Kinds above $12$ have no such edges. -/
def edgeRule (sl sl' : Option Bool) (fr fs : Feat) (κ' : Fin 14) (fj : Feat) : ℕ → Bool
  -- clause vertex, clause head or variable hub
  | 0 =>
    -- clause ring edge into an empty slot, clause back edges, port into the gadget
    decide (fr.first = false ∧ fr.eq = true ∧
      ((κ' = 0 ∧ fs.succ = true ∧ sl' = none) ∨
        (κ' = 0 ∧ fs.lt = true ∧ ((fs.first' = true ∧ fs.last = false) ∨ sl'.isSome)) ∨
        (κ' = 3 ∧ fs.succ = true ∧ sl'.isSome))) ||
    -- variable hub: first edges of the two paths, port into the gadget
    decide (fr.first = true ∧ fs.first = false ∧ fr.succ = true ∧ fs.eq = true ∧
      ((κ' = 1 ∧ sl' ≠ some true) ∨ (κ' = 2 ∧ sl' ≠ some false) ∨ (κ' = 6 ∧ sl'.isSome)))
  -- true path
  | 1 => decide (fr.first = false ∧ fs.first = false ∧ fs.eq = true ∧
      ((fr.succ = true ∧ κ' = 1 ∧ sl' ≠ some true) ∨
        (fr.last = true ∧ fr.first' = true ∧ κ' = 0) ∨
        (fr.succ = true ∧ κ' = 6 ∧ sl' = some true)))
  -- false path
  | 2 => decide (fr.first = false ∧ fs.first = false ∧ fs.eq = true ∧
      ((fr.succ = true ∧ κ' = 2 ∧ sl' ≠ some false) ∨
        (fr.last = true ∧ fr.first' = true ∧ κ' = 0) ∨
        (fr.succ = true ∧ κ' = 6 ∧ sl' = some false)))
  -- gadget vertex `0`: to gadget vertex `2` and to the path vertex of its literal
  | 3 => decide (fr.eq = true ∧ fs.eq = true ∧
      ((κ' = 5 ∧ sl.isSome) ∨ (κ' = 1 ∧ sl = some true) ∨ (κ' = 2 ∧ sl = some false)))
  -- gadget vertex `1`: to gadget vertices `0`, `2` and the first vertex of ladder `0`
  | 4 => decide (fr.eq = true ∧ fs.eq = true ∧ sl.isSome ∧
      (κ' = 3 ∨ κ' = 5 ∨ (κ' = 9 ∧ fj.first' = true)))
  -- gadget vertex `2`: to gadget vertices `0`, `3` and the first vertex of ladder `1`
  | 5 => decide (fr.eq = true ∧ fs.eq = true ∧ sl.isSome ∧
      (κ' = 3 ∨ κ' = 6 ∨ (κ' = 11 ∧ fj.first' = true)))
  -- gadget vertex `3`: to gadget vertex `1` and to the clause vertex
  | 6 => decide (fr.eq = true ∧ fs.eq = true ∧ sl.isSome ∧ (κ' = 4 ∨ κ' = 0))
  -- the all-ones two-vertex block
  | 7 => decide (fr.eq = true ∧ fs.eq = true ∧ sl.isSome ∧ κ' = 8)
  | 8 => decide (fr.eq = true ∧ fs.eq = true ∧ sl.isSome ∧ κ' = 7)
  -- ladder `0`, from gadget vertex `1` to gadget vertex `3`
  | 9 => decide (fr.eq = true ∧ fs.eq = true ∧ sl.isSome ∧
      (κ' = 6 ∨ (κ' = 9 ∧ fj.succ = true) ∨ (κ' = 10 ∧ fj.eq = true ∧ fj.last = false)))
  | 10 => decide (fr.eq = true ∧ fs.eq = true ∧ sl.isSome ∧ κ' = 9 ∧ fj.succ = true)
  -- ladder `1`, from gadget vertex `2` to gadget vertex `1`
  | 11 => decide (fr.eq = true ∧ fs.eq = true ∧ sl.isSome ∧
      (κ' = 4 ∨ (κ' = 11 ∧ fj.succ = true) ∨ (κ' = 12 ∧ fj.eq = true ∧ fj.last = false)))
  | 12 => decide (fr.eq = true ∧ fs.eq = true ∧ sl.isSome ∧ κ' = 11 ∧ fj.succ = true)
  | _ => false

/-- **The entry rule of the reduction.** The entry from a vertex of kind $\kappa$ with ladder
index $j$ in cell $(r, s)$, whose slot is $\sigma$, to a vertex of kind $\kappa'$ with ladder index
$j'$ in cell $(r', s')$, whose slot is $\sigma'$, is true when the two vertices coincide
($r' = r$, $s' = s$, $\kappa' = \kappa$ and $j' = j$) and the vertex carries a self-loop, or when
the rule for edges other than self-loops gives an edge. As there, the rule sees the pairs
$(r, r')$, $(s, s')$ and $(j, j')$ only through their comparison features. -/
def valRule (sl sl' : Option Bool) (fr fs : Feat) (κ κ' : Fin 14) (fj : Feat) : Bool :=
  decide (fr.eq = true ∧ fs.eq = true ∧ κ = κ' ∧ fj.eq = true ∧
      selfLoop sl fr.first fs.first fs.last κ) ||
    edgeRule sl sl' fr fs κ' fj κ

/-- **The grid rule of Valiant's reduction.** The grid rule with $9$ fixed vertices and $4$ ladders
per cell whose entry rule is the entry rule of the reduction: for a dense CNF formula with $m$
clauses over $V$ variables and ladder length $k$, it describes a zero-one matrix on
$(m + 1)(V + 1)(9 + 4k)$ vertices, grouped into the cells $(r, s)$ with $r \le m$ and $s \le V$,
where cell $(r, s)$ with $r, s \ge 1$ carries slot $s - 1$ of clause $r - 1$. -/
def valiantRule : GridRule where
  B₀ := 9
  B₁ := 4
  rule := valRule

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
