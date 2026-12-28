/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.Fagin.Sentence
public import CSLibExt.Complexity.KeyTheorems.Fagin.Tableau

/-!
# What the tableau sentence says

Machine-free statement of the tableau that the sentence `Sentence.Data.tableau` describes: the
first row holds the canonical encoding of the graph, a separator and certificate bits on the
input stack (`Data.inRow`), every row follows from the previous one by the situation tables
(`Data.StepD`), and the last row accepts (`Data.TabOK`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin

namespace Sentence

/-- **Horner evaluation.** For coefficients $c_0, \dots, c_r$ (lowest degree first) and a natural
number $x$, the value $c_0 + x (c_1 + x (\dots + x\, c_r))$, and $0$ for no coefficients. -/
def hornerVal : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, x => c + x * hornerVal cs x

namespace Data

variable (D : Data)

/-- **Table-driven row update.** For tableau data, a stack cap $H$, a situation $i$, an old row and
a stack $s$, writing $p$ and $c$ for the numbers of symbols that $i$ pushes on and consumes from
$s$: the new cell at depth $j$ is the pushed symbol $j$ if $j < p$; the old cell at depth
$j - p + c$ if $j < (H - \max(p, c)) + p$, with truncated subtraction; and the empty code otherwise.
-/
def tabRowD (H i : ℕ) (old : ℕ → ℕ → ℕ) (s j : ℕ) : ℕ :=
  if j < D.pl i s then D.pu i s j
  else if j < H - max (D.pl i s) (D.cn i s) + D.pl i s then old s (j - D.pl i s + D.cn i s)
  else 0

/-- **Step constraint of a tableau.** For tableau data, a stack cap $H$, label codes and cell codes,
row $t + 1$ follows from row $t$: for every situation $i$ whose label/state code is that of row $t$
and whose window codes are the cells of row $t$ below the window depth, the label/state code of row
$t + 1$ is the next one of $i$ and every cell of row $t + 1$ at a stack below $K$ and depth below
$H$ is the table-driven row update of $i$ applied to row $t$. -/
def StepD (H : ℕ) (lab : ℕ → ℕ) (cell : ℕ → ℕ → ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ i < D.N, D.la i = lab t → (∀ s < D.KK, ∀ r < D.d, D.wa i s r = cell t s r) →
    lab (t + 1) = D.na i ∧ ∀ s < D.KK, ∀ j < H, cell (t + 1) s j = D.tabRowD H i (cell t) s j

/-- **Input-stack codes of the first row.** For tableau data, a graph $(n, t)$, a certificate $y$
and a depth $j$, with $b$ the number of binary digits of $n$ and $X = 2b + 1 + 3|t|$: the code of
bit $j$ of the canonical encoding of $(n, t)$ if $j < X$; the code of the separator if $j = X$; the
code of the certificate bit $j - X - 1$ of $y$ if there is one; and the empty code otherwise. -/
def inRow (n : ℕ) (t y : List Bool) (j : ℕ) : ℕ :=
  if j < 2 * n.size + 1 + 3 * t.length then D.cBit ((Tableau.xLayout n t j).getD false)
  else if j = 2 * n.size + 1 + 3 * t.length then D.cSep
  else (y[j - (2 * n.size + 1 + 3 * t.length) - 1]?).elim 0 D.cY

/-- **An accepting tableau.** For tableau data, a graph $(n, t)$, a certificate $y$, label codes,
cell codes, a number $T$ of steps and a stack cap $H$: row $0$ has the initial label/state code, the
input-stack codes of the first row on the input stack and empty cells elsewhere; every row up to $T$
follows from the previous one by the step constraint; row $T$ has the accepting label/state code and
the accept symbol on top of the output stack; and in rows up to $T$ every label code is below $A_0$
and every cell code at a stack below $K$ and depth below $H$ is below $g$. -/
structure TabOK (n : ℕ) (t y : List Bool) (lab : ℕ → ℕ) (cell : ℕ → ℕ → ℕ → ℕ) (T H : ℕ) :
    Prop where
  init_lab : lab 0 = D.uInit
  init_cell : ∀ s < D.KK, ∀ j < H, cell 0 s j = if s = D.sIn then D.inRow n t y j else 0
  step : ∀ t' < T, D.StepD H lab cell t'
  acc_lab : lab T = D.uAcc
  acc_cell : cell T D.sOut 0 = D.cAcc
  lab_lt : ∀ t' ≤ T, lab t' < D.A0
  cell_lt : ∀ t' ≤ T, ∀ s < D.KK, ∀ j < H, cell t' s j < D.g

end Data

end Sentence

end MetaMathlibExt.Complexity.KeyTheorems.Fagin
