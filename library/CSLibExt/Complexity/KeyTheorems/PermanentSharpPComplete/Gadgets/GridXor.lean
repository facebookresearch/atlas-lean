/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.GridLadderStage
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.XorFamily
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.Count

/-!
# The exclusive-or gadgets of the grid

After the ladders are eliminated, every literal cell carries the exclusive-or gadget on its
offsets `3, …, 6`, coupling the clause edge `ρ (r, s - 1) → ρ (r, s)` with the edge into the path
vertex of the literal. Literal cells are indexed by `(i, j) ∈ litCells φ V`, clause `i` and slot
`j`, which is grid cell `(i + 1, j + 1)`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

open Grid Cslib.Complexity.DenseSAT
open Cslib.Complexity.CountingCookLevin (satCount)

variable {R : Type*} [CommRing R]

/-- **The grid matrix with its ladders eliminated.** For a dense CNF formula $\varphi$ and $m, V, k
\in \mathbb{N}$, the matrix obtained from the grid matrix when, for every cell $(r, s)$ that holds a
literal, the vertices of the four ladders of the cell (the offsets $(\ell, j)$ with $\ell < 4$, $j <
k$) are isolated (their rows and columns become those of the identity matrix) and $2^k - 1$ is added
to the entry from fixed vertex $4$ to fixed vertex $6$ and to the entry from fixed vertex $5$ to
fixed vertex $4$ of the cell. -/
def gridInt (φ : CNF) (m V k : ℕ) : Matrix (Vtx m V k) (Vtx m V k) R :=
  ladderFamilyResult (gridMat φ m V k) (gridLv φ) k gridLp gridLq (gridLadders φ m V)

-- The grid row of clause $i$: row $i + 1$, reduced modulo $m + 1$.
def rowOf (m : ℕ) (i : ℕ) : Fin (m + 1) := Fin.ofNat (m + 1) (i + 1)

-- The grid column of slot $j$: column $j + 1$, reduced modulo $V + 1$.
def colOf (V : ℕ) (j : ℕ) : Fin (V + 1) := Fin.ofNat (V + 1) (j + 1)

-- The path offset of a slot: $1$ (the true path) for `some true`, and $2$ (the false path)
-- otherwise.
def pathOff (b : Option Bool) : Fin 9 := if b = some true then 1 else 2

-- Vertex $a$ of the exclusive-or gadget of the literal cell $o = (i, j)$: fixed vertex $3 + a$
-- of cell `(rowOf m i, colOf V j)`.
def xorG {m V k : ℕ} (o : ℕ × ℕ) (a : Fin 4) : Vtx m V k :=
  (rowOf m o.1, colOf V o.2, .inl ⟨3 + a, by omega⟩)

-- The tail of the clause edge of the literal cell $o = (i, j)$: the clause vertex (fixed vertex
-- $0$) of the cell in row `rowOf m i` and column $j$, reduced modulo $V + 1$.
def xorU {m V k : ℕ} (o : ℕ × ℕ) : Vtx m V k :=
  (rowOf m o.1, Fin.ofNat (V + 1) o.2, .inl 0)

-- The head of the clause edge of the literal cell $o = (i, j)$: the clause vertex (fixed vertex
-- $0$) of cell `(rowOf m i, colOf V j)`.
def xorU' {m V k : ℕ} (o : ℕ × ℕ) : Vtx m V k :=
  (rowOf m o.1, colOf V o.2, .inl 0)

-- The tail of the variable edge of the literal cell $o = (i, j)$: for $i = 0$, the hub (fixed
-- vertex $0$) of cell `(0, colOf V j)`; otherwise fixed vertex `pathOff (slotAt φ i j)` of the cell
-- in row $i$, reduced modulo $m + 1$, and column `colOf V j`.
def xorV (φ : CNF) {m V k : ℕ} (o : ℕ × ℕ) : Vtx m V k :=
  if o.1 = 0 then (0, colOf V o.2, .inl 0)
  else (Fin.ofNat (m + 1) o.1, colOf V o.2, .inl (pathOff (slotAt φ o.1 o.2)))

-- The head of the variable edge of the literal cell $o = (i, j)$: fixed vertex
-- `pathOff (slotAt φ i j)` of cell `(rowOf m i, colOf V j)`.
def xorV' (φ : CNF) {m V k : ℕ} (o : ℕ × ℕ) : Vtx m V k :=
  (rowOf m o.1, colOf V o.2, .inl (pathOff (slotAt φ o.1 o.2)))

/-- **The grid after the exclusive-or stage.** Let $\varphi$ be a dense CNF formula, $m, V, k \in
\mathbb{N}$, $T$ a set of cells, and $L$ the set of literal cells of $\varphi$: the pairs $(i, j)$
with $i < |\varphi|$, $j < V$ and slot $j$ of clause $i$ holding a literal. In what follows, grid
rows are reduced modulo $m + 1$ and grid columns modulo $V + 1$. For $o = (i, j)$ in $L$, let
$\pi_o$ be $1$ if the literal is positive and $2$ otherwise; the gadget vertices of $o$ are the
fixed vertices $3, \dots, 6$ of cell $(i + 1, j + 1)$; the clause edge of $o$ goes from $u_o$, fixed
vertex $0$ of cell $(i + 1, j)$, to $u'_o$, fixed vertex $0$ of cell $(i + 1, j + 1)$; and the
variable edge of $o$ goes from $v_o$ to $v'_o$, fixed vertex $\pi_o$ of cell $(i + 1, j + 1)$, where
$v_o$ is fixed vertex $0$ of cell $(0, j + 1)$ if $i = 0$ and fixed vertex $\pi_o$ of cell $(i, j +
1)$ otherwise. The matrix is obtained from the grid matrix with its ladders eliminated as follows:
the gadget vertices of all $o \in L$ are isolated (their rows and columns become those of the
identity matrix). Outside them, the row of a vertex $u_o$ with $o \in L \cap T$ has entry $1$ at the
vertices $u'_{o'}$ for $o' \in L \cap T$ with $u_{o'} = u_o$, and $0$ elsewhere; failing that, the
row of a vertex $v_o$ with $o \in L \setminus T$ has entry $1$ at the vertices $v'_{o'}$ for $o' \in
L \setminus T$ with $v_{o'} = v_o$, and $0$ elsewhere; all other entries are those of the grid
matrix with its ladders eliminated. -/
def gridW (φ : CNF) (m V k : ℕ) (T : Finset (ℕ × ℕ)) : Matrix (Vtx m V k) (Vtx m V k) R :=
  xorFamilyRest (gridInt φ m V k) xorG xorU (xorV φ) xorU' (xorV' φ) (litCells φ V) T

/-- **The term of a choice.** For a set $T$ of cells, the product over the variables $s < V$ of
the number of values $b$ of $x_s$ such that, among the literal cells $(r, s)$ with
$r < |\varphi|$, those in $T$ are exactly those whose literal is false when $x_s = b$; times $1$
if every clause $r < |\varphi|$ has a literal cell $(r, s)$, $s < V$, outside $T$, and $0$
otherwise. -/
def choiceTerm (φ : CNF) (V : ℕ) (T : Finset (ℕ × ℕ)) : ℕ :=
  (∏ s ∈ Finset.range V,
    ((if (∀ r < φ.length, slotAt φ r s = some true → (r, s) ∉ T) ∧
        (∀ r < φ.length, slotAt φ r s = some false → (r, s) ∈ T) then 1 else 0) +
      (if (∀ r < φ.length, slotAt φ r s = some true → (r, s) ∈ T) ∧
        (∀ r < φ.length, slotAt φ r s = some false → (r, s) ∉ T) then 1 else 0))) *
  ∏ r ∈ Finset.range φ.length, (if ∃ s < V, (slotAt φ r s).isSome ∧ (r, s) ∉ T then 1 else 0)

theorem sum_choiceTerm (φ : CNF) (V : ℕ) (hV : ∀ c ∈ φ, c.length = V) :
    ∑ T ∈ (litCells φ V).powerset, choiceTerm φ V T = satCount V φ :=
  sum_choices_eq_satCount φ V hV

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
