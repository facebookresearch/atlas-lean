/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# TRIANGULAR SLITHER LINK: definitions

These definitions are the triangular-grid model of Kölker (2012), Section 5, for the Slither Link
decision problem of its Section 1; its Theorem 2 states that the problem is NP-complete on these
grids.

Source: J. Kölker, *Selected Slither Link variants are NP-complete*, Journal of Information
Processing 20(3) (2012), 709-712, doi:10.2197/ipsjjip.20.709, Sections 1 and 5 and Theorem 2
(not read; unverified).

INSTANCE: integers `w ≥ 1`, `h > 1` and a clue value for some of the `2wh` triangles of the
triangular grid with `h` rows of length `w`.
QUESTION: is there a cycle `C` in the grid such that every clue triangle has exactly as many of
its three sides in `C` as its clue value?

Representation. Vertex `(x, y)` is the `x`-th point (`0 ≤ x ≤ w`) on horizontal line `y`
(`0 ≤ y ≤ h`, top to bottom); line `y` is shifted half a unit to the right when `y` is odd.
Edges join consecutive points of a line, and point `(x, y)` to the two points of line `y + 1`
at distance one: `(x, y + 1)` and `(x - 1, y + 1)` if `y` is even, `(x, y + 1)` and
`(x + 1, y + 1)` if `y` is odd. Row `y` (between lines `y` and `y + 1`) consists of the
triangles `0, …, 2w - 1` from left to right; triangle `k` of row `y` points down when `y + k`
is even. The graph is a `SimpleGraph (ℕ × ℕ)` whose vertices off the grid are isolated. The
clues are given as the grid itself, row by row, `2w` entries per row: `0` for no clue and
`v + 1` for clue value `v`. The grid has `2wh` entries; the encoded length also depends on the
binary lengths of the entries. Clues sit on the triangles, the bounded faces. A cycle `C ⊆ E` is
the edge set of a cycle `c` of the graph (`SimpleGraph.Walk.IsCycle`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.TriangularSlitherLink

/-- An instance: the clue grid, row by row from the top; entry `k` of row `y` is the clue of
triangle `k` of row `y`, `0` for no clue and `v + 1` for clue value `v`. -/
abbrev TriangularSlitherLinkInstance := List (List ℕ)

/-- The number of rows `h`. -/
def height (i : TriangularSlitherLinkInstance) : ℕ := i.length

/-- The row length `w = ⌊ℓ / 2⌋` (natural-number division) for a first row of `ℓ` entries (`0`
when there are no rows). -/
def width (i : TriangularSlitherLinkInstance) : ℕ := (i.headD []).length / 2

/-- The clue entry of triangle `k` of row `y`. -/
def clue (i : TriangularSlitherLinkInstance) (y k : ℕ) : ℕ := (i.getD y []).getD k 0

/-- The edge relation of the unbounded triangular grid, from `p` to a point `q` to its right
on the same line or on the next line. -/
def GridEdge (p q : ℕ × ℕ) : Prop :=
  (q.2 = p.2 ∧ q.1 = p.1 + 1) ∨
    (q.2 = p.2 + 1 ∧ (q.1 = p.1 ∨ if p.2 % 2 = 0 then p.1 = q.1 + 1 else q.1 = p.1 + 1))

/-- The triangular grid with `h` rows of length `w`, as a graph on all of `ℕ × ℕ`: inside the
rectangle `0 ≤ x ≤ w`, `0 ≤ y ≤ h` the edges are those of the triangular grid, and every vertex
outside it is isolated. -/
def Graph (i : TriangularSlitherLinkInstance) : SimpleGraph (ℕ × ℕ) :=
  SimpleGraph.fromRel fun p q =>
    p.1 ≤ width i ∧ p.2 ≤ height i ∧ q.1 ≤ width i ∧ q.2 ≤ height i ∧ GridEdge p q

/-- The three corners of triangle `k` of row `y`, with `a = k / 2`: a down triangle has
corners `(a, y)`, `(a + 1, y)` and `(a + y % 2, y + 1)`; an up triangle has corners
`(a, y + 1)`, `(a + 1, y + 1)` and `(a + 1 - y % 2, y)`. -/
def corners (y k : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  if (y + k) % 2 = 0 then ((k / 2, y), (k / 2 + 1, y), (k / 2 + y % 2, y + 1))
  else ((k / 2, y + 1), (k / 2 + 1, y + 1), (k / 2 + 1 - y % 2, y))

/-- The three sides of triangle `k` of row `y`. -/
def sides (y k : ℕ) : List (Sym2 (ℕ × ℕ)) :=
  let t := corners y k
  [s(t.1, t.2.1), s(t.2.1, t.2.2), s(t.1, t.2.2)]

/-- Well-formedness: `h > 1` rows (as in Section 5), every row of the same positive even length
`2w`. -/
def WellFormed (i : TriangularSlitherLinkInstance) : Prop :=
  1 < height i ∧ 0 < width i ∧ ∀ row ∈ i, row.length = 2 * width i

/-- Some cycle `c` of the grid has, for every clue triangle, exactly as many of the triangle's
sides among its edges as the clue value. Only the entries `k < 2 * width i` of each row are
checked, so when the first row has odd length `2w + 1` its last entry, at index `2w`, is never
checked. -/
def TriangularSlitherLinkFeasible (i : TriangularSlitherLinkInstance) : Prop :=
  ∃ u, ∃ c : (Graph i).Walk u u, c.IsCycle ∧
    ∀ y < height i, ∀ k < 2 * width i, 0 < clue i y k →
      (sides y k).countP (· ∈ c.edges) + 1 = clue i y k

open Classical in
/-- TRIANGULAR SLITHER LINK as a decision problem over bitstrings. -/
noncomputable def triangularSlitherLinkDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TriangularSlitherLinkInstance) x with
  | some i => decide (WellFormed i ∧ TriangularSlitherLinkFeasible i)
  | none => false

/-! ### The definitions unfolded -/

/-- **Well-formed instances, unfolded.** An instance is well formed exactly when it has more than
one row, its first row has length at least two, and every row has length twice the half-length of
the first row (rounded down).

Source: derived here. -/
theorem wellFormed_iff (i : TriangularSlitherLinkInstance) :
    WellFormed i ↔ 1 < i.length ∧ 0 < (i.headD []).length / 2 ∧
      ∀ row ∈ i, row.length = 2 * ((i.headD []).length / 2) := by
  unfold WellFormed height width
  rfl

/-- **Adjacency in the triangular grid, unfolded.** Let an instance of TRIANGULAR SLITHER LINK be
a list of $h$ rows of clue entries whose first row has $\ell$ entries ($\ell = 0$ when there are
no rows), and let $w = \lfloor \ell / 2 \rfloor$. The grid neighbours of a point $(x, y)$ of
$\mathbb N \times \mathbb N$ are $(x + 1, y)$ and $(x, y + 1)$, together with $(x - 1, y + 1)$
when $y$ is even and $x \ge 1$, and $(x + 1, y + 1)$ when $y$ is odd. Two points are adjacent in
the triangular grid of the instance exactly when both lie in the rectangle of the points $(x, y)$
with $x \le w$ and $y \le h$, and one of them is a grid neighbour of the other.

Source: derived here. -/
theorem graph_adj_iff (i : TriangularSlitherLinkInstance) (p q : ℕ × ℕ) :
    (Graph i).Adj p q ↔ p.1 ≤ (i.headD []).length / 2 ∧ p.2 ≤ i.length ∧
      q.1 ≤ (i.headD []).length / 2 ∧ q.2 ≤ i.length ∧
      (((q.2 = p.2 ∧ q.1 = p.1 + 1) ∨
          (q.2 = p.2 + 1 ∧ (q.1 = p.1 ∨ if p.2 % 2 = 0 then p.1 = q.1 + 1 else q.1 = p.1 + 1))) ∨
        ((p.2 = q.2 ∧ p.1 = q.1 + 1) ∨
          (p.2 = q.2 + 1 ∧ (p.1 = q.1 ∨ if q.2 % 2 = 0 then q.1 = p.1 + 1 else p.1 = q.1 + 1))))
    := by
  unfold Graph GridEdge width height
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩ <;> grind
  · intro h
    exact ⟨fun he => by subst he; grind, by grind⟩

/-- **The sides of a triangle, unfolded.** For natural numbers $y$ and $k$, let
$a = \lfloor k / 2 \rfloor$ and let $r \in \{0, 1\}$ be the remainder of $y$ modulo $2$. When
$y + k$ is even, triangle $k$ of row $y$ points down, and its list of three sides is
$\{(a, y), (a + 1, y)\}$, $\{(a + 1, y), (a + r, y + 1)\}$, $\{(a, y), (a + r, y + 1)\}$. When
$y + k$ is odd, it points up, and its list of sides is $\{(a, y + 1), (a + 1, y + 1)\}$,
$\{(a + 1, y + 1), (a + 1 - r, y)\}$, $\{(a, y + 1), (a + 1 - r, y)\}$. Each side is an unordered
pair of points of $\mathbb N \times \mathbb N$.

Source: derived here. -/
theorem sides_eq (y k : ℕ) :
    sides y k = if (y + k) % 2 = 0 then
      [s((k / 2, y), (k / 2 + 1, y)), s((k / 2 + 1, y), (k / 2 + y % 2, y + 1)),
        s((k / 2, y), (k / 2 + y % 2, y + 1))]
    else
      [s((k / 2, y + 1), (k / 2 + 1, y + 1)), s((k / 2 + 1, y + 1), (k / 2 + 1 - y % 2, y)),
        s((k / 2, y + 1), (k / 2 + 1 - y % 2, y))] := by
  unfold sides corners
  split_ifs <;> rfl

/-- **Feasible instances, unfolded.** Let an instance of TRIANGULAR SLITHER LINK be a list of $h$
rows of clue entries whose first row has $\ell$ entries ($\ell = 0$ when there are no rows), and
let $w = \lfloor \ell / 2 \rfloor$. The instance is feasible exactly when some cycle $c$ of its
triangular grid satisfies the following for every row index $y < h$ and every $k < 2w$: if the
entry $v$ at position $k$ of row $y$ is positive, then $c$ contains exactly $v - 1$ of the three
sides of triangle $k$ of row $y$. A position beyond the end of a row has entry $0$.

Source: derived here. -/
theorem triangularSlitherLinkFeasible_iff (i : TriangularSlitherLinkInstance) :
    TriangularSlitherLinkFeasible i ↔ ∃ u, ∃ c : (Graph i).Walk u u, c.IsCycle ∧
      ∀ y < i.length, ∀ k < 2 * ((i.headD []).length / 2), 0 < (i.getD y []).getD k 0 →
        (sides y k).countP (· ∈ c.edges) + 1 = (i.getD y []).getD k 0 := by
  unfold TriangularSlitherLinkFeasible height width clue
  rfl

/-- **TRIANGULAR SLITHER LINK on a bit string, unfolded.** The decision problem accepts a bit
string exactly when it decodes to a well-formed and feasible instance.

Source: derived here. -/
theorem triangularSlitherLinkDec_eq_true_iff (x : List Bool) :
    triangularSlitherLinkDec x = true ↔
      ∃ i, MetaMathlibExt.BitstringEncoding.bitDecode (α := TriangularSlitherLinkInstance) x =
        some i ∧ WellFormed i ∧ TriangularSlitherLinkFeasible i := by
  unfold triangularSlitherLinkDec
  split <;> simp_all

end MetaMathlibExt.Complexity.NPComplete.TriangularSlitherLink
