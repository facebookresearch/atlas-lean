/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Iterate

/-!
# Edmonds' blossom algorithm on edge lists

A first-order implementation of Edmonds' maximum matching algorithm: augment along augmenting
paths, and shrink the blossom of every flower met on the way
([J. Edmonds, *Paths, trees, and flowers* (§§4.5–4.15, pp. 455–459)][edmonds1965paths]). The
search for an augmenting path or a flower is a breadth-first search over (vertex, parity) states
followed by loop erasure, in place of Edmonds' planted trees; shrinking renames the vertices of
the blossom to one label, as in
[J. Edmonds, *Paths, trees, and flowers* (§4.10, p. 457)][edmonds1965paths].

Vertices are natural numbers below `n`, a graph is a list of edges `(u, v)` (either orientation
is an edge between `u` and `v`), and a matching is a list of edges. A contracted graph keeps the
vertex numbers: the vertices of a shrunken odd cycle are renamed to its first vertex, its base,
and edges inside the cycle are dropped.

* Search (`bfs`, `findWalk`): breadth-first search over the states (vertex, parity), storing for
  every reached state an alternating walk from an unmatched vertex, newest vertex first. It
  returns an alternating walk of odd length between two unmatched vertices, or `[]`.
* Loop erasure (`eraseLoops`): walking along such a walk, cycles of even length are cut out; the
  first cycle of odd length gives a flower (an even alternating stem from an unmatched vertex
  and an odd cycle through the stem's end). Without one, the result is an augmenting path.
* `flipPath`: the symmetric difference of a matching with the edges of an alternating path starting
  at an unmatched vertex.
* `contract`, `expand`: shrink an odd cycle, and expand a matching of the shrunken graph using a
  near-perfect matching of the cycle.
* `improve`: shrink flowers (`descendStep`) until the search fails or finds an augmenting path,
  then expand the improved matching back through the shrunken cycles (`ascendStep`).
* `maxMatching`, `matchingAlgo`: repeat `improve` from the empty matching; decide whether the
  edge list is well formed and has a matching with at least `K` edges. The vertices are first
  renumbered by their positions in the list of endpoints (`vertexList`, `relabel`), so that the
  number of steps depends on the edge list only, not on the vertex count `n`.

## References

* [J. Edmonds, *Paths, trees, and flowers*][edmonds1965paths]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Blossom

/-! ### Basic tests on edge and vertex lists -/

-- `touches x e`: the vertex `x` is an endpoint of the edge `e`.
def touches (x : ℕ) (e : ℕ × ℕ) : Bool := decide (e.1 = x) || decide (e.2 = x)

-- `isPair u v e`: the edge `e` is `(u, v)` or `(v, u)`.
def isPair (u v : ℕ) (e : ℕ × ℕ) : Bool :=
  (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

-- `hasEdge E u v`: some entry of `E` joins `u` and `v`, in either orientation.
def hasEdge (E : List (ℕ × ℕ)) (u v : ℕ) : Bool := E.any (isPair u v)

-- `exposed M x`: no entry of `M` has `x` as an endpoint.
def exposed (M : List (ℕ × ℕ)) (x : ℕ) : Bool := !(M.any (touches x))

-- `memV l x`: the vertex `x` occurs in `l`.
def memV (l : List ℕ) (x : ℕ) : Bool := l.any (fun a => decide (a = x))

-- `other x e`: the endpoint of `e = (u, v)` other than `x` (`v` if `u = x`, else `u`).
def other (x : ℕ) (e : ℕ × ℕ) : ℕ := if decide (e.1 = x) then e.2 else e.1

-- `idxOf l y`: the first position of `y` in `l`, or `l.length` if `y` does not occur.
def idxOf (l : List ℕ) (y : ℕ) : ℕ :=
  (List.range l.length).foldl
    (fun r i => if decide (r = l.length) && decide (l.getD i 0 = y) then i else r) l.length

-- `dropTouch x M`: the entries of `M` without `x` as an endpoint, in order.
def dropTouch (x : ℕ) (M : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  M.foldl (fun acc e => if touches x e then acc else acc ++ [e]) []

-- `pairsOf [a₀, a₁, a₂, …]`: the pairs `(a₀, a₁), (a₂, a₃), …` (a last unpaired entry is
-- dropped).
def pairsOf (l : List ℕ) : List (ℕ × ℕ) :=
  (List.range (l.length / 2)).map (fun j => (l.getD (2 * j) 0, l.getD (2 * j + 1) 0))

/-- **Well-formed edge list.** For a natural number $n$ and a list $E$ of pairs of natural
numbers, the test that every pair $(u, v)$ in $E$ has $u < n$, $v < n$ and $u \neq v$. -/
def wellFormed (n : ℕ) (E : List (ℕ × ℕ)) : Bool :=
  E.all (fun e => decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2))

/-! ### Search for an alternating walk -/

-- One extension of the search: the first entry of `E` at `x` whose other endpoint `v` has a
-- walk at the state of the opposite parity, through an edge outside `M` (odd target) or in `M`
-- (even target), gives `x` followed by that walk; `[]` if there is none.
def extendTo (E M : List (ℕ × ℕ)) (W : List (List ℕ)) (x : ℕ) (odd : Bool) : List ℕ :=
  E.foldl (fun acc e =>
    if decide (acc.length = 0) && touches x e &&
        (if odd then !hasEdge M x (other x e) else hasEdge M x (other x e)) &&
        !decide ((W.getD (2 * other x e + (if odd then 0 else 1)) []).length = 0) then
      x :: W.getD (2 * other x e + (if odd then 0 else 1)) []
    else acc) []

-- One round of the search: every state `s < 2n` without a walk takes
-- `extendTo E M W (s / 2) (s % 2 = 1)`; reached states keep their walk.
def bfsStep (n : ℕ) (E M : List (ℕ × ℕ)) (W : List (List ℕ)) : List (List ℕ) :=
  (List.range (2 * n)).map (fun s =>
    if decide ((W.getD s []).length = 0) then extendTo E M W (s / 2) (decide (s % 2 = 1))
    else W.getD s [])

-- The initial table: the walk `[v]` at the even state `2v` of every uncovered `v < n`.
def bfsInit (n : ℕ) (M : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range (2 * n)).map (fun s =>
    if decide (s % 2 = 0) && exposed M (s / 2) then [s / 2] else [])

/-- **Alternating breadth-first search.** For a vertex count $n$, an edge list $E$ and a list
$M$ of edges, a table with one entry for each state $2v + p$ ($v < n$, $p \in \{0, 1\}$), each
entry a walk written newest vertex first or empty. It starts with the walk $[v]$ at the state
$2v$ of every vertex $v < n$ that is an endpoint of no entry of $M$, and no walk elsewhere, and
runs $n$ rounds. In a round, every state $2x + p$ without a walk takes $x$ followed by the walk
of the state $2v + (1 - p)$, for the first entry of $E$ joining $x$ to a vertex $v$ whose state
$2v + (1 - p)$ holds a walk and which joins $x$ and $v$ by an edge of $M$ when $p = 0$ and by a
pair that is not an edge of $M$ when $p = 1$; states that hold a walk keep it. -/
def bfs (n : ℕ) (E M : List (ℕ × ℕ)) : List (List ℕ) :=
  (bfsStep n E M)^[n] (bfsInit n M)

-- The walk at the odd state `2x + 1` of the least uncovered `x < n` that has one, or `[]`.
def pickWalk (n : ℕ) (M : List (ℕ × ℕ)) (W : List (List ℕ)) : List ℕ :=
  (List.range n).foldl (fun acc x =>
    if decide (acc.length = 0) && exposed M x then W.getD (2 * x + 1) [] else acc) []

/-- **Alternating walk between uncovered vertices.** For a vertex count $n$, an edge list $E$
and a list $M$ of edges: after the alternating breadth-first search, the walk held at the odd
state $2x + 1$ of the least vertex $x < n$ that is an endpoint of no entry of $M$ and whose odd
state holds a walk; the empty list if there is no such vertex. -/
def findWalk (n : ℕ) (E M : List (ℕ × ℕ)) : List ℕ :=
  pickWalk n M (bfs n E M)

/-! ### Loop erasure -/

-- One step of loop erasure on a state (simple walk `a`, newest vertex first; position;
-- stop flag): a vertex `y` not in `a` is put in front; if `y` is at an odd position `i` of `a`,
-- the first `i` entries are dropped; at an even position `i` the state stops with position `i`.
-- A stopped state is unchanged.
def eraseStep (st : List ℕ × ℕ × Bool) (y : ℕ) : List ℕ × ℕ × Bool :=
  if st.2.2 then st
  else if decide (idxOf st.1 y = st.1.length) then (y :: st.1, 0, false)
  else if decide (idxOf st.1 y % 2 = 1) then (st.1.drop (idxOf st.1 y), 0, false)
  else (st.1, idxOf st.1 y, true)

/-- **Loop erasure with parity.** For a list $w$ of vertices: read $w$ from the front, keeping a
list $a$ without repetitions, newest vertex first, that starts empty. A vertex $y$ that does
not occur in $a$ is put in front of $a$. If $y$ occurs in $a$ at an odd position $i$ (positions
count from $0$ at the front), the first $i$ entries of $a$ are dropped, so that $a$ starts with
$y$ again. If it occurs at an even position $i$, reading stops. The result is the final list
$a$, the position $i$ at which reading stopped ($0$ if it did not stop), and whether it
stopped. -/
def eraseLoops (w : List ℕ) : List ℕ × ℕ × Bool :=
  w.foldl eraseStep ([], 0, false)

/-! ### Flipping, shrinking and expanding -/

/-- **Flip along a path.** For a list $P = [p_0, \dots, p_t]$ of vertices and a list $M$ of
edges: the entries of $M$ with no endpoint in $P$, in their order, followed by the pairs
$(p_0, p_1), (p_2, p_3), \dots, (p_{2m-2}, p_{2m-1})$, where $m = \lfloor (t + 1) / 2 \rfloor$. -/
def flipPath (P : List ℕ) (M : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  M.foldl (fun acc e => if memV P e.1 || memV P e.2 then acc else acc ++ [e]) [] ++ pairsOf P

-- `contractV C v`: the first entry of `C` if `v` occurs in `C`, and `v` otherwise.
def contractV (C : List ℕ) (v : ℕ) : ℕ := if memV C v then C.getD 0 0 else v

/-- **Shrinking a cycle.** For a list $C$ of vertices with first entry $b$ and a list $E$ of
edges: every entry $(u, v)$ of $E$ becomes $(\bar u, \bar v)$, where $\bar x = b$ if $x$ occurs
in $C$ and $\bar x = x$ otherwise, and the entries with $\bar u = \bar v$ are dropped. -/
def contract (C : List ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E.foldl (fun acc e =>
    if decide (contractV C e.1 = contractV C e.2) then acc
    else acc ++ [(contractV C e.1, contractV C e.2)]) []

-- `partnerOf x N`: the other endpoint of the last entry of `N` at `x`, or `x` if none.
def partnerOf (x : ℕ) (N : List (ℕ × ℕ)) : ℕ :=
  N.foldl (fun r e => if touches x e then other x e else r) x

-- `entryOf E C y`: the other endpoint of the first entry of `E` that joins `y` to a vertex
-- of `C`, or `y` if there is none.
def entryOf (E : List (ℕ × ℕ)) (C : List ℕ) (y : ℕ) : ℕ :=
  E.foldl (fun r e =>
    if decide (r = y) && touches y e && memV C (other y e) then other y e else r) y

-- `rotateTo C j = C.drop j ++ C.take j`.
def rotateTo (C : List ℕ) (j : ℕ) : List ℕ := C.drop j ++ C.take j

-- Expansion with the partner `y` of the base in `N` and the entry vertex `u`: the entries of
-- `N` not at the base, then `(u, y)` if `y` is not the base, then the pairs of `C` rotated to
-- start at `u` (at the base if `y` is the base), without its first vertex.
def expandWith (C : List ℕ) (N : List (ℕ × ℕ)) (y u : ℕ) : List (ℕ × ℕ) :=
  dropTouch (C.getD 0 0) N ++ (if decide (y = C.getD 0 0) then [] else [(u, y)]) ++
    pairsOf ((rotateTo C (if decide (y = C.getD 0 0) then 0 else idxOf C u)).drop 1)

/-- **Expanding a shrunken cycle.** Let $E$ and $N$ be lists of edges and $C$ a list of vertices
with first entry $c_0$ ($c_0 = 0$ if $C$ is empty). Let $y$ be the other endpoint of the last
entry of $N$ that has $c_0$ as an endpoint ($y = c_0$ if there is none), and let $u$ be the other
endpoint of the first entry of $E$ that has $y$ as one endpoint and a vertex of $C$ as the other
($u = y$ if there is none). Let $j = 0$ if $y = c_0$; otherwise let $j$ be the first position of
$u$ in $C$ ($j = |C|$ if $u$ does not occur in $C$). Let $d_0, d_1, \dots$ be $C$ rotated left
by $j$: its entries from position $j$ on, followed by its first $j$ entries. The result is the
entries of $N$ without $c_0$ as an endpoint, then $(u, y)$ if $y \ne c_0$, then the consecutive
pairs $(d_1, d_2), (d_3, d_4), \dots$, a last unpaired entry being dropped. If $C$ is an odd
cycle of $E$ without repeated vertices and $N$ is a matching of the edge list obtained by
shrinking $C$, the result is a matching of $E$ with $(|C| - 1)/2$ more edges than $N$
(`expand_spec`). -/
def expand (E : List (ℕ × ℕ)) (C : List ℕ) (N : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  expandWith C N (partnerOf (C.getD 0 0) N) (entryOf E C (partnerOf (C.getD 0 0) N))

/-! ### One augmentation -/

-- State of the shrinking phase: current edge list, current matching, stack of
-- (edge list, cycle) pairs (newest first), and status (`0` searching, `1` improved,
-- `2` maximum).
abbrev DescendState := List (ℕ × ℕ) × List (ℕ × ℕ) × List (List (ℕ × ℕ) × List ℕ) × ℕ

-- Shrinking a flower found by loop erasure (walk `a`, stop position `d`): the cycle
-- `C = (a.take (d + 1)).reverse` (base first) and the stem `(a.drop d).reverse`; flip the
-- stem, push `(E, C)` and shrink `C` in `E` and in the flipped matching.
def shrinkFlower (E M : List (ℕ × ℕ)) (stack : List (List (ℕ × ℕ) × List ℕ))
    (r : List ℕ × ℕ × Bool) : DescendState :=
  (contract (r.1.take (r.2.1 + 1)).reverse E,
    contract (r.1.take (r.2.1 + 1)).reverse (flipPath (r.1.drop r.2.1).reverse M),
    (E, (r.1.take (r.2.1 + 1)).reverse) :: stack, 0)

-- After loop erasure: an augmenting path is flipped (status `1`), a flower is shrunk.
def onErased (E M : List (ℕ × ℕ)) (stack : List (List (ℕ × ℕ) × List ℕ))
    (r : List ℕ × ℕ × Bool) : DescendState :=
  if r.2.2 then shrinkFlower E M stack r else (E, flipPath r.1 M, stack, 1)

-- No walk: status `2`; otherwise act on its loop erasure.
def onWalk (E M : List (ℕ × ℕ)) (stack : List (List (ℕ × ℕ) × List ℕ)) (w : List ℕ) :
    DescendState :=
  if decide (w.length = 0) then (E, M, stack, 2) else onErased E M stack (eraseLoops w)

-- One shrinking step: while searching (status `0`), search and act on the result.
def descendStep (n : ℕ) (st : DescendState) : DescendState :=
  if decide (st.2.2.2 = 0) then onWalk st.1 st.2.1 st.2.2.1 (findWalk n st.1 st.2.1) else st

-- One expansion step: pop `(E, C)` and expand the matching with `expand E C`.
def ascendStep (st : List (ℕ × ℕ) × List (List (ℕ × ℕ) × List ℕ)) :
    List (ℕ × ℕ) × List (List (ℕ × ℕ) × List ℕ) :=
  if decide (st.2.length = 0) then st
  else (expand (st.2.getD 0 ([], [])).1 (st.2.getD 0 ([], [])).2 st.1, st.2.drop 1)

-- End of an augmentation: with status `1`, expand through the stack and return `true`;
-- otherwise return `false` and `M`.
def finishImprove (E M : List (ℕ × ℕ)) (d : DescendState) : Bool × List (ℕ × ℕ) :=
  if decide (d.2.2.2 = 1) then (true, (ascendStep^[E.length + 1] (d.2.1, d.2.2.1)).1)
  else (false, M)

/-- **One augmentation (Edmonds).** For a vertex count $n$, a list $E$ of edges and a list $M$ of
edges: starting from $(E, M)$ and an empty stack, repeat at most $|E| + 1$ times: search for an
alternating walk between uncovered vertices (`findWalk`); if there is none, stop with the answer
false. Otherwise erase its loops (`eraseLoops`). If loop erasure did not stop, flip the current
matching along its result (`flipPath`) and stop with the answer true. If it stopped, at position
$i$ of its result $a$, flip the current matching along the stem (the entries of $a$ from
position $i$ on, in reverse order), push the current edge list and the cycle (the first $i + 1$
entries of $a$, in reverse order) on the stack, and shrink the cycle (`contract`) in the edge
list and in the flipped matching. With the answer true, the improved matching is expanded
(`expand`) through the stack, newest entry first, and returned with true; otherwise $M$ is
returned with false. If $E$ has no loops, its endpoints are below $n$ and $M$ is a matching of
$E$, then true comes with a matching of $E$ with one more edge and false means that $M$ is a
maximum matching (`improve_spec`). -/
def improve (n : ℕ) (E M : List (ℕ × ℕ)) : Bool × List (ℕ × ℕ) :=
  finishImprove E M ((descendStep n)^[E.length + 1] (E, M, [], 0))

/-! ### Maximum matching and the decision procedure -/

-- `keepBetter M r`: `r.2` if `r.1` holds, and `M` otherwise.
def keepBetter (M : List (ℕ × ℕ)) (r : Bool × List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if r.1 then r.2 else M

-- One outer round: keep the matching returned by `improve` when it reports `true`.
def outerStep (n : ℕ) (E : List (ℕ × ℕ)) (M : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  keepBetter M (improve n E M)

/-- **Maximum matching (Edmonds).** For a vertex count $n$ and a list $E$ of edges: starting
from the empty list, $n$ rounds of one augmentation (`improve`), each keeping the returned
matching when the answer is true. If $E$ has no loops and its endpoints are below $n$, the
result is a maximum matching of $E$ (`isMaximum_maxMatching`). -/
def maxMatching (n : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (outerStep n E)^[n] []

-- `addV l x`: `l` if `x` occurs in `l`, and `l ++ [x]` otherwise.
def addV (l : List ℕ) (x : ℕ) : List ℕ := if memV l x then l else l ++ [x]

/-- **Vertices of an edge list.** The endpoints of the entries of a list $E$ of pairs, each
listed once, in order of first occurrence ($u$ before $v$ in an entry $(u, v)$). -/
def vertexList (E : List (ℕ × ℕ)) : List ℕ :=
  E.foldl (fun acc e => addV (addV acc e.1) e.2) []

/-- **Renumbered edge list.** For a list $V$ of vertices and a list $E$ of edges, every endpoint
$x$ of an entry of $E$ is replaced by its first position in $V$ (by $|V|$ if $x$ does not occur
in $V$). -/
def relabel (V : List ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E.map (fun e => (idxOf V e.1, idxOf V e.2))

/-- **Matching decision procedure.** For a triple $(n, E, K)$ of a natural number, a list of
pairs of natural numbers and a natural number: true exactly when every pair $(u, v)$ in $E$ has
$u < n$, $v < n$ and $u \neq v$, and the matching computed by Edmonds' algorithm
(`maxMatching`) on $E$ renumbered by positions in its vertex list $V$ (`vertexList`,
`relabel`), with vertex count $|V|$, has at least $K$ entries. -/
def matchingAlgo (i : ℕ × List (ℕ × ℕ) × ℕ) : Bool :=
  wellFormed i.1 i.2.1 &&
    decide (i.2.2 ≤
      (maxMatching (vertexList i.2.1).length (relabel (vertexList i.2.1) i.2.1)).length)

end Cslib.Algorithms.Lean.Blossom
