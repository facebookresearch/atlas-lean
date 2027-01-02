/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryFrame
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryRange
public import CSLibExt.Computability.Complexity.Karp.Color
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Polynomial-time grid tabulation, unary helpers, and unary edge-list scanning

Shared polynomial-time combinators built on
`CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryRange` for reductions operating on
unary graph encodings (`Cslib.Complexity.Karp.encodeE`):

* `polyGrid` concatenates outputs of a polynomial-time body over a rectangular unary grid by two
  nested applications of `polyRange`.
* `polyZeros` and `polyUnaryMul` build unary words from lengths and products of lengths.
* `UnaryFrame.collect` prefixes the input with each
  framed index and concatenates the outputs of a loop body. `UnaryFrame.polyCollect` gives the
  polynomial-time bound.
* `UnaryFrame.rawEdges` encodes a list of pairs, each by `UnaryFrame.edgePayload`.
  `UnaryFrame.readGraph` scans in polynomial time (`UnaryFrame.polyReadGraph`), producing a
  framed count and edge list on `Karp.encodeE n es` (`UnaryFrame.read_encodeE`).
* `UnaryFrame.sameEdge` compares endpoint lengths in either order in polynomial time
  (`UnaryFrame.polySameEdge`). `UnaryFrame.hasEdge` characterizes the resulting membership test.
* `unaryEdgePresent`, `unaryEdgePresent_encode`, and `polyUnaryEdgePresent` test membership of a
  pair `(u, v)` in the edge list of `Karp.encodeE n es` in polynomial time.
-/

namespace Cslib.Complexity.PolynomialEncoding.FrameLoop

open Cslib.Complexity.Karp
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polySize polyDecode polyEncode)

/-! ### Grid tabulation and unary helpers -/

-- Concatenate a polynomial-time body over a rectangular unary grid `0 .. r - 1` by `0 .. t - 1`.
public theorem polyGrid {r t : List Bool → List Bool} (hr : IsPolyTime r) (ht : IsPolyTime t)
    {f : List Bool → ℕ → ℕ → List Bool}
    (hf : ∀ {c i j : List Bool → List Bool}, IsPolyTime c → IsPolyTime i →
      IsPolyTime j → IsPolyTime (fun s => f (c s) (i s).length (j s).length)) :
    IsPolyTime (fun s => (List.range (r s).length).flatMap fun i =>
      (List.range (t s).length).flatMap (f s i)) := by
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  refine polyRange (f := fun s i => (List.range (t s).length).flatMap (f s i)) ?_ hid hr
  exact polyRange (f := fun p j => f (firstFrame p) (afterFrame p).length j)
    (hf (polyFirstFrame.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame) polyAfterFrame)
    hid (polyFirstFrame.comp ht)

-- Replace every bit of a polynomial-time word by `false`, keeping its length.
public theorem polyZeros {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun s => List.replicate (f s).length false) := by
  convert hf.comp (polySize Polynomial.X) using 2 with s
  simp

-- Build a unary word whose length is the product of the lengths of two polynomial-time words.
public theorem polyUnaryMul {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => List.replicate ((a s).length * (b s).length) false) := by
  have h := polyRange (f := fun c _ => List.replicate c.length false)
    (polyZeros polyFirstFrame) hb ha
  convert h using 2 with s
  have hrep (m k : ℕ) : (List.range m).flatMap (fun _ => List.replicate k false) =
      List.replicate (m * k) false := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, Nat.succ_mul,
        List.replicate_add]
  exact (hrep (a s).length (b s).length).symm

/-! ### Framed unary indices and graph encodings

These operations come from the SAT reductions to precedence-constrained scheduling, maximum
n-times coverage and storage-time sequencing. All three put a framed index before the input.
The first two also keep the vertex count when framing the edges and test both edge directions.
-/

namespace UnaryFrame

/-- **Concatenation over framed unary indices.** Let $f$ map bit strings to bit strings, let $n$ be
a natural number and let $x$ be a bit string. Concatenate the words $f((10)^i 0 x)$ in increasing
order of the integers $0 \le i < n$. Here juxtaposition denotes concatenation and $(10)^i 0$ is
the frame consisting of $i$ copies of the bit pair $10$ followed by a single $0$. For $n = 0$ the
result is the empty word. -/
@[expose] public def collect (f : List Bool → List Bool) (n : ℕ) (x : List Bool) : List Bool :=
  (List.range n).flatMap fun i => f (delimit (unary i) ++ x)

/-- **Concatenation over framed unary indices is polynomial-time.** Let $b$ and $f$ be
polynomial-time computable maps from bit strings to bit strings. For each bit string $s$,
concatenate the outputs of $f$ on $i$ copies of the bit pair $10$ followed by a single $0$ and
then $s$, in increasing order of the integers $0 \le i < \lvert b(s) \rvert$. The bound is the
length of $b(s)$, so an empty $b(s)$ gives the empty word. The resulting map on $s$ is
polynomial-time computable with respect to the canonical bitstring encoding of bit strings.

Source: derived here. -/
public theorem polyCollect {b f : List Bool → List Bool} (hb : IsPolyTime b) (hf : IsPolyTime f) :
    IsPolyTime (fun s => collect f (b s).length s) :=
  polyRange (f := fun x i => f (delimit (unary i) ++ x))
    ((polyPack (polyZeros polyAfterFrame) polyFirstFrame).comp hf) (polyDecode polyEncode) hb

-- In the initial state, either emit the vertex count as a frame or skip it. Both modes
-- then emit one frame per edge, containing a framed first endpoint and a raw second one.
private def frameEdge (keepCount : Bool := false) : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, if keepCount then [true, false] else [])
  | none, false => (some false, if keepCount then [false] else [])
  | some false, true => (some false, [true, true, true, false])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, false])
  | some true, false => (some false, [false])

/-- **Framed unary edge list.** For a bit string $w$, form its frame $\delta(w)$ by prefixing each
bit with $1$ and appending a final $0$. For a list of pairs of natural numbers, concatenate the
frames $\delta(\delta(0^u) 0^v)$ for its entries $(u,v)$ in list order. Juxtaposition denotes
concatenation and $0^k$ denotes a string of $k$ zeros for each natural number $k$. The empty list
gives the empty string. -/
@[expose] public def rawEdges (es : List (ℕ × ℕ)) : List Bool :=
  ((es.map edgePayload).map delimit).flatten

private theorem read_edges (keepCount : Bool) (n : ℕ) (es : List (ℕ × ℕ)) :
    scan (frameEdge keepCount) (fun _ => []) none (encodeE n es) =
      (if keepCount then delimit (unary n) else []) ++ rawEdges es := by
  let read := scan (frameEdge keepCount) (fun _ => [])
  have snd (v : ℕ) (r : Bits) : read (some true) (List.replicate v true ++ false :: r) =
      delimit (List.replicate v false) ++ read (some false) r := by
    induction v with
    | zero => rfl
    | succ v ih => simpa [read, List.replicate_succ, scan, frameEdge, delimit] using ih
  have edge (u v : ℕ) (r : Bits) : read (some false) (List.replicate u true ++ false ::
      (List.replicate v true ++ false :: r)) =
      delimit (edgePayload (u, v)) ++ read (some false) r := by
    induction u with
    | zero => exact congrArg (fun t => true :: false :: t) (snd v r)
    | succ u ih =>
      simpa [read, edgePayload, unary, List.replicate_succ, scan, frameEdge, delimit] using ih
  rw [encodeE_eq]
  induction n with
  | succ n ih =>
    cases keepCount <;> simpa [unary, List.replicate_succ, scan, frameEdge, delimit] using ih
  | zero =>
    suffices h : read (some false) (edgeBits es) = rawEdges es by
      cases keepCount
      · exact h
      · exact congrArg (false :: ·) h
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
      unfold edgeBits at ih
      rw [edge, ih]
      rfl

/-- **Scan of a unary graph encoding.** Read a bit string from left to right, starting with the
vertex count and then alternating between first and second endpoints. Each $0$ ends the current
field. In the count and second-endpoint fields, emit $10$ on a $1$ and $0$ on a $0$. In a
first-endpoint field, emit $1110$ on a $1$ and $10$ on a $0$. Concatenate the emitted words with
no further output at the end of the input, even if the last field is incomplete. -/
public def readGraph : List Bool → List Bool := scan (frameEdge true) (fun _ => []) none

/-- **The unary graph scan is polynomial-time.** Scan a bit string from left to right, numbering
fields from $0$ and advancing to the next field after each $0$. In even fields replace $1$ by
$10$ and $0$ by $0$; in odd fields replace $1$ by $1110$ and $0$ by $10$. The map sending the
input to the concatenation of these replacements is polynomial-time computable on all bit strings
with respect to their canonical bitstring encoding.

Source: derived here. -/
public theorem polyReadGraph : IsPolyTime readGraph := polyScan _ _ _

/-- **The unary graph scan preserves the count and frames each edge.** Let $n$ be a natural number
and $E$ a list of pairs of natural numbers. Write $n$ and then both endpoints $u,v$ of each entry
$(u,v)$ of $E$ in order, encoding each natural number $k$ as $k$ ones followed by a zero. The
unary graph scan of this string gives $\delta(0^n)$ followed by $\delta(\delta(0^u) 0^v)$ for
each $(u,v)$ in the same order. Here $0^k$ denotes $k$ zeros, juxtaposition denotes concatenation,
and the frame $\delta(w)$ of a bit string $w$ prefixes each bit with $1$ and appends a final $0$.

Source: derived here. -/
public theorem read_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    readGraph (encodeE n es) = delimit (unary n) ++ rawEdges es :=
  read_edges true n es

private def matchesEdge (key p : Bits) : Bool :=
  decide ((firstFrame key).length = (firstFrame p).length) &&
    decide ((afterFrame key).length = (afterFrame p).length)

private theorem polyMatchesEdge {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => matchesEdge (a s) (b s)) :=
  IsPolyTime.combine Bool.and
    (PolyCount.eq (.length (ha.comp polyFirstFrame)) (.length (hb.comp polyFirstFrame)))
    (PolyCount.eq (.length (ha.comp polyAfterFrame)) (.length (hb.comp polyAfterFrame)))

private theorem matchesEdge_payload (e d : ℕ × ℕ) :
    matchesEdge (edgePayload e) (edgePayload d) = true ↔ e = d := by
  simp [matchesEdge, edgePayload, unary, Prod.ext_iff]

/-- **Comparison of unary edges in either order.** Split a bit string into a payload and a suffix:
read successive pairs $1b$, adding each bit $b$ to the payload. A $0$ in place of the next pair
ends the frame, and the remaining bits form the suffix. If no terminator occurs, keep the payload
from complete pairs and take the suffix to be empty. For bit strings $x$ and $y$, the test returns
true exactly when their pairs of payload and suffix lengths agree, either as given or after
swapping the two lengths for $x$. -/
public def sameEdge (key p : List Bool) : Bool :=
  matchesEdge key p || matchesEdge (delimit (afterFrame key) ++ firstFrame key) p

/-- **Comparison of packed unary edges is polynomial-time.** To split a bit string, read successive
pairs $1b$ into a payload of bits $b$ and take the suffix after the terminating $0$. If the input
ends first, retain the payload from complete pairs and take the suffix to be empty. Split an
arbitrary input string $s$ into a payload $x$ and a suffix $y$, then split $x$ and $y$ in turn.
The Boolean test that their two pairs of payload and suffix lengths agree up to swapping the
entries is polynomial-time computable as a function of $s$, using the canonical bitstring encodings
of bit strings and Booleans.

Source: derived here. -/
public theorem polySameEdge : IsPolyTime (fun s => sameEdge (firstFrame s) (afterFrame s)) :=
  IsPolyTime.combine Bool.or (polyMatchesEdge polyFirstFrame polyAfterFrame)
    (polyMatchesEdge (polyPack (polyFirstFrame.comp polyAfterFrame)
      (polyFirstFrame.comp polyFirstFrame)) polyAfterFrame)

/-- **Searching a framed edge list in either direction.** Let $u,v$ be natural numbers and $E$ a
list of pairs of natural numbers. Frame a bit string $w$ as $\delta(w)$ by prefixing each bit
with $1$ and appending a final $0$. For natural numbers $a,b$, let $P(a,b) = \delta(0^a) 0^b$
be the concatenation of a frame of $a$ zeros and a suffix of $b$ zeros. Concatenate the frames
$\delta(P(a,b))$ for the entries $(a,b)$ of $E$ in order. For each such frame, compare the lengths
of the two strings of zeros in its payload with those in $P(u,v)$, allowing either order. The
test for at least one match returns true exactly when $(u,v) \in E$ or $(v,u) \in E$. It returns
false for the empty list.

Source: derived here. -/
public theorem hasEdge (u v : ℕ) (es : List (ℕ × ℕ)) :
    anyF sameEdge (delimit (unary u) ++ unary v) (rawEdges es) =
      decide ((u, v) ∈ es ∨ (v, u) ∈ es) := by
  apply Bool.eq_iff_iff.mpr
  simp only [anyF, rawEdges, undelimitBlocks_flatten_delimit, List.any_eq_true, sameEdge,
    afterFrame_delimit, firstFrame_delimit, Bool.or_eq_true, decide_eq_true_eq]
  change (∃ p ∈ es.map edgePayload, matchesEdge (edgePayload (u, v)) p = true ∨
    matchesEdge (edgePayload (v, u)) p = true) ↔ _
  simp [matchesEdge_payload, and_or_left, exists_or]

end UnaryFrame

/-! ### Testing edge membership in a unary graph encoding -/

open UnaryFrame

-- Test whether `(u, v)` appears in the edge list of a unary graph encoding `s`.
public def unaryEdgePresent (s : List Bool) (u v : ℕ) : Bool :=
  anyF matchesEdge (edgePayload (u, v)) (scan frameEdge (fun _ => []) none s)

-- On `encodeE n es`, `unaryEdgePresent` agrees with edge-list membership.
public theorem unaryEdgePresent_encode (n u v : ℕ) (es : List (ℕ × ℕ)) :
    unaryEdgePresent (encodeE n es) u v = decide ((u, v) ∈ es) := by
  apply Bool.eq_iff_iff.mpr
  simp only [unaryEdgePresent, read_edges, Bool.false_eq_true, ite_false, List.nil_append,
    anyF, rawEdges, undelimitBlocks_flatten_delimit, List.any_eq_true]
  simp [matchesEdge_payload]

-- Testing edge membership in a unary graph encoding is polynomial-time.
public theorem polyUnaryEdgePresent {s u v : List Bool → List Bool} (hs : IsPolyTime s)
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime (fun x => unaryEdgePresent (s x) (u x).length (v x).length) := by
  exact polyAnyF (polyMatchesEdge polyFirstFrame polyAfterFrame)
    (polyPack (polyZeros hu) (polyZeros hv)) (hs.comp (polyScan frameEdge _ _))

end Cslib.Complexity.PolynomialEncoding.FrameLoop
