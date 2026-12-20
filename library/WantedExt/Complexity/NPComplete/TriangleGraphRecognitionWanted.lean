/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# RECOGNITION OF TRIANGLE GRAPHS (PI* GRAPHS) is NP-complete

Source:
G. B. Mertzios, "The recognition of triangle graphs", Theoretical Computer Science 438 (2012),
34-47, doi:10.1016/j.tcs.2012.02.042; conference version in STACS 2011, LIPIcs 9, 591-602,
doi:10.4230/LIPIcs.STACS.2011.591;
ISGCI, class "PI*" (gc_290), problem Recognition.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphsWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TriangleGraphRecognition

/-!
# RECOGNITION OF TRIANGLE GRAPHS (PI* GRAPHS) is NP-complete

INSTANCE: a graph `G = (V, E)`. QUESTION: is `G` a triangle graph (a PI* graph), i.e. does it
have an intersection model consisting of triangles between two parallel lines?

Mertzios (STACS 2011 version, Section 1): a trapezoid graph is the intersection graph of
trapezoids between two parallel lines `L₁` and `L₂`, each with one side on each line; "G is a
triangle graph if it admits a trapezoid representation, in which every trapezoid is a triangle,
but now there is no restriction on which line between L₁ and L₂ contains one point of the
triangle and which one contains the other two points (i.e. the interval) of the triangle"; in
his notation, "if R is a triangle representation of G, then L(u) = R(u) or l(u) = r(u) for every
u ∈ V" (the upper or the lower side of each trapezoid is a single point). He proves the
recognition problem NP-complete. ISGCI: "A graph is a PI* graph if it has an intersection model
consisting of triangles between two lines."

The trapezoids are those of `DominatingSetCoTrapezoidGraphs.trapezoid`: between the lines
`y = 1` and `y = 0` of `ℝ × ℝ`, vertex `v` gets the convex hull of `(a v, 1)`, `(b v, 1)`,
`(c v, 0)`, `(d v, 0)` with `a v ≤ b v` and `c v ≤ d v`, and two distinct vertices are adjacent
exactly when their trapezoids meet (`DominatingSetCoTrapezoidGraphs.IsTrapezoidGraph`). A
triangle representation adds `a v = b v ∨ c v = d v` for every vertex. As in Mertzios's
condition, both sides may be single points (the triangle degenerates to a segment between the
lines); this does not change the class, since in a finite model each such segment can be widened
to a thin triangle without creating new intersections (disjoint compact sets are at positive
distance).

The graph is given by an edge list on `Fin n`. Isolated vertices do not change the answer (a
triangle far from all others), so the binary vertex count does not make the problem succinct.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP` (`triangleGraphRecognition_mem_NP`) and a polynomial-time many-one
reduction `Cslib.Complexity.PolyManyOneRed` from SAT (`Cslib.CookLevin.satDec`), in
`satDec_polyManyOneRed_triangleGraphRecognition`. `Cslib.Complexity.NPHard.of_polyManyOneRed`,
applied to `Cslib.Complexity.CookLevin.Hardness.satDec_npHard`, turns the reduction into
NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership.
-/

/-- An instance: vertex count `n` (vertices `0, …, n - 1`) and edge list. -/
abbrev TriangleGraphRecognitionInstance := ℕ × List (ℕ × ℕ)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : TriangleGraphRecognitionInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

/-- Well-formedness of an instance: the edge list describes a simple graph on `0, …, n - 1` (no
duplicate edges in either orientation, no self-loops, endpoints in range). -/
def WellFormed (i : TriangleGraphRecognitionInstance) : Prop :=
  i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2

/-- `H` is a triangle graph: each vertex `v` has a trapezoid between the lines `y = 1` and
`y = 0` with top side `[a v, b v]` and bottom side `[c v, d v]`, one of which is a single point
(so the trapezoid is a triangle with its apex on either line), and two distinct vertices are
adjacent exactly when their triangles intersect. -/
def IsTriangleGraph {V : Type*} (H : SimpleGraph V) : Prop :=
  ∃ a b c d : V → ℝ, (∀ v, a v ≤ b v ∧ c v ≤ d v ∧ (a v = b v ∨ c v = d v)) ∧
    ∀ u v, u ≠ v → (H.Adj u v ↔
      (DominatingSetCoTrapezoidGraphs.trapezoid (a u) (b u) (c u) (d u) ∩
        DominatingSetCoTrapezoidGraphs.trapezoid (a v) (b v) (c v) (d v)).Nonempty)

/-- The graph of the instance is a triangle graph. -/
def TriangleGraphRecognitionFeasible (i : TriangleGraphRecognitionInstance) : Prop :=
  IsTriangleGraph (Graph i)

open Classical in
/-- RECOGNITION OF TRIANGLE GRAPHS as a decision problem over bitstrings. -/
noncomputable def triangleGraphRecognitionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TriangleGraphRecognitionInstance) x with
  | some i => decide (WellFormed i ∧ TriangleGraphRecognitionFeasible i)
  | none => false

/-- **RECOGNITION OF TRIANGLE GRAPHS (PI* GRAPHS) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted triangleGraphRecognition_mem_NP :
    triangleGraphRecognitionDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to RECOGNITION OF TRIANGLE GRAPHS (PI* GRAPHS).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Mertzios (2012); ISGCI gc_290. -/
public theorem_wanted satDec_polyManyOneRed_triangleGraphRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec triangleGraphRecognitionDec

end MetaMathlibExt.Complexity.NPComplete.TriangleGraphRecognition
