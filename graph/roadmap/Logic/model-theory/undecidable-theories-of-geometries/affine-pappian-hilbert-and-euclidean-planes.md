# Affine, Pappian, Hilbert and Euclidean planes have undecidable theories

The first-order theories of affine planes and of Pappian planes are undecidable, and so are the sets of first-order consequences of Hilbert's axioms for plane geometry, with or without the parallel axiom, and of the axioms of Euclidean planes.

**Axiom systems.** Plane geometries are two-sorted structures of points and lines with an incidence relation, possibly with betweenness and congruence. An *affine plane* satisfies the incidence axioms (two distinct points lie on a unique line, every line has two points, three non-collinear points exist), the parallel axiom (through every point off a given line there is exactly one line disjoint from it) and the infinity schema (InfLines): for non-collinear points $A, B, C$ and a line $\ell$ with $A \in \ell$, $B, C \notin \ell$ and $BC \parallel \ell$, the points $A_1, A_2, \dots$ of $\ell$ obtained by intersecting $\ell$ with the line through $C$ parallel to $AB$, and then with the line through $C$ parallel to $A_nB$, are pairwise distinct. A *Pappian plane* also satisfies Pappus' axiom: for lines $l, l'$ and points $A, B, C \in l$ and $A', B', C' \in l'$ with $AC' \parallel A'C$ and $BC' \parallel B'C$, also $AB' \parallel A'B$. The source prints (InfLines) without the hypothesis $BC \parallel \ell$ and glosses it as saying that no line has finitely many points; without the hypothesis the construction can cycle in the real plane (with $\ell$ the $x$-axis, $A = (0,0)$, $B = (1,1)$, $C = (0,-1)$ it returns to $A$ after two steps), and having no finite lines does not force characteristic $0$ (the plane over $\mathbb F_p(t)$ has none). With the hypothesis the construction gives $A_n = A + n(C - B)$ in the plane over a field, so in a Pappian plane the schema says exactly that the coordinate field has characteristic $0$, which is how the source uses it. A *Hilbert plane* satisfies Hilbert's incidence, betweenness (including Pasch's axiom) and congruence axioms, a *P-Hilbert plane* is a Hilbert plane satisfying the parallel axiom, and a *Euclidean plane* is a P-Hilbert plane satisfying the circle–circle intersection axiom: two circles intersect if one has a point inside and a point outside the other. The *consequence problem* of a set of axioms asks whether a given first-order sentence follows from it.

**Theorem (Makowsky).**

1. The first-order theories of Pappian planes and of affine planes are undecidable (Theorem 1).
2. The consequence problems for P-Hilbert planes, for Hilbert planes and for Euclidean planes are undecidable (Theorem 12).

In each case the real plane is a model, while the complete first-order theory of the real plane, Tarski's elementary geometry, is decidable. The same method gives undecidability for Wu's metric geometry and for ordered origami planes; see [metric Wu planes](finite-extensions-of-metric-wu-plane-geometry.md) and [ordered origami planes](theory-of-ordered-origami-planes-is-undecidable.md).

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Finite subtheories of the theory of the real field are undecidable](finite-subtheories-of-the-real-field-are.md)
- [Robinson's definition of the integers in the rationals](../defining-the-integers-in-the-rationals/mem-range-int-cast-iff-robinson.md)
- [An interpretation onto the target models transfers undecidability](onto-interpretation-undecidability.md)
- [Adjoining one sentence preserves decidability](single-sentence-decidability.md)
- [A definable bijection between coordinate axes](definable-coordinate-axis-bijection.md): the construction uses existence as well as uniqueness of parallels.
- [Segment arithmetic recovers an ordered Pythagorean coordinate field](segment-arithmetic-field-round-trip.md)

## Expansion

### First-order transfer for coordinate interpretations

For the transfer lemma, specify the admissibility formulas for the distinguished lines and points of the planar ternary ring and for the unit segment of segment arithmetic. Verify that every geometric model admits a choice, that every admissible choice yields a nonempty model of the required field axioms, and that the segment-arithmetic relations respect equality on the quotient of formal differences. The remaining checks that each interpretation reaches every model of its field axioms up to isomorphism are described below.

### Affine and Pappian planes

Using the unique parallel through each point off the given line, the definable bijection between the two coordinate axes supplies one step in the planar ternary ring construction. The remaining steps are the first-order definitions of the coordinate operations and the Artin–Szmielew coordinatization: show that the recovered structure is a field, reconstruct the incidence plane over it, and show that every field of characteristic $0$ is recovered from its coordinate plane. This correspondence must use the corrected (InfLines) schema with $BC$ parallel to $\ell$; having no finite lines is not a substitute for characteristic $0$.

The existing page on Robinson’s definition supplies the integer predicate in $\mathbb Q$. Still needed are the relativization from integer arithmetic to the first-order theory of $\mathbb Q$, and a proof of Robinson’s separate undecidability result for sentences valid in all fields of characteristic $0$. Undecidability of the complete theory of $\mathbb Q$ alone does not establish the latter. Once the Pappian interpretation is shown to have precisely the fields of characteristic $0$ as its image up to isomorphism, the transfer lemma applies. Since Pappus’ axiom is one sentence in the same incidence language, the single-sentence lemma gives the affine case from the Pappian case.

### Hilbert and Euclidean planes

The segment-arithmetic round trip recovers an ordered Pythagorean field from its own coordinate plane. What remains is Hartshorne’s coordinatization of an arbitrary P-Hilbert plane: first-order definability and correctness of its segment arithmetic, the reconstruction of the plane over the recovered ordered Pythagorean field, and the converse construction. The identification of the circle–circle axiom with the Euclidean field condition that every positive element has a square root also remains, in both directions. These steps, together with the round trip, give the required images of the interpretations onto the ordered Pythagorean and ordered Euclidean fields, respectively.

The existing Ziegler page supplies the finite real-field undecidability theorem; the applications to the finite axiomatizations of ordered Pythagorean and ordered Euclidean fields still need to be made explicit. Once the interpretations satisfy the hypotheses of the transfer lemma, it carries that undecidability to P-Hilbert and Euclidean planes. The single-sentence lemma gives the result for Hilbert planes without the parallel axiom, since adjoining that axiom would otherwise preserve decidability.

## Sources

- J. A. Makowsky, "Can one design a geometry engine? On the (un)decidability of certain affine Euclidean geometries", *Annals of Mathematics and Artificial Intelligence* 85(2–4), pp. 259–291, 2018, doi:[10.1007/s10472-018-9610-1](https://doi.org/10.1007/s10472-018-9610-1); read in arXiv:1712.07474v3 ([arXiv](https://arxiv.org/abs/1712.07474v3)), whose numbering is used: the axiom systems of Section 3, Propositions 1 and 2 (Artin's coordinatization; Julia Robinson), Theorem 1 (affine and Pappian planes), Theorem 2 (Ziegler), Theorems 7–9 and Corollary 2 (segment arithmetic), and Theorem 12 (Hilbert and Euclidean planes) in Section 6.2.
