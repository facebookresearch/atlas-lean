# Proof of Harish-Chandra's admissibility theorem

This node is still to be broken down. It covers the proof of Harish-Chandra's admissibility theorem,
item 1 of the page on
[admissible representations of real reductive groups](admissible-representations-of-real-reductive-groups.md),
which the sources cited there quote without proof: every irreducible unitary representation of $G$ has
finite $K$-multiplicities, at most $\dim V_i$ for an irreducible representation $V_i$ of $K$ when $G$ is
connected semisimple with finite centre. The setting is that page's: $G$ the real points of a
Zariski-connected reductive group over $\mathbb{R}$, $K$ a maximal compact subgroup.

## Expansion

- **Central operators on smooth vectors.** For a topologically irreducible unitary representation
  $(\pi,H)$ of $G$ or of a connected semisimple real Lie group with finite centre, closability and
  equivariance of $d\pi(z)$ on the domain of smooth vectors $H^\infty$, for every $z$ in the centre
  $Z(\mathfrak{g})$ of the enveloping algebra of the group's complexified Lie algebra $\mathfrak{g}$.
- **Quasi-simplicity (Segal; Harish-Chandra).** Scalar action of $Z(\mathfrak{g})$ on $H^\infty$
  under the same hypotheses.
- **Harish-Chandra's multiplicity bound.** For a connected semisimple real Lie group with finite
  centre and maximal compact subgroup $K$, multiplicity at most $\dim V_i$ for each irreducible
  $K$-type $V_i$ in a topologically irreducible continuous Hilbert space representation that is
  quasi-simple (the group centre acts by scalars on the space and $Z(\mathfrak{g})$ by scalars on
  its smooth vectors).
- **Restriction to the identity component.** A finite orthogonal decomposition of the restriction
  of an irreducible unitary representation of $G$ to $G^\circ$ into irreducible unitary representations
  of $G^\circ$.
- **Structure of the identity component.** The factorisation $G^\circ = Z(G^\circ)^\circ D$ with
  $D = [G^\circ,G^\circ]$ closed, connected and semisimple with finite centre, and maximal compactness
  of $K \cap D$ in $D$.

## Depends on

- [Linear algebraic groups over local fields and their groups of rational points](../linear-algebraic-groups-over-local-fields.md), for the real points of a Zariski-connected reductive group and their maximal compact subgroups
- [Unitary representations of locally compact groups and representations of compact groups](../../lie-and-topological-representations/unitary-representations-and-representations-of-compact-groups.md), for strongly continuous unitary representations
- [Smooth vectors and K-finite vectors of continuous representations](../../lie-and-topological-representations/smooth-and-k-finite-vectors.md), for smooth vectors and $K$-multiplicities
- [Universal enveloping algebra of a Lie algebra](../../../Algebra/nonassociative-algebras/universal-enveloping-algebra.md), for $U(\mathfrak{g})$

## Proof depends on

- [Smooth vectors and K-finite vectors of continuous representations](../../lie-and-topological-representations/smooth-and-k-finite-vectors.md), for the density and group invariance of the smooth vectors and their Lie algebra action
- [(g, K)-modules, the centre of the enveloping algebra and Harish-Chandra's homomorphism](g-k-modules-and-harish-chandra-homomorphism.md), for the description of $Z(\mathfrak{g})$ as the $\mathrm{ad}\,\mathfrak{g}$-invariants of $U(\mathfrak{g})$
- [Closedness of the adjoint, and the closure as the double adjoint](../../../Analysis/operator-theory/symmetric-and-closed-unbounded-operators/adjoint-is-closed-and-closure-is-double-adjoint.md), for the dense adjoint domain criterion for closability on a separable complex Hilbert space
- [Closed-graph transform](../../../Analysis/operator-theory/closed-graph-transform/closed-graph-transform.md), for the continuous linear map sending $x$ to the orthogonal projection of $(x,0)$ onto a closed operator graph
- [Domain and value of the closed-graph transforms](../../../Analysis/operator-theory/closed-graph-transform/closed-graph-transforms-domain-value.md), for membership of the first coordinate in the domain and the operator's value there
- [Injectivity of the first closed-graph transform](../../../Analysis/operator-theory/closed-graph-transform/closed-graph-first-transform-injective.md), for injectivity of the first coordinate map when the domain is dense
- [Coefficient maps of square-integrable representations](../../lie-and-topological-representations/coefficients-of-square-integrable-representations.md), for Schur's lemma for bounded intertwiners of irreducible unitary representations of unimodular locally compact groups
- [Finiteness of the connected components of real algebraic varieties and groups](../connected-components-of-real-algebraic-groups.md), for finiteness of $G/G^\circ$
- [Unitary representations of locally compact groups and representations of compact groups](../../lie-and-topological-representations/unitary-representations-and-representations-of-compact-groups.md), for finite dimensionality of irreducible unitary representations of second-countable compact groups and the isotypic decomposition for such groups

## Sources

- P. Etingof, "Representations of Lie groups", lecture notes, arXiv:2401.01446 (version 3): §5.3,
  Theorem 5.13 (maximal compact subgroups of connected linear semisimple groups, unique up to
  conjugation), Theorem 5.15 (Harish-Chandra's admissibility theorem, stated without proof, "see [HC2],
  [Ga]") and Remark 5.16 (the extension to real reductive groups; the universal cover of
  $\mathrm{SL}_2(\mathbb{R})$, which has no nontrivial compact subgroup, is not covered as stated).
- Harish-Chandra, "Representations of semi-simple Lie groups" I, III and IV, Trans. Amer. Math. Soc. 75
  (1953), 185–243, and 76 (1954), 234–253, and Amer. J. Math. 77 (1955), 743–777, cited by Etingof as
  [HC2].
- P. Garrett, "Proving admissibility of irreducible unitaries", notes,
  <https://www-users.cse.umn.edu/~garrett/m/v/proving_admissibility.pdf>, cited by Etingof as [Ga].
- M. F. Atiyah and W. Schmid, "A geometric construction of the discrete series for semisimple Lie
  groups", Invent. Math. 42 (1977), 1–62, <https://gdz.sub.uni-goettingen.de/id/PPN356556735_0042>:
  §2, (2.1) (the bound $n_i \le \dim V_i$ for connected real semisimple Lie groups with finite centre),
  and p. 8 (for an irreducible unitary representation the smooth vectors are dense, the elements of
  $\mathfrak{U}(\mathfrak{g}^{\mathbb{C}})$ act by unbounded operators, "and the center $\mathfrak{Z}$ of
  $\mathfrak{U}(\mathfrak{g}^{\mathbb{C}})$ acts by scalars").
