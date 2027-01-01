# Bimatrix games and the Lemke–Howson algorithm

A bimatrix game is a two-player game given by a payoff matrix for each player. The Lemke–Howson algorithm (1964) finds a Nash equilibrium by following a path of almost completely labelled vertex pairs of the two best-response polytopes from the artificial equilibrium $(0,0)$. In a nondegenerate game these vertex pairs form a graph whose vertices have degree one or two, so its path endpoints, the artificial equilibrium and the Nash equilibria, are even in number: a nondegenerate bimatrix game has an odd number of equilibria (von Stengel, *Algorithmic Game Theory*, Corollary 3.7). Papadimitriou abstracted this parity argument into the complexity class PPAD (*Algorithmic Game Theory*, Chapter 2, Section 2.4).

- [Expected payoffs in a bimatrix game](bilin-payoff.md)
- [Nash equilibrium of a bimatrix game](is-bimatrix-nash.md)
- [Pure best responses of player 1](best-responses.md)
- [Pure best responses of player 2](best-responses-2.md)
- [Nondegenerate bimatrix game](is-nondegenerate.md)
- [Mem best Response Polytope iff](mem-best-response-polytope-iff.md)
- [Mem tight Labels](mem-tight-labels.md)
- [Expected bimatrix payoff as a row average](bilin-payoff-eq-left.md)
- [Expected bimatrix payoff as a column average](bilin-payoff-eq-right.md)
- [Pure deviations suffice for bimatrix Nash equilibrium](is-bimatrix-nash-iff-forall-pure-deviati.md)
- [Best response condition](is-bimatrix-nash-iff.md)
- [Expected payoffs under a constant shift](bilin-payoff-add-const.md)
- [Constant shifts preserve Nash equilibria](is-bimatrix-nash-add-const-iff.md)
- [A nondegenerate bimatrix game has an odd number of Nash equilibria](odd-ncard-is-bimatrix-nash.md)
- [The labelled-vertex interface of the Lemke–Howson algorithm](the-labelled-vertex-interface-of-the-lemke-howso/README.md)
- [Reachable endpoint and global parity of completely labelled configurations](reachable-endpoint-and-global-parity-of-complete/README.md)
- [First Prob Equiv](first-prob-equiv.md)
- [Row Gap](row-gap.md)
- [Col Gap](col-gap.md)
- [Polyhedral Theory of Bimatrix Games](bimatrix-polyhedral-theory/README.md)

- [Correctness of support enumeration for bimatrix games](correctness-of-support-enumeration-for-bimatrix-games.md)
- [Division-free characterization of Nash equilibria of 2×2 games](equilibria-of-two-by-two-games.md)
- [Equilibrium Fibres](equilibrium-fibres/README.md)
- [Upper Envelope](upper-envelope/README.md)

## Complementary pivoting

Start with two finite [labelled graphs](the-labelled-vertex-interface-of-the-lemke-howso/labeled-graph.md) of dimensions $m$ and $n$ sharing $m+n$ possible labels. In a [labelled graph pair](the-labelled-vertex-interface-of-the-lemke-howso/labeled-graph-pair.md) the two artificial starting vertices together carry all the labels.

Fix a label $k$. The [configuration graph](the-labelled-vertex-interface-of-the-lemke-howso/config-graph.md) keeps pairs covering every label except possibly $k$ and lets one side move along an edge at a time. A pair covering all labels has [disjoint label sets](the-labelled-vertex-interface-of-the-lemke-howso/disjoint.md) and [degree one](the-labelled-vertex-interface-of-the-lemke-howso/degree-config-graph-eq-one-iff.md), as at the [artificial pair](the-labelled-vertex-interface-of-the-lemke-howso/degree-config-graph-artificial.md). At any other configuration, the [one shared label](the-labelled-vertex-interface-of-the-lemke-howso/card-inter-eq-one.md) can be dropped on either side, giving [degree two](the-labelled-vertex-interface-of-the-lemke-howso/degree-config-graph-eq-two-iff.md).

The following results explain how the two polytopes of a bimatrix game supply these graphs and labels (D. Pritchard, [*The Lemke-Howson Algorithm*](https://ints.io/daveagp/co456/lemke-howson.pdf), CO 456 Game Theory, Notes 3, University of Waterloo, Fall 2008, §1, Theorem 2 and proof of Claim 1, pp. 2–4; §3, Proposition 2, p. 7).

- [Binding inequalities of a polyhedron](binding-inequalities-of-a-polyhedron.md)
- [Pivoting at a vertex of a simple polytope](pivoting-at-a-simple-polytope-vertex.md)
- [Boundedness and dimension of the best-response polytopes](best-response-polytope-dimensions.md)
- [Nondegeneracy and vertex labels in a bimatrix game](nondegeneracy-and-vertex-labels.md)
- [The best-response polytopes give a pair of labelled graphs](best-response-vertex-graphs.md)

## Related topics

- [Nash's theorem](../nash-s-theorem/README.md): existence of equilibria in every finite game, proved from Brouwer's theorem; Lemke–Howson gives a combinatorial proof for two players.
- [PPAD and the END-OF-THE-LINE problem](../../../TheoryOfComputation/completeness-other-classes/ppad-and-the-end-of-the-line-problem/README.md): the complexity class abstracted from the Lemke–Howson argument; computing an approximate equilibrium of a bimatrix game is complete for it (Chen and Deng; Daskalakis, Goldberg and Papadimitriou 2009, Theorem 6.1).
- [Von Neumann's minimax theorem](../von-neumann-s-minimax-theorem/README.md): the zero-sum case, solvable by linear programming.
- [Correlated equilibria](../correlated-equilibria/README.md): in a nondegenerate two-player game the Nash equilibria are vertices of the correlated-equilibrium polytope (Papadimitriou, *Algorithmic Game Theory*, Theorem 2.5).
