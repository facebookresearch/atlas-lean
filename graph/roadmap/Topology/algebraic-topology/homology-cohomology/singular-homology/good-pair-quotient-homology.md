# The homology of a good pair is the reduced homology of its quotient

Let $(X, A)$ be a good pair: $A$ is a nonempty closed subspace of the topological space $X$ that is a deformation retract of some neighborhood of $A$ in $X$. Let $q\colon X \to X/A$ be the quotient map collapsing $A$ to a point. Singular homology has integer coefficients. Then for every $n$, the homomorphism $q_*\colon H_n(X, A) \to H_n(X/A, A/A)$ induced by $q$ as a map of pairs is an isomorphism, and composing it with the isomorphism $H_n(X/A, A/A) \cong \tilde H_n(X/A)$ from the reduced long exact sequence of the pair $(X/A, A/A)$ gives $H_n(X, A) \cong \tilde H_n(X/A)$.

## Proof sketch

Let $V$ be a neighborhood of $A$ that deformation retracts onto $A$; then $A \subseteq \operatorname{int} V$. The inclusion $A \hookrightarrow V$ is a homotopy equivalence, so homotopy invariance and the long exact sequence of the pair $(V, A)$ give $H_n(V, A) = 0$, and the long exact sequence of the triple $(X, V, A)$ makes the map $H_n(X, A) \to H_n(X, V)$ induced by inclusion an isomorphism. The same holds for the triple $(X/A, V/A, A/A)$: the deformation retraction descends to $V/A$, because $q$ restricted to the saturated set $V$ is a quotient map onto $V/A$ ($A$ being closed) and the product of a quotient map with the identity of $[0,1]$ is a quotient map. Excision of the closed set $A \subseteq \operatorname{int} V$ gives $H_n(X - A, V - A) \cong H_n(X, V)$, and excision of the closed point $A/A \subseteq \operatorname{int}(V/A)$ gives the analogous isomorphism in $X/A$. The restriction of $q$ to the open saturated set $X - A$ is a homeomorphism onto $X/A - A/A$ carrying $V - A$ onto $V/A - A/A$, so it induces an isomorphism $H_n(X - A, V - A) \cong H_n(X/A - A/A, V/A - A/A)$. These isomorphisms fit into the commutative diagram of maps of pairs induced by $q$, so by functoriality of relative homology $q_*\colon H_n(X, A) \to H_n(X/A, A/A)$ is an isomorphism. The reduced long exact sequence of $(X/A, A/A)$, with the reduced homology of the point $A/A$ vanishing, gives the last identification.

## Depends on

- [Relative singular homology of a pair of spaces](relative-homology.md)
- [Coinduced topology and the quotient topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [Good pair $(X, A)$: a nonempty closed subspace $A$ of a topological space $X$ that is a deformation retract of some neighbourhood of $A$ in $X$](good-pair.md)
- [Reduced homology groups H̃_n(X) of a nonempty space, from the augmented singular chain complex](reduced-homology.md)
- [Long exact sequence of reduced homology of a pair: for a nonempty subspace $A$ of $X$, $\cdots \to \tilde H_n(A) \to \tilde H_n(X) \to H_n(X, A) \to \tilde H_{n-1}(A) \to \cdots$ is exact](reduced-homology-long-exact-sequence-pair.md)
- [Homomorphisms $f_*\colon H_n(X, A; G) \to H_n(Y, B; G)$ induced on relative singular homology by a continuous map of pairs $f\colon (X, A) \to (Y, B)$](relative-homology-induced-homomorphism.md)

## Proof depends on

- [A contractible space has trivial reduced singular homology](contractible-reduced-homology-vanishes.md)
- [Long exact sequence of a pair in singular homology](homology-long-exact-sequence-pair.md)
- [Homotopic maps induce the same maps on singular homology](homology-homotopy-invariance.md)
- [Long exact sequence of a triple: for subspaces $B \subseteq A \subseteq X$, $\cdots \to H_n(A, B) \to H_n(X, B) \to H_n(X, A) \to H_{n-1}(A, B) \to \cdots$ is exact in singular homology](homology-long-exact-sequence-triple.md)
- [The restriction of a quotient map $q\colon X \to Y$ of topological spaces to an open (or closed) saturated subset $U$ is a quotient map $U \to q(U)$](../../../topological-spaces/inducing-maps-embeddings-and-quotient-maps/quotient-map-restriction-open-saturated.md)
- [Functoriality of the homomorphisms induced on relative singular homology with coefficients in an abelian group $G$: for maps of pairs $f\colon (X, A) \to (Y, B)$ and $g\colon (Y, B) \to (Z, C)$, $(g \circ f)_* = g_* \circ f_*$ and $(\mathrm{id}_{(X,A)})_* = \mathrm{id}$](relative-homology-induced-homomorphism-functorial.md)
- [Excision in relative singular homology](../excision.md)
- [Prod Map left](../../../not-yet-classified/quotient-product/prod-map-left.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002, Proposition 2.22.
