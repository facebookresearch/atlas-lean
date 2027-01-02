# Homotopy invariance of relative singular homology with coefficients in an abelian group $G$: maps of pairs $(X, A) \to (Y, B)$ homotopic through maps of pairs induce the same homomorphisms $H_n(X, A; G) \to H_n(Y, B; G)$

Let $G$ be an abelian group, let $(X, A)$ and $(Y, B)$ be pairs of topological spaces, and let $f_0, f_1\colon (X, A) \to (Y, B)$ be maps of pairs that are homotopic through maps of pairs. This means there is a continuous $F\colon X \times [0,1] \to Y$ with $F(\cdot, 0) = f_0$, $F(\cdot, 1) = f_1$ and $F(A \times [0,1]) \subseteq B$. Then for every integer $n \ge 0$ the induced homomorphisms on relative singular homology with coefficients in $G$ agree: $f_{0*} = f_{1*}\colon H_n(X, A; G) \to H_n(Y, B; G)$.

## Proof sketch

The prism operator built from $F$ gives homomorphisms $P\colon C_n(X) \to C_{n+1}(Y)$ with $\partial P + P \partial = f_{1\#} - f_{0\#}$. Since $F$ maps $A \times [0,1]$ into $B$, $P$ carries $C_n(A)$ into $C_{n+1}(B)$. Tensoring with $G$ keeps this identity, and passing to the quotients $C_n(X; G)/C_n(A; G)$ gives a chain homotopy between the induced chain maps on relative chains. Chain homotopic chain maps induce equal maps on homology. For a homotopy equivalence of pairs $f$ with homotopy inverse $g$, functoriality gives $g_* f_* = \mathrm{id}$ and $f_* g_* = \mathrm{id}$.

## Expansion

A good expansion of this node links each result it uses: Homotopy equivalence of pairs: a map of pairs $f\colon (X, A) \to (Y, B)$ with a map of pairs $g\colon (Y, B) \to (X, A)$ such that $g \circ f$ and $f \circ g$ are homotopic to the identities through maps of pairs; Homotopy of maps of pairs $(X, A) \to (Y, B)$: a homotopy $H\colon X \times [0,1] \to Y$ with $H(A \times \{t\}) \subseteq B$ for every $t$; Map of pairs of topological spaces $f\colon (X, A) \to (Y, B)$: a continuous map $f\colon X \to Y$ with $f(A) \subseteq B$; Relative singular homology $H_n(X, A; G)$ of a pair of spaces with coefficients in an abelian group $G$: the homology of the chain complex $(C_n(X)/C_n(A)) \otimes G$; Chain-homotopic chain maps between chain complexes of $R$-modules induce equal homomorphisms on homology; Prism operator: a homotopy $F\colon X \times I \to Y$ from $f$ to $g$ gives homomorphisms $P\colon C_n(X) \to C_{n+1}(Y)$ on singular chains with $\partial P + P\partial = g_\# - f_\#$.

## Depends on

- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Pairs of spaces as embeddings](../../../categorical-topology/category-of-topological-pairs/pairs-of-spaces-as-embeddings.md)
- [Homotopies between maps of topological pairs](../../../categorical-topology/homotopy-of-pair-maps.md)
- [Relative singular homology with coefficients](relative-homology-with-coefficients.md)
- [Homomorphisms $f_*\colon H_n(X, A; G) \to H_n(Y, B; G)$ induced on relative singular homology by a continuous map of pairs $f\colon (X, A) \to (Y, B)$](relative-homology-induced-homomorphism.md)

## Proof depends on

- [Functoriality of the homomorphisms induced on relative singular homology with coefficients in an abelian group $G$: for maps of pairs $f\colon (X, A) \to (Y, B)$ and $g\colon (Y, B) \to (Z, C)$, $(g \circ f)_* = g_* \circ f_*$ and $(\mathrm{id}_{(X,A)})_* = \mathrm{id}$](relative-homology-induced-homomorphism-functorial.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
