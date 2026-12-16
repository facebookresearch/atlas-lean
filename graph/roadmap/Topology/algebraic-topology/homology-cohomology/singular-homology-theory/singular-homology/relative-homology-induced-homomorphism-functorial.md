# Functoriality of the homomorphisms induced on relative singular homology with coefficients in an abelian group $G$: for maps of pairs $f\colon (X, A) \to (Y, B)$ and $g\colon (Y, B) \to (Z, C)$, $(g \circ f)_* = g_* \circ f_*$ and $(\mathrm{id}_{(X,A)})_* = \mathrm{id}$

Let $G$ be an abelian group. A *map of pairs* $f\colon (X,A) \to (Y,B)$ is a continuous map $f\colon X \to Y$ with $f(A) \subseteq B$. For each $n$, such a map induces a homomorphism $f_*\colon H_n(X,A;G) \to H_n(Y,B;G)$ on relative singular homology with coefficients in $G$. Let $f\colon (X,A) \to (Y,B)$ and $g\colon (Y,B) \to (Z,C)$ be maps of pairs. Then $g \circ f\colon (X,A) \to (Z,C)$ is a map of pairs, and for every $n$:

- $(g \circ f)_* = g_* \circ f_*$ as homomorphisms $H_n(X,A;G) \to H_n(Z,C;G)$;
- the identity map of pairs $\mathrm{id}_{(X,A)}$ induces the identity homomorphism of $H_n(X,A;G)$.

## Proof sketch

The chain map $f_\sharp$ sends a chain $\sum_i g_i \sigma_i$ in $C_n(X;G)$ to $\sum_i g_i (f \circ \sigma_i)$ and carries $C_n(A;G)$ into $C_n(B;G)$. It therefore descends to the chain map $f_\sharp$ on relative chains $C_n(X,A;G) = C_n(X;G)/C_n(A;G)$, and $f_*$ is the map that this chain map induces on homology. Since $(g \circ f) \circ \sigma = g \circ (f \circ \sigma)$ and $\mathrm{id} \circ \sigma = \sigma$, we get $(g \circ f)_\sharp = g_\sharp \circ f_\sharp$ and $(\mathrm{id})_\sharp = \mathrm{id}$, first on absolute chains and then on the quotients. The conclusion follows by functoriality of the homomorphism that a chain map induces on homology.

## Expansion

A good expansion of this node links each result it uses: Map of pairs of topological spaces $f\colon (X, A) \to (Y, B)$: a continuous map $f\colon X \to Y$ with $f(A) \subseteq B$; A chain map $f$ between chain complexes of $R$-modules induces well-defined $R$-module homomorphisms $f_*[a] = [f(a)]$ on homology, functorially.

## Depends on

- [Abelian group](../../../../../GroupTheory/group-basics/abelian-group.md)
- [Homomorphisms $f_*\colon H_n(X, A; G) \to H_n(Y, B; G)$ induced on relative singular homology by a continuous map of pairs $f\colon (X, A) \to (Y, B)$](relative-homology-induced-homomorphism.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
