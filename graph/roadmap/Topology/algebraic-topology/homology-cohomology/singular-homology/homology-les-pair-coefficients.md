# Long exact sequence of a pair in homology with coefficients in an abelian group G: ⋯ → H_n(A; G) → H_n(X; G) → H_n(X, A; G) → H_{n−1}(A; G) → ⋯

Let $X$ be a topological space, $A \subseteq X$ a subspace and $G$ an abelian group. Let $i\colon A \to X$ be the inclusion, and let $j\colon (X,\varnothing) \to (X,A)$ be the identity of $X$ regarded as a map of pairs. For each $n \ge 1$ define $\partial\colon H_n(X,A;G) \to H_{n-1}(A;G)$ as follows. A class in $H_n(X,A;G)$ is represented by a chain $c \in C_n(X;G)$ with $\partial c \in C_{n-1}(A;G)$, and $\partial$ sends that class to the class of $\partial c$. Then the sequence of singular homology groups with coefficients in $G$

$$\cdots \to H_n(A;G) \xrightarrow{i_*} H_n(X;G) \xrightarrow{j_*} H_n(X,A;G) \xrightarrow{\partial} H_{n-1}(A;G) \xrightarrow{i_*} \cdots \to H_0(X,A;G) \to 0$$

is well defined and exact.

## Proof sketch

Singular chains with coefficients give a sequence of chain complexes $0 \to C_\bullet(A;G) \to C_\bullet(X;G) \to C_\bullet(X,A;G) \to 0$. The first map is injective because a singular simplex in $A$ is a singular simplex in $X$. The relative complex is by definition the quotient, so the sequence is short exact. The long exact sequence in homology of a short exact sequence of chain complexes then gives the exact sequence. Its connecting homomorphism is the map $\partial$ described in the statement.

## Expansion

A good expansion of this node links each result it uses: Relative singular homology $H_n(X, A; G)$ of a pair of spaces with coefficients in an abelian group $G$: the homology of the chain complex $(C_n(X)/C_n(A)) \otimes G$.

## Depends on

- [Exact pair of maps and exact sequences of groups](../../../../Algebra/modules/exact-sequence-groups.md)
- [Singular homology functor](../singular-homology-functor.md)
- [Homomorphisms $f_*\colon H_n(X, A; G) \to H_n(Y, B; G)$ induced on relative singular homology by a continuous map of pairs $f\colon (X, A) \to (Y, B)$](relative-homology-induced-homomorphism.md)
- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)

## Proof depends on

- [Exactness of the six-term segments of the long exact homology sequence](../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
