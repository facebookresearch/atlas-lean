# Change of basepoint for relative homotopy groups

Let $X$ be a [topological space](../../../../topological-spaces/topological-space.md), let $A \subseteq X$ be a [subspace](../../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md), and let $\gamma \colon [0,1] \to A$ be a [path](../../paths-and-path-homotopies/path-topological-space.md) in $A$ from $x_0 = \gamma(0)$ to $x_1 = \gamma(1)$. For every integer $n \ge 1$, $\gamma$ induces a bijection

$$
\beta_\gamma \colon \pi_n(X, A, x_1) \longrightarrow \pi_n(X, A, x_0)
$$

between [relative homotopy groups](../relative-homotopy-group.md) that depends only on the homotopy class of $\gamma$ in $A$ relative to $\{0, 1\}$, and is a [group isomorphism](../../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md) for every $n \ge 2$.

## Depends on

- [Topological space](../../../../topological-spaces/topological-space.md)
- [Subspace topology](../../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Path in a topological space](../../paths-and-path-homotopies/path-topological-space.md)
- [Relative homotopy groups of a pair of spaces](../relative-homotopy-group.md)
- [Isomorphism of groups](../../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

None.

## Expansion

- Define homotopy of paths relative to endpoints (used without definition in Hatcher, *Algebraic Topology*, Section 4.1, p. 345).
- Prove that for a map $f \colon (I^n, \partial I^n, J^{n-1}) \to (X, A, x_1)$ and a path $\gamma$ in $A$ from $x_0$ to $x_1$, placing a shrunk copy of $f$ in a subcube whose face $I^{n-1}$ lies centered in the matching face of $I^n$ and filling the remaining collar radially by $\gamma$ defines a map $\beta_\gamma \colon \pi_n(X, A, x_1) \to \pi_n(X, A, x_0)$ that is well defined on relative homotopy classes (stated without proof in Hatcher, *Algebraic Topology*, Section 4.1, p. 345).
- Prove that $\beta_\gamma \colon \pi_n(X, A, x_1) \to \pi_n(X, A, x_0)$ depends only on the homotopy class of $\gamma$ in $A$ relative to $\{0, 1\}$ (stated without proof in Hatcher, *Algebraic Topology*, Section 4.1, p. 345).
- Prove that $\beta_\gamma \colon \pi_n(X, A, x_1) \to \pi_n(X, A, x_0)$ is bijective for every $n \ge 1$ (stated without proof in Hatcher, *Algebraic Topology*, Section 4.1, p. 345).
- Prove that $\beta_\gamma \colon \pi_n(X, A, x_1) \to \pi_n(X, A, x_0)$ is a group homomorphism, hence a group isomorphism, for every $n \ge 2$ (stated without proof in Hatcher, *Algebraic Topology*, Section 4.1, p. 345).

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1, p. 345; author's online edition, <https://pi.math.cornell.edu/~hatcher/AT/ATch4.pdf>.
