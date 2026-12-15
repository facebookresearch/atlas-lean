# Change of basepoint isomorphism for higher homotopy groups

Let $X$ be a [topological space](../../../../topological-spaces/topological-space.md), let $\gamma \colon [0,1] \to X$ be a [path](../../paths-and-path-homotopies/path-topological-space.md) from $x_0 = \gamma(0)$ to $x_1 = \gamma(1)$, and let $n \ge 1$ be an integer. Shrinking the domain of each map $f \colon (I^n, \partial I^n) \to (X, x_1)$ to a concentric subcube of $I^n$ and inserting $\gamma$ along each radial segment between that subcube and $\partial I^n$ produces a map $\gamma f \colon (I^n, \partial I^n) \to (X, x_0)$ such that

$$
\beta_\gamma \colon \pi_n(X, x_1) \longrightarrow \pi_n(X, x_0), \qquad \beta_\gamma([f]) = [\gamma f],
$$

is a well-defined [group isomorphism](../../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md) between [homotopy groups](../homotopy-group.md) that depends only on the homotopy class of $\gamma$ relative to $\{0, 1\}$, with inverse $\beta_{\bar\gamma}$ where $\bar\gamma$ is the [inverse path](../../paths-and-path-homotopies/inverse-path.md) of $\gamma$.

## Depends on

- [Topological space](../../../../topological-spaces/topological-space.md)
- [Path in a topological space](../../paths-and-path-homotopies/path-topological-space.md)
- [Reverse of a path](../../paths-and-path-homotopies/inverse-path.md)
- [Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate](../homotopy-group.md)
- [Isomorphism of groups](../../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

None.

## Expansion

- Define homotopy of paths relative to endpoints (used without definition in Hatcher, *Algebraic Topology*, Section 4.1, p. 341).
- Define concatenation of paths $\gamma \eta$ when $\gamma(1) = \eta(0)$ (used without definition in Hatcher, *Algebraic Topology*, Section 4.1, p. 341).
- Prove that a homotopy of $\gamma$ relative to $\{0, 1\}$ or of $f$ relative to $\partial I^n$ induces a homotopy of $\gamma f$ relative to $\partial I^n$ (stated without proof in Hatcher, *Algebraic Topology*, Section 4.1, p. 341).
- Prove that $\gamma(f + g) \simeq \gamma f + \gamma g$ relative to $\partial I^n$ for $n \ge 1$ (stated without proof in Hatcher, *Algebraic Topology*, Section 4.1, p. 341).
- Prove that $(\gamma \eta) f \simeq \gamma(\eta f)$ relative to $\partial I^n$ for composable paths $\gamma, \eta$ (stated without proof in Hatcher, *Algebraic Topology*, Section 4.1, p. 341).
- Prove that $1 f \simeq f$ relative to $\partial I^n$ for the constant path $1$ at $x_1$ (stated without proof in Hatcher, *Algebraic Topology*, Section 4.1, p. 341).

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1, pp. 341–342; author's online edition, <https://pi.math.cornell.edu/~hatcher/AT/ATch4.pdf>.
