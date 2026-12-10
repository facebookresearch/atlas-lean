# Covering map

Let $E$ and $X$ be topological spaces. A map $p\colon E \to X$ is a *covering map* if every point $x \in X$ satisfies the following two conditions:

- the fibre $p^{-1}(x)$, with the subspace topology of $E$, is a discrete space;
- there is an open set $U \subseteq X$ with $x \in U$ such that $p^{-1}(U)$ is open in $E$ and there is a homeomorphism $h\colon p^{-1}(U) \to U \times p^{-1}(x)$ whose first coordinate is $p$, that is, the first coordinate of $h(e)$ is $p(e)$ for every $e \in p^{-1}(U)$.

A fibre may be empty, in which case $p^{-1}(U)$ is empty for such a set $U$; a covering map need not be surjective.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`IsCoveringMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Covering/Basic.lean#L287 "IsCoveringMap"), in `Mathlib.Topology.Covering.Basic`.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=65), Cambridge University Press, 2002, §1.3, p. 56 (covering spaces, evenly covered sets and sheets; empty preimages are allowed).
