# Cohomology of a sheaf from its direct images in two degenerate cases

Let $f : X' \to X$ be a continuous map of topological spaces and $\mathcal F$ a sheaf of abelian groups on $X'$, with the higher direct images $R^q f_* \mathcal F$.

1. If $R^q f_* \mathcal F = 0$ for all $q > 0$, then $H^i(X', \mathcal F) \cong H^i(X, f_* \mathcal F)$ for all $i \ge 0$.
2. If $H^p(X, R^q f_* \mathcal F) = 0$ for all $p > 0$ and all $q \ge 0$, then $H^q(X', \mathcal F) \cong H^0(X, R^q f_* \mathcal F)$ for all $q \ge 0$.

These are the cases in which the $E_2$ page of the Leray spectral sequence $H^p(X, R^q f_* \mathcal F) \Rightarrow H^{p+q}(X', \mathcal F)$ is concentrated in the row $q = 0$ or in the column $p = 0$. The proof does not need the spectral sequence.

## Depends on

- [The direct image functor on sheaves](the-direct-image-functor-on-sheaves.md)
- [Cohomology of an abelian sheaf](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cohomology-of-an-abelian-sheaf/statement.md)

## Proof depends on

- [An injective sheaf is flasque](../flasque-sheaves/injective-is-flasque.md)
- [Flasque sheaves are acyclic](../flasque-sheaves/subsingleton-sheaf-h-succ-of-is-flasque.md)
- [Delta bijective of acyclic middle](../flasque-sheaves/delta-bijective-of-acyclic-middle.md), for assertion 2

## Expansion

A good expansion takes the direct image of an injective resolution of $\mathcal F$, a complex of flasque sheaves, and splits it into short exact sequences.

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, Tags 01F2 and 01F4 (not read; unverified).

The proof is derived here.
