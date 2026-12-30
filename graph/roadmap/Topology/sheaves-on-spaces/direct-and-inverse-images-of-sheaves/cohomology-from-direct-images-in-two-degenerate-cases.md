# Cohomology of a sheaf from its direct images in two degenerate cases

Let $f : X' \to X$ be a continuous map of topological spaces and $\mathcal F$ a sheaf of abelian groups on $X'$, with the higher direct images $R^q f_* \mathcal F$.

1. If $R^q f_* \mathcal F = 0$ for all $q > 0$, then $H^i(X', \mathcal F) \cong H^i(X, f_* \mathcal F)$ for all $i \ge 0$.
2. If $H^p(X, R^q f_* \mathcal F) = 0$ for all $p > 0$ and all $q \ge 0$, then $H^q(X', \mathcal F) \cong H^0(X, R^q f_* \mathcal F)$ for all $q \ge 0$.

These are the cases in which the $E_2$ page of the Leray spectral sequence $H^p(X, R^q f_* \mathcal F) \Rightarrow H^{p+q}(X', \mathcal F)$ is concentrated in the row $q = 0$ or in the column $p = 0$. The proof does not need the spectral sequence.

## Depends on

- [The direct image functor on sheaves](the-direct-image-functor-on-sheaves.md)
- [Cohomology of an abelian sheaf](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cohomology-of-an-abelian-sheaf/statement.md)

## Proof depends on

- [Injective resolutions as augmented complexes](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/projective-and-injective-resolutions/injective-resolutions-as-augmented-complexes/statement.md)
- [An injective sheaf is flasque](../flasque-sheaves/injective-is-flasque.md)
- [Flasque sheaves are acyclic](../flasque-sheaves/subsingleton-sheaf-h-succ-of-is-flasque.md)
- [Global sections of an acyclic sheaf resolution](sections-of-an-acyclic-sheaf-resolution.md): apply when the higher direct images vanish.
- [Global sections of a complex with acyclic terms and cohomology sheaves](sections-of-a-complex-with-acyclic-cohomology-sheaves.md): apply when every direct image sheaf is acyclic for global sections.

## Expansion

Check the source for the two vanishing conditions. For an injective resolution $I^\bullet$ of $\mathcal F$, identify the cohomology sheaves of $f_*I^\bullet$ with $R^qf_*\mathcal F$. Restrictions in each direct image are restrictions over inverse images of opens, so its flasque terms give the acyclicity needed for both comparisons.

## Sources

- The Stacks Project, Tags 01F2 and 01F4.
