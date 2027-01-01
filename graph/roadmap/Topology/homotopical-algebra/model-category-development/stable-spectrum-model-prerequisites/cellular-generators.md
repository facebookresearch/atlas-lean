# Cellular generating families

A model category $C$ is **cellular** if it admits generating cofibrations $I$ and generating trivial cofibrations $J$ making it cofibrantly generated and satisfying all three conditions:

1. Every source and target of a map in $I$ is compact relative to $I$.
2. The sources of the maps in $J$ are small relative to the cofibrations.
3. Every cofibration $A\to B$ is an effective monomorphism: it equalizes the two inclusions $B\rightrightarrows B\amalg_A B$ universally.

For the first condition, a presentation of a relative $I$-cell complex is a transfinite composite of pushouts of coproducts of members of $I$, with the individual summands recorded as cells. A subcomplex starts at the same object and uses subsets of the cells at each stage, with their attaching maps factored through the corresponding stages of the subcomplex. Its size counts all its cells. An object $P$ is compact relative to $I$ if there is a cardinal $\kappa$ such that, for every such presentation, each map from $P$ to its target factors through a subcomplex of size at most $\kappa$.

## Depends on

- [Cofibrant generation data](../../../not-yet-classified/cofibrant-generation-data.md)

## Sources

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://arxiv.org/pdf/math/0004051v3), *Journal of Pure and Applied Algebra* **165** (2001), 63–127; author version arXiv:math/0004051v3, Appendix A, Definitions A.1, A.3 and A.5–A.7, pp. 42–43.
