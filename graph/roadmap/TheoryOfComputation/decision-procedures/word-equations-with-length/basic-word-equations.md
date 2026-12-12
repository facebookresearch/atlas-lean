# Basic quadratic word equations

Let $E$ be a quadratic word equation $\alpha=\beta$, and let $\operatorname{qv}(E)$ be the set of variables occurring exactly twice in $\alpha\beta$. A prefix is *proper* here when it is neither empty nor the whole word. The equation $E$ is **decomposable** if there are proper prefixes $\alpha'$ of $\alpha$ and $\beta'$ of $\beta$ such that

$$
\operatorname{var}(\alpha')\cap\operatorname{qv}(E)
=
\operatorname{var}(\beta')\cap\operatorname{qv}(E).
$$

It is **indecomposable** otherwise, and it is **basic** if it is indecomposable and $\alpha,\beta\in\operatorname{qv}(E)^*$. In particular, the two sides of a basic regular word equation are permutations of the same set of variables.

## Depends on

- [Nielsen transformations of quadratic word equations](nielsen-transformations.md)
- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)

## Proof depends on

None.

## Sources

- Joel D. Day and Florin Manea, "On the structure of solution-sets to regular word equations", *Theory of Computing Systems* 68 (2024), 662–739, <https://doi.org/10.1007/s00224-021-10058-5>, Section 2 (proper prefixes and $\operatorname{qv}$) and Definition 4.1.
