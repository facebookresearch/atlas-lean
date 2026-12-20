# Strict truncation of Hahn series

Let $\Gamma$ be a partially ordered set in which the strict comparison $i<c$ is decidable, and let $A$ be a set with a distinguished zero. A Hahn series $x$ has coefficients $x_i\in A$ and partially well-ordered support $\{i\mid x_i\ne0\}$.

For $c\in\Gamma$, strict truncation $T_c$ is the zero-preserving map from Hahn series to Hahn series defined by

$$ (T_c x)_i=\begin{cases}x_i,&i<c,\\0,&\text{otherwise}.\end{cases} $$

The coefficient at $c$ is discarded. So is a coefficient at any exponent incomparable with $c$.

## Idea

The truncation is taken strictly below the chosen exponent: the coefficient at the cutoff itself is discarded. Seeing the coefficients first explains both the support formula and linearity for module coefficients.

Related reading: [Exponent-indexed coefficient maps do not enlarge the support](../exponent-indexed-coefficient-maps-on-hahn-series/support-graded-coefficient-map.md).

## Statements

- [Cutting a Hahn series strictly below an exponent](strict-cutoff.md)
- [The support of a strictly truncated Hahn series](support-below-the-cut.md)
- [Strict truncation as a linear endomorphism of Hahn series](linear-truncation.md)
