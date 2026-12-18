# Cutting a Hahn series strictly below an exponent

Let $\Gamma$ be a partially ordered set in which the strict comparison $i<c$ is decidable, and let $A$ be a set with a distinguished zero. A Hahn series $x$ has coefficients $x_i\in A$ and partially well-ordered support $\{i\mid x_i\ne0\}$.

For $c\in\Gamma$, strict truncation $T_c$ is the zero-preserving map from Hahn series to Hahn series defined by

$$ (T_c x)_i=\begin{cases}x_i,&i<c,\\0,&\text{otherwise}.\end{cases} $$

The coefficient at $c$ is discarded. So is a coefficient at any exponent incomparable with $c$.

## Sources

- Sonia L’Innocente and Vincenzo Mantova, [*Factorisation theorems for generalised power series*](https://arxiv.org/pdf/1710.07304v1), arXiv:1710.07304v1 (19 October 2017), §3.2, Definition 3.2.2, p. 9, for the strict lower cutoff among the four truncations defined in the Hahn field with an ordered abelian group of exponents. Partially ordered exponents and coefficients with only a distinguished zero are the setting of the pinned definition.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.truncLT](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Basic.lean#L576 "HahnSeries.truncLT").
