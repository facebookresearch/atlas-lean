# The Grigorchuk–Cohen cogrowth criterion

Let $F_m$ be free on a fixed basis $X$ of finite size $m\ge 2$ and let $N$ be any normal subgroup of $F_m$. Then the discrete quotient $F_m/N$ admits a left-invariant mean if and only if its reduced cogrowth is maximal:

$$
\gamma_X(N)=2m-1.
$$

Here $\gamma_X(N)$ is the upper limit of the $n$th roots of the numbers of elements of $N$ of reduced length exactly $n$ in $F_m$. There is no requirement that the quotient be infinite or that $N$ be nontrivial.

## Depends on

- [Reduced cogrowth of a free presentation](reduced-cogrowth-of-a-free-presentation.md)
- [Free group](../../../../GroupTheory/free-groups/free-group.md)
- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md)
- [Left-invariant mean on a group](../left-invariant-mean.md)

## Proof depends on

- [Kesten's spectral radius criterion for amenability](kesten-spectral-radius-criterion-for-amenability.md), for uniform walks on symmetric generating sets
- [Cauchy–Hadamard formula for a complex power series](../../../../Analysis/sequences-and-series/power-series/cauchy-hadamard-complex-power-series.md)

## Expansion

- Recover the bound $2m-1$ from the sizes of free-group spheres. Treat the trivial kernel separately before using any formula involving division by the cogrowth.
- Extend the norm test to the symmetric measure obtained by projecting the $2m$ letters. Retain all multiplicities, including at the identity, and distinguish the sum of translations from its average.
- For nontrivial kernel, relate the series counting arbitrary return words to the series counting reduced returns by the resolvent identity. Justify the comparison of convergence radii and the choice of branch in the norm formula.

## Sources

- R. Szwarc, [*A short proof of the Grigorchuk–Cohen cogrowth theorem*](https://www.math.uni.wroc.pl/~szwarc/pdf/cogrowth.pdf), *Proc. Amer. Math. Soc.* 106 (1989), no. 3, pp. 663–665, p. 663 (normalization and Theorem 1 for nonnegative symmetric summable weights with generating support), p. 664 (Theorem 3 for the equivalence; proof of Theorem 2, equation (*) for the series comparison).
