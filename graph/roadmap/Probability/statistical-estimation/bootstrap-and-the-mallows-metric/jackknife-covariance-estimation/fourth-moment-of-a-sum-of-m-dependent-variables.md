# Fourth moment of a sum of M-dependent variables

Let $M\ge0$ be an integer and let $(Y_i)_{i\ge0}$ be an [$M$-dependent](m-dependent-sequence.md) sequence of real random variables with $\mathbb E Y_i=0$ and $\mathbb E Y_i^4\le K$ for all $i$. Then for all integers $a\ge0$ and $N\ge1$

$$
\mathbb E\Bigl(\sum_{i=a}^{a+N-1}Y_i\Bigr)^4\le 3K(M+1)^2N^2 .
$$

## Depends on

- [M-dependent sequence](m-dependent-sequence.md)

## Proof depends on

- [M-dependent sequence](m-dependent-sequence.md), for the independence of terms at distance more than $M$
- [Measurable functions of independent random variables are independent](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md), for the powers of independent terms
- [The integral of a product of independent functions](../../../foundations/independence-and-zero-one-laws/the-integral-of-a-product-of-independent-functio/the-integral-of-a-product-of-independent-functio.md)
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md), for $p=4$
- [Cauchy–Schwarz for finite sums](../../../../Algebra/big-operators/cauchy-schwarz-for-finite-sums/statement.md)

## Expansion

The proof has two steps: the bound $3KN^2$ for independent centred variables, and the decomposition of the sum into $M+1$ sums over the residue classes of the index modulo $M+1$, each of them a sum of independent variables.

## Sources

- W. Hoeffding and H. Robbins, *The central limit theorem for dependent random variables*, Duke Mathematical Journal 15 (1948), 773–780, [doi:10.1215/S0012-7094-48-01568-3](https://doi.org/10.1215/S0012-7094-48-01568-3), for $m$-dependent sequences, as background (not read; unverified).

The bound and its proof are derived here.
