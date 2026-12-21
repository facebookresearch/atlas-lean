# Lusin–Novikov uniformization of countable sections

Let $X$ and $Y$ be standard Borel spaces: each carries the Borel σ-algebra of some separable completely metrizable topology. Give $X\times Y$ the product σ-algebra. Suppose $P\subseteq X\times Y$ is Borel and each vertical section $P_x=\{y\in Y:(x,y)\in P\}$ is at most countable, possibly empty.

Then $D=\{x\in X:P_x\ne\varnothing\}$ is Borel. There is a Borel set $U\subseteq P$ with exactly one point in $U_x$ for every $x\in D$.

Moreover, there are Borel domains $D_k\subseteq X$ and Borel functions $f_k:D_k\to Y$, for $k\in\mathbb N$, with

$$
P=\bigcup_{k\in\mathbb N}\{(x,f_k(x)):x\in D_k\}.
$$

The domains may be empty. Each graph is Borel in $X\times Y$.

## Depends on

- [Borel σ-algebra](../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Product σ-algebra from coordinate projections](../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)
- [Sections of a subset of a product](../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/set-sections.md)
- [Measurable function](../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md): on a subset of the first space use the trace σ-algebra.

## Proof depends on

The countable decomposition is the outstanding step below. The measurability of each partial function uses the Borel graph criterion on its Borel domain.

## Expansion

Supply the decomposition of a Borel relation with countable sections into countably many Borel sets with at most one point in each section. Add the injective Borel image theorem for the domains of these pieces, the Borel graph criterion on Borel subspaces and the selection of the first available piece on their union.

## Sources

- Filippo Calderoni, *A Course on Countable Borel Equivalence Relations*, lecture notes dated 29 April 2026, [§1.3, Definition 1.13, p. 5, and Theorem 1.16, p. 6](https://sites.math.rutgers.edu/~fc327/cbers.pdf#page=6), for uniformization, projection and decomposition into Borel partial graphs. For the domains and functions see [§1.2, Corollary 1.8 and Theorems 1.10 and 1.12, p. 5](https://sites.math.rutgers.edu/~fc327/cbers.pdf#page=5); for the conventions see [§1.1, p. 3, and §1.2, Definitions 1.6 and 1.9, pp. 4–5](https://sites.math.rutgers.edu/~fc327/cbers.pdf#page=3).
- Konstantin Slutsky, *Countable Borel Equivalence Relations*, lecture notes, PDF dated 28 February 2016, [§1.2, Theorem 1.2.1, p. 2](https://kslutsky.com/lecture-notes/cber.pdf#page=3), for the projection and decomposition into graphs of Borel functions.
