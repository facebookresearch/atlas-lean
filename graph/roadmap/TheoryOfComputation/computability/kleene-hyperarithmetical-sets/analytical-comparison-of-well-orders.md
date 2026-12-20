# Analytical comparison with a computable well-order

Let $W$ be the set of indices of computable well-orders, with order type
$\|e\|$ for $e\in W$. There are binary relations $C_\Sigma$ and $C_\Pi$ on
natural numbers in the function-oracle lightface classes $\Sigma^1_1$ and
$\Pi^1_1$, respectively, such that for every $s\in W$ and every $e\in\mathbb N$,

$$
C_\Sigma(e,s)\quad\Longleftrightarrow\quad
(e\in W\text{ and }\|e\|\le\|s\|)\quad\Longleftrightarrow\quad C_\Pi(e,s).
$$

There is no requirement that the two relations agree at $s\notin W$.

## Depends on

- [Analytical hierarchy](../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [Indices of computable well-orders](computable-well-order-indices.md)

## Sources

- Y. N. Moschovakis, *Hyperarithmetical Sets*, in E. G. Omodeo and A. Policriti (eds.), *Martin Davis on Computability, Computational Logic, and Mathematical Foundations*, Springer, 2017, pp. 187–208. [Author's 9 November 2016 version](https://www.math.ucla.edu/~ynm/papers/hyp.pdf), Lemma 3E.2.
