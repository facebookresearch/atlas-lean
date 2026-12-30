# Computable well-order indices are lightface $\Pi^1_1$-hard

The set $W$ of indices of computable well-orders of subsets of $\mathbb N$
is $\Pi^1_1$-hard for the function-oracle analytical hierarchy. That is,
for every $A\subseteq\mathbb N$ in that $\Pi^1_1$ class there is a total
computable injection $g:\mathbb N\to\mathbb N$ such that, for every $x$,
$x\in A$ if and only if $g(x)\in W$. This asserts hardness, not membership
of $W$ in $\Pi^1_1$.

## Depends on

- [$\Pi^1_n$-hardness under injective reductions](../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi-hard.md)
- [Indices of computable well-orders](computable-well-order-indices.md)

## Proof depends on

- [Kleene's normal form for lightface $\Pi^1_1$ sets](kleene-pi-one-one-normal-form.md)
- [Number parametrization of lightface $\Pi^1_1$ relations](pi-one-one-number-parametrization.md)
- [Parametrized s-m-n theorem](../exists-computable-code.md)

## Sources

- Y. N. Moschovakis, *Hyperarithmetical Sets*, in E. G. Omodeo and A. Policriti (eds.), *Martin Davis on Computability, Computational Logic, and Mathematical Foundations*, Springer, 2017, pp. 187–208. [Author's 9 November 2016 version](https://www.math.ucla.edu/~ynm/papers/hyp.pdf), Lemma 3E.3, the injective reduction clause and its proof by the Kleene–Brouwer ordering. Only the reduction for each $A$, not uniformity in a code for $A$, is claimed here.
