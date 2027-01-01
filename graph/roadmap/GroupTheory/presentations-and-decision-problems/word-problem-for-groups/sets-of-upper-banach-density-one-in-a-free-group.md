# Subsets of a free group with upper Banach density one

Let $\mathbb F$ be the free group on a finite nonempty set $X$, and let $B_n$ be the set of its elements of word length at most $n$. The **upper Banach density** of $S\subseteq\mathbb F$ is

$$
\limsup_{n\to\infty}\ \max_{\omega\in\mathbb F}\frac{|S\cap\omega B_n|}{|B_n|} .
$$

1. The upper Banach density of $S$ is $1$ if and only if for every $n\ge0$ there is $\omega\in\mathbb F$ with $\omega B_n\subseteq S$.
2. If $S$ is generic, that is, $|S\cap B_n|/|B_n|\to1$, then its upper Banach density is $1$.

If $\omega B_m\subseteq S$ holds for no $\omega$, then the upper Banach density of $S$ is at most $1-|B_m|^{-2}$.

## Depends on

- [Group](../../group-basics/group.md)

## Proof depends on

None.

## Expansion

First compare the definition with the cited one. The proof counts, for each point of a smaller ball, a nearby point outside $S$.

## Sources

- A. Carnevale and M. Cavaleri, "Partial word and equality problems and Banach densities", Advances in Mathematics 368 (2020), article 107133, https://doi.org/10.1016/j.aim.2020.107133, in the numbering of arXiv:1811.11134v3, Definition 2.1, Proposition 2.2 and Remark 2.3 (not read; unverified), for the notion and the two assertions.
- The proof given with this page is derived here.
