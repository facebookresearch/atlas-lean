# Unary separation when one side contains all nonpowers of two

Let $S_0,S_1\subseteq\mathbb N$, let $2^{\mathbb N}=\{2^j:j\in\mathbb N\}$, and suppose
$\mathbb N\setminus 2^{\mathbb N}\subseteq S_1$. For a letter $a$, write $a^S=\{a^n:n\in S\}$. There
is a regular language containing $a^{S_0}$ and disjoint from $a^{S_1}$ if and only if $S_0$ is
finite and $S_0\cap S_1=\varnothing$.

## Proof idea

If $S_0$ is finite and disjoint from $S_1$, its unary language itself separates. In the other
direction, an infinite regular unary language contains all lengths in some infinite arithmetic
progression. The gaps between successive powers of two eventually exceed the step of the
progression, so it contains a length strictly between two powers. Such a length belongs to $S_1$.

## Depends on

None.

## Proof depends on

- [The pumping lemma for regular languages](../../../regular-languages/automata-and-expressions/the-pumping-lemma-for-regular-languages/pumping.md)

## Sources

- R. S. Thinniyam and G. Zetzsche, [“Regular Separability and Intersection Emptiness Are Independent Problems”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51), FSTTCS 2019, LIPIcs 150, article 51, Problem 2.4 and Lemma 4.5, pp. 51:4 and 51:7.
