# Bounded polynomial positivity with a sign outside the range

Let $A\subseteq\mathbb N=\{0,1,\ldots\}$ be recursively enumerable, meaning that some Turing machine halts on precisely the inputs in $A$. There are polynomials $B\in\mathbb Z[a,b,c]$ and $W\in\mathbb Z[a,b,c,f]$ with the following properties.

1. For every $a\in\mathbb N$,

    $$
    a\in A\quad\Longleftrightarrow\quad\exists b,c\in\mathbb N\ \ \forall f\in\mathbb N:\ f\le B(a,b,c)\ \Longrightarrow\ W(a,b,c,f)>0 .
    $$

2. For all integers $a,b,c$, also negative ones, and every integer $f$ with $f<0$ or $f>B(a,b,c)$, we have $W(a,b,c,f)\ge0$.
3. If moreover $a,b,c\ge0$, then $W(a,b,c,f)>0$ for every integer $f$ with $f<0$ or $f>B(a,b,c)$.

Item 1 alone is the page on [bounded polynomial positivity](bounded-polynomial-positivity-represents-enumerable-sets.md). By item 3 the inequality $W>0$ can fail only in the tested range if $a,b,c\ge0$. For parameters of any sign item 2 gives only $W\ge0$ outside this range: $W$ can be $0$ there, when a modulus of the interval representation is $0$.

## Depends on

- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Two nonnegative parameters represent enumerable sets by intervals](two-parameter-interval-representation-of-enumerable-sets.md)
- [One bounded product test for simultaneous interval conditions](shifted-product-test-for-interval-multiples.md)
- [A bounded positivity test for a multiple in an open interval](bounded-positivity-test-for-an-interval-multiple.md), for the sign outside the tested range

## Expansion

Compare the polynomials with the ones in the cited article.

## Sources

- Yuri Matiyasevich and Julia Robinson, *Two Universal 3-Quantifier Representations of Recursively Enumerable Sets*, Teoriya Algorifmov i Matematicheskaya Logika (1974), pp. 112–123, [English translation](https://arxiv.org/abs/0802.1052v1), §§6–7, Lemma 3, Lemma 4 and Theorem 2 (not read; unverified): background, for the product test.
- The statement in this form and its proof are derived here.
