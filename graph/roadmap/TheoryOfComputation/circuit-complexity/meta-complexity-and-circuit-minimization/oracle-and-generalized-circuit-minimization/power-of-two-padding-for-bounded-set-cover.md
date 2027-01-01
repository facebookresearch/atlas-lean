# Power-of-two padding preserves bounded set covers

Let $r$ be a positive integer and let $(1^n,\mathcal S)$ be an instance of
[$r$-bounded set cover](bounded-set-cover-hard-to-approximate.md). Write $[m]=\{1,\ldots,m\}$
for positive integers $m$. Let $N$ be the least power of two at least $n$, allowing $2^0=1$.

In polynomial time one can construct a surjection $p:[N]\to[n]$ with at most two elements
in each fibre and a $2r$-bounded instance $(1^N,\mathcal S')$ with
$\mathcal S'=\{p^{-1}(S):S\in\mathcal S\}$. The map $S\mapsto p^{-1}(S)$ is a bijection
between the two families. For every subfamily $\mathcal C\subseteq\mathcal S$,

$$
\bigcup_{S\in\mathcal C} S=[n]
\quad\Longleftrightarrow\quad
\bigcup_{S\in\mathcal C} p^{-1}(S)=[N].
$$

In particular, the two instances have the same minimum cover size.

## Expansion

A good expansion includes a bound on the size of the padded incidence table and the
running time to produce it from the original table and the unary ground-set size.

## Depends on

- [Bounded set cover is NP-hard to approximate within any constant factor](bounded-set-cover-hard-to-approximate.md)

## Proof depends on

None.

## Sources

- [Bounded set cover is NP-hard to approximate within any constant factor](bounded-set-cover-hard-to-approximate.md), first paragraph, for the definition of an instance and its value only. The padding result is derived here.
