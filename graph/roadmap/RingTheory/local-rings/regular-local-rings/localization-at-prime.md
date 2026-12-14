# Localization at a prime ideal

Let $R$ be a ring and $S \subset R$ a multiplicative subset. Define a relation on $R \times S$ as follows:

$$
(x, s) \sim (y, t) \Leftrightarrow \exists u \in S \text{ such that } (xt - ys)u = 0
$$

This is an equivalence relation. Let $x/s$ denote the equivalence class of $(x, s)$ and $S^{-1}R$ the set of all equivalence classes. Define addition and multiplication in $S^{-1}R$ as follows:

$$
x/s + y/t = (xt + ys)/st, \quad x/s \cdot y/t = xy/st
$$

Then $S^{-1}R$ becomes a ring under these operations. This ring is called the localization of $R$ with respect to $S$.

Let $R$ be a ring, $S$ a multiplicative subset of $R$ and $M$ an $R$-module. Define a relation on $M \times S$ as follows:

$$
(m, s) \sim (n, t) \Leftrightarrow \exists u \in S \text{ such that } (mt - ns)u = 0
$$

This is an equivalence relation. Denote by $m/s$ the equivalence class of $(m, s)$ and $S^{-1}M$ the set of all equivalence classes. Define the addition and scalar multiplication as follows:

$$
m/s + n/t = (mt + ns)/st,\quad m/s\cdot n/t = mn/st
$$

Then $S^{-1}M$ is an $S^{-1}R$-module. It is called the localization of $M$ with respect to $S$.

No further hypotheses are imposed; $R = 0$ and $M = 0$ are allowed.

Let $R$ be a ring, $M$ an $R$-module, and $\mathfrak p$ a [prime ideal](../../commutative-rings/prime-ideals-and-radicals/prime-ideal.md) of $R$. Let $S = R \setminus \mathfrak p$. Then $S$ is a multiplicative set. Denote by $R_{\mathfrak p}$ and $M_{\mathfrak p}$ the localization of $R$ and $M$ with respect to $S$ respectively. These are called the localization of $R$, respectively $M$, at $\mathfrak p$.

## Depends on

- [Prime ideal of a commutative ring](../../commutative-rings/prime-ideals-and-radicals/prime-ideal.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.9, Definition 10.9.2,
  <https://stacks.math.columbia.edu/tag/00CO>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.9, Definition 10.9.6,
  <https://stacks.math.columbia.edu/tag/07JZ>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.9, Example 10.9.8,
  <https://stacks.math.columbia.edu/tag/02C5>.
