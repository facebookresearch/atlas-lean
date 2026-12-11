# Simple exclusion process (SSEP, ASEP, and TASEP)

The simple exclusion process on $\mathbb{Z}$ with jump probabilities $p, q \ge 0$ ($p + q = 1$) moves particles independently at rate $1$ to $x+1$ (prob. $p$) or $x-1$ (prob. $q$), suppressing jumps onto occupied sites.

Fix parameters $p, q \ge 0$ with $p + q = 1$. On the compact configuration space $X = \{0, 1\}^{\mathbb{Z}}$ (where $\eta(x) = 1$ indicates a particle at $x$ and $\eta(x) = 0$ an empty site), let $\eta^{x, y}$ denote $\eta$ with the occupation variables at $x$ and $y$ swapped. The **one-dimensional asymmetric simple exclusion process (ASEP)** is the Feller Markov process on $X$ with generator on cylinder functions

$$
(\mathcal{L}_{p,q} f)(\eta) = \sum_{x \in \mathbb{Z}} \Bigl(p\, \eta(x)(1 - \eta(x+1)) + q\, \eta(x+1)(1 - \eta(x))\Bigr) \bigl(f(\eta^{x, x+1}) - f(\eta)\bigr).
$$

The special case $p = q = 1/2$ is the **symmetric simple exclusion process (SSEP)** (defined analogously on any countable graph with symmetric transition kernel $p(x, y)$), and the extreme case $p = 1, q = 0$ is the **totally asymmetric simple exclusion process (TASEP)**.

## Depends on

- [Liggett's Hille–Yosida construction of infinite-volume interacting particle systems](liggett-feller-semigroup-existence-for-ips.md)

## Proof depends on

- [Liggett's Hille–Yosida construction of infinite-volume interacting particle systems](liggett-feller-semigroup-existence-for-ips.md)

## Sources

- T. M. Liggett, *Interacting Particle Systems*, Classics in Mathematics, Springer (2005), [Springer](https://link.springer.com/book/10.1007/b138374), Chapter VIII, Section 1 (pp. 361–368).
- T. M. Liggett, *Stochastic Interacting Systems: Contact, Voter and Exclusion Processes*, Grundlehren der mathematischen Wissenschaften 324, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-03990-8), Chapter III, Section 1.
