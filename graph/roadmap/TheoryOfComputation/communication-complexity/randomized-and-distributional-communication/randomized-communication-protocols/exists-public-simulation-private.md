# Public simulation of independent private coins

Let $p$ be a private-coin protocol whose
parties draw their seeds independently and uniformly from nonempty finite sets $A$ and $B$.
There exists a public-coin protocol $P$ with a uniform seed in $A\times B$ whose communication
cost equals the depth of $p$. For every Boolean function $f$ of the parties' inputs and every
input pair $(x,y)$, this same $P$ has exactly the error probability of $p$ on $(x,y)$ for $f$.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644) (not read; unverified). T. Roughgarden, [*Communication Complexity (for Algorithm Designers)*](https://arxiv.org/abs/1509.06257v1), September 2015, §2.2, p. 21, states that public random bits simulate independent private coins without loss. The finite seed-pair construction and exact inputwise error identity are proved here.
