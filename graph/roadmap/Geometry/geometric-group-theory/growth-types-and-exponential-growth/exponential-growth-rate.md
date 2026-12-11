# A finitely generated group has exponential growth type exactly when its growth rate exceeds one

Let $G$ be a finitely generated group with a finite generating family $S$ indexed by $\{0,\ldots,k-1\}$ for some $k\in\mathbb N$, natural-radius growth function $\beta_{G,S}:\mathbb N\to\mathbb N$ counting closed word balls, and real growth rate $\varrho_{G,S}=\limsup_{n\to\infty}\beta_{G,S}(n)^{1/n}$. The roots use real exponentiation after casting the cardinalities to $\mathbb R$, with the convention $1/0=0$; limits are along natural numbers. The generating family may be empty, and the group may be finite. Then:

1. The sequence $\beta_{G,S}(n)^{1/n}$ converges to $\varrho_{G,S}=\inf_{n\ge1}\beta_{G,S}(n)^{1/n}$, where the infimum ranges over positive natural numbers.
2. The rate $\varrho_{G,S}$ exceeds $1$ if and only if the extension $r\mapsto\beta_{G,S}(\lceil r\rceil)$ to nonnegative real radii is quasi-equivalent to $r\mapsto e^r$.

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Proposition 5.4.1, parts 1 and 2, and Proposition 5.1.3, part 1.
