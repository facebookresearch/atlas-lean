# Segment code for a two-counter configuration

Let $\Delta$ be a finite set of transition labels, and let $c_1,c_2,\#,\mathit{beg},\mathit{pad}$ be five distinct symbols outside $\Delta$. Put $AP=\Delta\cup\{c_1,c_2,\#,\mathit{beg},\mathit{pad}\}$. For a label $\delta\in\Delta$ and a valuation $\nu:\{1,2\}\to\mathbb N$, with $0\in\mathbb N$, a segment coding $(\delta,\nu)$ is a finite word over $2^{AP}$ of the form

$$
\{\mathit{beg},\delta\}\,P_1\cdots P_m\,\{\mathit{pad}\}^{k},
$$

where $m=\max\{\nu(1),\nu(2)\}$ and $k\ge 1$ is an integer. For each $1\le i\le m$, the letter $P_i$ is a nonempty subset of $\{\#,c_1,c_2\}$, with $\#\in P_i$ exactly when $i$ is odd and $c_\ell\in P_i$ exactly when $i\le\nu(\ell)$ for each $\ell\in\{1,2\}$. For $m=0$ there are no counter letters. The exponent $k$ denotes $k$ copies of the padding letter.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Bozzelli, A. Peron, and C. Sánchez, "Expressiveness and Decidability of Temporal Logics for Asynchronous Hyperproperties", CONCUR 2022, LIPIcs 243, article 27, doi:10.4230/LIPIcs.CONCUR.2022.27; arXiv:2207.02956v1, Section 3.1, proof sketch of Theorem 3.6, definition of a segment.
