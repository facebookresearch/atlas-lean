# Multiplying counter machines

A multiplying counter machine has a finite set of states $Q$, distinct initial and final states $q_0,q_f\in Q$, and one integer-valued register. Its finite set of multiplicands is

$$
C=\left\{2,3,5,7,\frac12,\frac13,\frac15,\frac17\right\}.
$$

Its program is a set of rules $(q,c,p,r)\in Q\times C\times Q\times Q$, with at most one rule for each first component $q$. There is no rule whose first component is $q_f$ and no rule whose last component is $q_0$.

A configuration is a pair $(q,n)\in Q\times\mathbb Z$. A rule $(q,c,p,r)$ gives the step

$$
(q,n)\longmapsto
\begin{cases}
(p,cn),&cn\in\mathbb Z,\\
(r,n),&cn\notin\mathbb Z.
\end{cases}
$$

Thus a failed division moves to state $r$ (possibly $q$ itself) and leaves the register unchanged. The final state has no outgoing step. Write $\vdash_M^*$ for zero or more steps of machine $M$. When $n\ge0$, the source writes the configuration as the unary word $qa^n$; the representation theorem starts with a positive register value.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Kutrib and A. Malcher, *Reversible Computations of One-Way Counter Automata*, NCMA 2022, EPTCS 367, pp. 126–142, Section 4, p. 137, definition immediately before Theorem 10, <https://doi.org/10.4204/EPTCS.367.9>. The version read is [arXiv:2208.14720v1](https://arxiv.org/abs/2208.14720v1).
