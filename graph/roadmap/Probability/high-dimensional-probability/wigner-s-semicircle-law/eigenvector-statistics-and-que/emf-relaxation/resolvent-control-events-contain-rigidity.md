# The resolvent control event contains rigidity and delocalization

The event on which the isotropic and averaged local laws hold along the flow is contained in the eigenvalue rigidity and eigenvector delocalization events at any larger exponent, once $N$ is large.

**Lemma.** Fix $N \ge 2$ and a deterministic real unit vector $\mathbf{q} \in \mathbb{R}^N$, and let $A_1(\mathbf{q}, \omega, \xi, N)$, $A_2(\omega, N)$ and $A_3(\omega, N)$ be the [resolvent control events](resolvent-control-events.md). For $\omega \ge 2\xi > 0$ and every $\omega' > \omega$ there is $N_0(\omega, \omega', \xi)$ such that for every $N \ge N_0$,

$$
A_1(\mathbf{q}, \omega, \xi, N) \subseteq A_2(\omega', N) \cap A_3(\omega', N).
$$

## Depends on

- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)

## Proof depends on

- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)
- [Helffer–Sjöstrand functional calculus formula](../../local-laws-and-rigidity/helffer-sjostrand-functional-calculus-formula.md)

## Expansion

The inclusion is deterministic. Delocalization follows from the isotropic bound at $\eta = N^{-1+\omega}$: since $\operatorname{Im}\langle \mathbf{q}, G(\lambda_k(t) + i\eta)\mathbf{q}\rangle \ge \langle \mathbf{q}, \mathbf{u}_k(t)\rangle^2/\eta$ and $\operatorname{Im} m \le 1$,

$$
\langle \mathbf{q}, \mathbf{u}_k(t)\rangle^2 \le N^{-1+\omega}\bigl( 1 + N^{\xi - \omega/2} + N^{\xi - \omega} \bigr) \le 3 N^{-1+\omega}
$$

when $\omega \ge 2\xi$, which is below $N^{-1+\omega'}$ for large $N$. At the exponent $\omega$ itself the bound does not close: in the middle of the spectrum $\operatorname{Im} m$ is close to $1$ and the error term is positive. Rigidity follows from the averaged bound by the Helffer–Sjöstrand formula, which turns control of the Stieltjes transform down to the scale $N^{-1+\omega}$ into control of the counting function and hence of the eigenvalue locations, up to constant and logarithmic factors that the slack $\omega' > \omega$ absorbs. The source states the inclusion at the same exponent, for $\omega > \xi$, and calls it standard. A good expansion links a page for the delocalization bound and one for the rigidity step.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 4, equations (4.4), (4.5) and (4.6) with the remark after (4.6) that $A_1 \subset A_2 \cap A_3$ by standard arguments.
