# Comparison for the finite-type branching Riccati equation

Let $A$ be a [rate matrix](../../markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md) on a nonempty finite set $E$, acting on column vectors, and let $c>0$ and $T>0$. Let $u,v:[0,T]\to\mathbb R^E$ be continuously differentiable, with squares and inequalities taken coordinatewise, and suppose that

$$
\dot u_t=Au_t-cu_t^2,\qquad \dot v_t\le Av_t-cv_t^2\qquad(0\le t\le T),\qquad v_0\le u_0 .
$$

Then $v_T\le u_T$. If instead $\dot v_t\ge Av_t-cv_t^2$ on $[0,T]$ and $v_0\ge u_0$, then $v_T\ge u_T$.

## Depends on

- [Rate matrix](../../markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)

## Sources

- K. Fleischmann and J. M. Swart, [*Trimmed trees and embedded particle systems*](https://arxiv.org/pdf/math/0410113), *Annals of Probability* 32 (2004), §2.3.1, Lemma 25, for the generator $G$ of a strongly continuous positive semigroup on $C(E)$ with $E$ compact metrizable. Here $E$ is finite, $G=A$, $\alpha=c$ and $\beta=0$, and every vector belongs to the generator domain.
