# Continuous dependence for the finite-type branching Riccati equation

Let $A$ be a [rate matrix](../../markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md) on a nonempty finite set $E$, acting on column vectors, and let $c>0$. For $f\in[0,\infty)^E$ let $U_tf=u_t$, where $u$ is the [global solution](finite-type-riccati-global-solution.md) of

$$
\dot u_t=Au_t-cu_t^2,\qquad u_0=f,
$$

with the square taken coordinatewise. Then for every $t\ge0$ the map $f\mapsto U_tf$ is continuous from $[0,\infty)^E$ to $\mathbb R^E$.

## Depends on

- [Rate matrix](../../markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Global solution of the finite-type branching Riccati equation](finite-type-riccati-global-solution.md)

## Proof depends on

- [Grönwall's inequality in integral form](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- K. Fleischmann and J. M. Swart, [*Trimmed trees and embedded particle systems*](https://arxiv.org/pdf/math/0410113), *Annals of Probability* 32 (2004), §2.3.1, Lemma 26, for the generator $G$ of a strongly continuous positive semigroup on $C(E)$ with $E$ compact metrizable; it also gives that solutions from nonnegative data are global and nonnegative. Here $E$ is finite, $G=A$, $\alpha=c$ and $\beta=0$.
