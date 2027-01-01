# Monotone nearest-neighbour rates on a product of chains

Let $m\ge1$, $K_1,\dots,K_m\ge1$ and $S=\prod_{i=1}^m\{0,1,\dots,K_i\}$ with the order in every component. Let $e_i$ be the $i$-th unit vector. Consider the [rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md) on $S$ for which $x$ moves to $x+e_i$ with the rate $u_i(x)\ge0$ if $x_i<K_i$, and to $x-e_i$ with the rate $v_i(x)\ge0$ if $x_i>0$, and all other moves have the rate $0$.

This rate matrix is [monotone](monotone-transition-semigroups-on-a-finite-ordered-set.md) if and only if, for all $x\le y$ and all $i$ with $x_i=y_i$,

$$
u_i(x)\le u_i(y)\ \text{ if }x_i<K_i,\qquad v_i(x)\ge v_i(y)\ \text{ if }x_i>0 .
$$

In particular it is monotone if $u_i(x)$ and $v_i(x)$ depend on $x_i$ only, whatever the law at the start is. In this case let $P_i(t)$ be the transition function of the chain on $\{0,\dots,K_i\}$ with these rates. Then the [transition function](ctmc-transition.md) on $S$ is

$$
P(t)(x,y)=\prod_{i=1}^mP_i(t)(x_i,y_i),\qquad t\ge0,
$$

so the components are independent chains if the start is a fixed state, or more generally if the law at the start is a product. For other laws at the start they need not be independent.

## Depends on

- [Rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Monotone transition semigroups on a finite ordered set](monotone-transition-semigroups-on-a-finite-ordered-set.md)

## Proof depends on

- [Monotone transition semigroups on a finite ordered set](monotone-transition-semigroups-on-a-finite-ordered-set.md), for the criterion with upper sets
- [Kolmogorov backward equation](has-deriv-at-ctmc-transition-backward.md), for the product formula

## Expansion

Compare the condition with the attractive rates of an interacting particle system, the case of two states for each component.

## Sources

- T. M. Liggett, *Interacting Particle Systems*, Classics in Mathematics, Springer, 2005, <https://link.springer.com/book/10.1007/b138374>, Chapter III: background, for attractive spin systems.

The statement in this form and its proof are derived here.
