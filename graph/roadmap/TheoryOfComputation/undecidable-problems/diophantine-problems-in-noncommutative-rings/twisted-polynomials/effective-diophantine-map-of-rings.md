# Effective Diophantine maps between rings with named constants

Let $R$ and $S$ be rings, each with a fixed finite language of ring operations and named constants. Code finite systems of equations in each language. A map $d:R\to S$ is effective Diophantine if there is an algorithm that, from any input system on a tuple of variables $\mathbf x$ over $R$, produces a system on a tuple $(\mathbf z,\mathbf y)$ over $S$ such that

$$
\{\mathbf z:\exists\mathbf y\; (\mathbf z,\mathbf y)\text{ solves the output}\}
=\{d(\mathbf x):\mathbf x\text{ solves the input}\}.
$$

Here $d$ is applied coordinatewise, $\mathbf z$ has the same length as $\mathbf x$, and $\mathbf y$ consists of auxiliary variables. The translation acts on finite systems, not on a list of their solutions.

## Depends on

- [Finite systems of equations in a ring with named constants](systems-of-ring-equations.md)

## Proof depends on

None.

## Sources

- A. Eggink, [*Hilbert’s Tenth Problem for some Noncommutative Rings*](https://arxiv.org/abs/2410.03485v1), arXiv:2410.03485v1, §5, Definition 5.0.3 and the paragraph following it (Diophantine images and effectivity).
- A. Eggink, [*Diophantine Maps*](https://studenttheses.uu.nl/handle/20.500.12932/47603), Utrecht University master’s thesis (2024), Definition 4.3.1; here both languages are ring languages with named constants.
