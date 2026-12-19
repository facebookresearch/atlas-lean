# Relative bound for real equiangular lines

Let $d$ and $n$ be positive integers. Choose a unit vector $v_i$ along each of $n$ distinct
lines through the origin in $\mathbb{R}^d$. Suppose that $|\langle v_i,v_j\rangle|=\alpha$
for every $i\ne j$, where $0\le\alpha<1$. If $d\alpha^2<1$, then

$$
n\le \frac{d(1-\alpha^2)}{1-d\alpha^2}.
$$

Equality holds precisely when the unit vectors form a tight frame: writing them as columns,
$\sum_{i=1}^n v_i v_i^{\mathsf T}=(n/d)I_d$, where $I_d$ is the identity matrix.

Source: Igor Balla, [*Equiangular lines via matrix projection*](https://arxiv.org/pdf/2110.15842v5#page=4), Adv. Math. 482 (2025), article 110620, doi:10.1016/j.aim.2025.110620; locators as in arXiv:2110.15842v5: §1.2, p. 4, the relative bound and its equality case.

## Depends on

- [Equiangular systems of unit vectors](equiangular-lines.md)

## Proof depends on

- [Welch lower bound on mutual coherence](../../../../ComputerScience/machine-learning/transformers-and-language-models/mechanistic-interpretability/welch-lower-bound-on-mutual-coherence.md)
