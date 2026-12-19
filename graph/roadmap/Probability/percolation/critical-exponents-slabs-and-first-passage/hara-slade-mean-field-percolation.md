# Hara-Slade mean-field critical behavior of high-dimensional percolation

In sufficiently high dimension, nearest-neighbour Bernoulli percolation has mean-field critical exponents, proved through the lace expansion and the triangle condition.

**Theorem (Hara–Slade).** For bond percolation on $\mathbb Z^d$ with nearest-neighbour edges, let $\theta(p)$ be the probability that the origin lies in an infinite open cluster, $\chi(p)$ the expected size of the cluster of the origin, and $\tau_p(0,x)$ the two-point function. There is $d_0\ge7$ such that for all $d\ge d_0$ the triangle condition $\sum_{x,y\in\mathbb Z^d}\tau_{p_c}(0,x)\tau_{p_c}(x,y)\tau_{p_c}(y,0)<\infty$ holds, and consequently there are constants $0<c<C<\infty$ such that

$$c(p-p_c)\le\theta(p)\le C(p-p_c)\quad(p\downarrow p_c),\qquad c(p_c-p)^{-1}\le\chi(p)\le C(p_c-p)^{-1}\quad(p\uparrow p_c),$$

and $\Pr_{p_c}(|C(0)|\ge n)$ is bounded above and below by constant multiples of $n^{-1/2}$. The same holds for sufficiently spread-out models in every dimension $d>6$.

## Expansion

Derive the lace expansion for the two-point function, expressing it as a convolution equation with a random-walk-like kernel plus correction terms given by laces. Prove by a bootstrap argument that in high dimensions the corrections are small and the two-point function at criticality is bounded by a multiple of the random walk Green function, which yields the triangle condition. Deduce the mean-field exponents from the triangle condition via the Aizenman-Newman and Barsky-Aizenman differential inequalities, which rely on the BK inequality and Russo's formula.

## Depends on

- [No percolation below $p_c$](../sharpness/sharpness-of-the-phase-transition-for-bernoulli/theta-eq-zero-of-lt-pc.md)
- [Exponential decay below $p_c$](../sharpness/sharpness-of-the-phase-transition-for-bernoulli/cross-prob-exp-decay-of-lt-pc.md)

## Proof depends on

- [Van den Berg–Kesten inequality](../../correlation-inequalities/harris-fkg-bk/van-den-berg-kesten-inequality/bk-inequality.md)
- [Russo's formula](../sharpness/russo-s-formula-for-percolation/russo-derivative.md)
- [Exponential decay below $p_c$](../sharpness/sharpness-of-the-phase-transition-for-bernoulli/cross-prob-exp-decay-of-lt-pc.md)

## Sources

- T. Hara and G. Slade, Mean-field critical behaviour for percolation in high dimensions, Communications in Mathematical Physics 128 (1990), 333-391, <https://doi.org/10.1007/BF02108785>.
- G. Grimmett, Percolation, 2nd ed., Springer (1999), Chapter 10, <https://doi.org/10.1007/978-3-662-03981-6>.
