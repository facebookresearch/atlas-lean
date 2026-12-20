# Expected number of high circle averages on a net

Let $D$ be a bounded simply connected planar domain with smooth boundary. Let $h_r(z)$ be the circle averages of its zero-boundary Gaussian free field with unit logarithmic variance coefficient. Fix $a,\varepsilon,C>0$ and $0<\zeta<1$. For integers $n\ge 2$ put

$$
r_n=n^{-1/\varepsilon},\qquad \delta_n=C(\log n)^{\zeta-1}.
$$

Take a deterministic maximal $r_n^{1+\varepsilon}$-separated set of centers $z_{nj}$ in $D$ (distinct centers are at least this distance apart). Count only centers where the circle fits:

$$
I_n=\left\{j:\operatorname{dist}(z_{nj},\partial D)>r_n,\quad
h_{r_n}(z_{nj})\ge\sqrt{2}(\sqrt a-\delta_n)\log(1/r_n)\right\}.
$$

As $n\to\infty$ the expected count satisfies

$$
\mathbb E|I_n|=O\!\left(r_n^{a-2(1+\varepsilon)-o(1)}\right),
$$

where the loss in the exponent tends to zero.

## Depends on

- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)

## Proof depends on

- [Two-sided Gaussian tail](../../high-dimensional-probability/generic-chaining-and-gaussian-processes/gaussian-real-abs-tail.md)

## Expansion

Link a packing bound for the separated centers and the uniform variance bound needed in the Gaussian tail estimate. The threshold here is deterministic; the estimate is not a covering assertion.

## Sources

- X. Hu, J. Miller and Y. Peres, *Thick points of the Gaussian free field*, Ann. Probab. 38 (2010), [arXiv:0902.3842v3](https://arxiv.org/abs/0902.3842v3), §2, p. 8, definition of $B(z,t)=\sqrt{2\pi}F(z,e^{-t})$; §3.1, proof of Lemma 3.1, pp. 12–13, definition of $I_n$ and (3.1), here counting admissible circles only.
