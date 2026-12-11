# Complemented degrees below a degree

Let $a$ be the primitive recursive many-one degree of a computable, non-primitive-recursive set $A\subseteq\mathbb N$. The complemented part of the lower cone of $a$ is

$$
B(a)=\{b\in\mathbf C_m^{\mathrm{pr}}:\exists c\in\mathbf C_m^{\mathrm{pr}}\;(b\vee c=a\ \land\ b\wedge c=0)\}.
$$

Here $0$ is the least degree, and $b\wedge c=0$ means that every common lower bound of $b$ and $c$ equals $0$. This is an order condition, not an assumption of a total meet operation. The ordering on $B(a)$ is the inherited degree ordering.

## Depends on

- [The upper semilattice of computable primitive recursive many-one degrees](degree-semilattice.md)

## Proof depends on

None.

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, [“Undecidability of the degree structure of primitive recursive $m$-reducibility”](https://doi.org/10.1093/logcom/exae074), *Journal of Logic and Computation* **35**(4), exae074 (2025); numbering in [arXiv:2311.15253v1](https://arxiv.org/abs/2311.15253v1), “A note on the degree structure of primitive recursive $m$-reducibility”, §2, equation (1), and the proof of Lemma 3.5(ii).
