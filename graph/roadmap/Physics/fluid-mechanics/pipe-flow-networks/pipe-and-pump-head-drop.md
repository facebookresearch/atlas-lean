# Signed head drop for a pipe, running pump or lossy bypass

Orient an arc from node $u$ to node $v$. Its volumetric flow $q$ is positive in that direction. The head drop is $H_u-H_v$, with both pressure heads measured in units of length from a common datum. The following laws use fixed coefficients in consistent units.

For a passive pipe the prescribed drop at $q\in\mathbb R$ is

$$
D(q)=c\,\operatorname{sgn}(q)|q|^\alpha,\qquad c>0,\quad \alpha>0,
$$

where the sign at zero is zero. The quadratic law has $\alpha=2$. A stopped pump with an open, lossy bypass valve is represented by a short passive pipe with this quadratic law. The bypass admits flow in either direction. In the alternative zero-drop convention its endpoints are identified and the bypass is removed before specifying the network. Flow on an eliminated arc is not an unknown of the reduced equations.

For a running pump fix its speed $\omega$ and its admissible interval $[a,b]$, where $0\le a\le b$. With real coefficients $\lambda<0$, $\mu,\nu\ge 0$ and $2\lambda a+\mu\omega<0$, the supplied head and the drop are

$$
g(q)=\lambda q^2+\mu\omega q+\nu\omega^2,\qquad D(q)=-g(q).
$$

Only operation with $q\in[a,b]$ and $g(q)\ge 0$ is admitted. Pump status is data, not a choice made while solving for the flow.

## Depends on

- [Real powers](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md), applied to the absolute value of the flow

## Sources

- M. K. Singh and V. Kekatos, [*On the Flow Problem in Water Distribution Networks: Uniqueness and Solvers*](https://doi.org/10.1109/TCNS.2020.3029150), *IEEE Transactions on Control of Network Systems* **8** (2021), no. 1, 462–474. Locations in [arXiv:1901.03676v2](https://arxiv.org/pdf/1901.03676v2): §II, (3)–(5) and the bypass alternatives, pp. 2–3; §III, the positive-exponent extension after Theorem 1, p. 3.
