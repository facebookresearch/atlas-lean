# Realizing a bounded interval as a zero set

Let $\mathrm B'_I$ choose a point between one-sided endpoints $0<y\le z<1$. Then $\mathrm B'_I\le_{sW}\mathrm{IVT}$, where $\mathrm{IVT}$ finds a zero of a continuous real function on $[0,1]$ with opposite signs at its endpoints.

## Proof sketch

Take strictly increasing rational left approximations $q_k$ to $y$ and strictly decreasing rational right approximations $r_k$ to $z$, starting with $q_0>0$ and $r_0<1$. Form the piecewise linear function $f_n$ with successive vertices

$$
(0,-1),\ (q_0,-2^{-1}),\ldots,(q_n,-2^{-n-1}),\ (r_n,2^{-n-1}),\ldots,(r_0,2^{-1}),\ (1,1).
$$

The strict one-sided approximations give $q_n<r_n$ even when $y=z$. The polygons converge effectively to a continuous $f$ with $f(0)=-1$, $f(1)=1$ and $f^{-1}(\{0\})=[y,z]$. A name of any zero therefore answers the original instance, without further access to the endpoint names.

## Depends on

- [Interval boundedness from one-sided names](interval-boundedness.md)
- [Zero finding in the intermediate value theorem](intermediate-value-problem.md)
- [Weihrauch reducibility](weihrauch-reducibility-of-problems.md)

## Proof depends on

None.

## Sources

- V. Brattka and G. Gherardi, [*Effective choice and boundedness principles in computable analysis*](https://doi.org/10.2178/bsl/1294186663), *Bulletin of Symbolic Logic* 17 (2011), 73–117. [arXiv:0905.4685v4](https://arxiv.org/abs/0905.4685v4): Theorem 6.2, second reduction in the proof (p. 29), and Figure 6 (p. 30).
