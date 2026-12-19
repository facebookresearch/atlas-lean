# Chichilnisky's topological impossibility theorem

Let $m\ge 2$ and $n\ge 2$. There is no aggregation rule $F\colon(S^{m-1})^n\to S^{m-1}$ on the space $S^{m-1}$ of linear preferences on $\mathbb{R}^m$ that is continuous, anonymous ($F(p_{\sigma(1)},\dots,p_{\sigma(n)})=F(p_1,\dots,p_n)$ for every permutation $\sigma$ of $\{1,\dots,n\}$) and respectful of unanimity ($F(p,\dots,p)=p$ for every $p\in S^{m-1}$).

## Remarks

Lauwers (2000, Section 1) (not read; unverified) notes that this impossibility for linear preferences on $\mathbb{R}^{\ell}$, represented by points of the sphere $S^{\ell-1}$, already appears in Chichilnisky's early work, including Chichilnisky (1980). Lauwers (2000, Section 4) (not read; unverified) treats linear preferences and proves the relation between degrees of maps on the sphere that the expansion uses.

## Expansion

1. Let $\omega$ generate $H^{m-1}(S^{m-1};\mathbb{Z})\cong\mathbb{Z}$ and let $\pi_j\colon(S^{m-1})^n\to S^{m-1}$ be the coordinate projections. By the Künneth theorem, $H^{m-1}\big((S^{m-1})^n;\mathbb{Z}\big)$ is free with basis $\pi_1^{\ast}\omega,\dots,\pi_n^{\ast}\omega$.
2. Write $F^{\ast}\omega=\sum_j d_j\,\pi_j^{\ast}\omega$ with $d_j\in\mathbb{Z}$. Anonymity means $F\circ\tau_\sigma=F$ for the coordinate permutation $\tau_\sigma$, which permutes the classes $\pi_j^{\ast}\omega$; hence all $d_j$ are equal to a common integer $d$.
3. Let $\Delta\colon S^{m-1}\to(S^{m-1})^n$ be the diagonal, so $\pi_j\circ\Delta$ is the identity and $\Delta^{\ast}\pi_j^{\ast}\omega=\omega$. Then $(F\circ\Delta)^{\ast}\omega=n\,d\,\omega$.
4. Respect of unanimity says $F\circ\Delta$ is the identity of $S^{m-1}$, so $(F\circ\Delta)^{\ast}\omega=\omega$. Thus $n\,d=1$ in $\mathbb{Z}$, impossible for $n\ge 2$.

## Depends on

- [Topological preference space and aggregation rule](topological-preference-space-and-aggregation-rule.md)

## Sources

- Graciela Chichilnisky, *Social choice and the topology of spaces of preferences*, *Advances in Mathematics* 37(2):165–176, 1980, [doi:10.1016/0001-8708(80)90032-8](https://doi.org/10.1016/0001-8708(80)90032-8) (not read; unverified).
- Luc Lauwers, *Topological social choice*, *Mathematical Social Sciences* 40(1):1–39, 2000, [doi:10.1016/s0165-4896(99)00036-0](https://doi.org/10.1016/s0165-4896(99)00036-0), Sections 1 and 4 (not read; unverified).
