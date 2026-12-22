# Chichilnisky's topological impossibility theorem

Let $m\ge 2$ and $n\ge 2$. There is no aggregation rule $F\colon(S^{m-1})^n\to S^{m-1}$ on the space $S^{m-1}$ of linear preferences on $\mathbb{R}^m$ that is continuous, anonymous ($F(p_{\sigma(1)},\dots,p_{\sigma(n)})=F(p_1,\dots,p_n)$ for every permutation $\sigma$ of $\{1,\dots,n\}$) and respectful of unanimity ($F(p,\dots,p)=p$ for every $p\in S^{m-1}$).

## Remarks

The source's claims beyond the statement above. Lauwers (2000, Section 1) explains that a linear preference on $\mathbb{R}^{\ell}$ has a constant normalized gradient field, so it is represented by one point of the unit sphere $S^{\ell-1}$, and that this sphere admits no aggregation rule; he traces this social choice paradox to Chichilnisky (1979, 1980). In Section 4 he defines the degree of a continuous map between spheres (Definition 4.1.2) and proves, for a continuous $F\colon(S^{\ell-1})^n\to S^{\ell-1}$, that the degree of the diagonal map $p\mapsto F(p,\dots,p)$ equals the sum of the degrees of the individual maps obtained by varying one coordinate (Lemma 4.1.4). Theorem 4.2.1 then states that no map $F\colon(S^{\ell-1})^n\to S^{\ell-1}$ is continuous, anonymous and unanimous; its proof uses anonymity to equalize the individual degrees and unanimity to make the diagonal map the identity, which gives $1=n$ times a common degree.

## Expansion

1. Let $\omega$ generate $H^{m-1}(S^{m-1};\mathbb{Z})\cong\mathbb{Z}$ and let $\pi_j\colon(S^{m-1})^n\to S^{m-1}$ be the coordinate projections. By the Künneth theorem, $H^{m-1}\big((S^{m-1})^n;\mathbb{Z}\big)$ is free with basis $\pi_1^{\ast}\omega,\dots,\pi_n^{\ast}\omega$.
2. Write $F^{\ast}\omega=\sum_j d_j\,\pi_j^{\ast}\omega$ with $d_j\in\mathbb{Z}$. Anonymity means $F\circ\tau_\sigma=F$ for the coordinate permutation $\tau_\sigma$, which permutes the classes $\pi_j^{\ast}\omega$; hence all $d_j$ are equal to a common integer $d$.
3. Let $\Delta\colon S^{m-1}\to(S^{m-1})^n$ be the diagonal, so $\pi_j\circ\Delta$ is the identity and $\Delta^{\ast}\pi_j^{\ast}\omega=\omega$. Then $(F\circ\Delta)^{\ast}\omega=n\,d\,\omega$.
4. Respect of unanimity says $F\circ\Delta$ is the identity of $S^{m-1}$, so $(F\circ\Delta)^{\ast}\omega=\omega$. Thus $n\,d=1$ in $\mathbb{Z}$, impossible for $n\ge 2$.

## Depends on

- [Topological preference space and aggregation rule](topological-preference-space-and-aggregation-rule.md)

## Sources

- Graciela Chichilnisky, *Social choice and the topology of spaces of preferences*, *Advances in Mathematics* 37(2):165–176, 1980, [doi:10.1016/0001-8708(80)90032-8](https://doi.org/10.1016/0001-8708(80)90032-8) (not read; unverified).
- Luc Lauwers, *Topological social choice*, *Mathematical Social Sciences* 40(1):1–39, 2000, [doi:10.1016/s0165-4896(99)00036-0](https://doi.org/10.1016/s0165-4896(99)00036-0), Section 1 (linear preferences and the sphere), Section 4.1 (Definition 4.1.2 and Lemma 4.1.4) and Section 4.2 (Theorem 4.2.1 with its proof).
