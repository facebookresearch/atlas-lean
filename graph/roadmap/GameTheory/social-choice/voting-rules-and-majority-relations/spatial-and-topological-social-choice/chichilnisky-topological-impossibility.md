# Chichilnisky's Topological Impossibility Theorem

No continuous and anonymous rule that respects unanimity can aggregate linear preferences over a multidimensional choice space.

## Statement

Let $m\ge 2$ and $n\ge 2$, and identify the space of linear preferences on $\mathbb{R}^m$ with the sphere $S^{m-1}$, a unit vector $p$ representing the preference $y\succsim_p z$ iff $\langle p,y\rangle\ge\langle p,z\rangle$. There is no aggregation rule $F\colon(S^{m-1})^n\to S^{m-1}$ that is simultaneously

1. continuous,
2. anonymous: $F(p_{\sigma(1)},\dots,p_{\sigma(n)})=F(p_1,\dots,p_n)$ for every permutation $\sigma$ of $\{1,\dots,n\}$, and
3. respectful of unanimity: $F(p,\dots,p)=p$ for every $p\in S^{m-1}$.

This is a topological counterpart of Arrow's theorem: requiring small changes in individual preferences to cause only small changes in the social preference, together with symmetric treatment of voters and agreement with unanimous opinion, is already inconsistent on the simplest space of preferences over a multidimensional choice space.

## Expansion

1. Let $\omega$ generate $H^{m-1}(S^{m-1};\mathbb{Z})\cong\mathbb{Z}$ and let $\pi_j\colon(S^{m-1})^n\to S^{m-1}$ be the coordinate projections. By the Künneth theorem, $H^{m-1}\big((S^{m-1})^n;\mathbb{Z}\big)$ is free with basis $\pi_1^{\ast}\omega,\dots,\pi_n^{\ast}\omega$.
2. Write $F^{\ast}\omega=\sum_j d_j\,\pi_j^{\ast}\omega$ with $d_j\in\mathbb{Z}$. Anonymity means $F\circ\tau_\sigma=F$ for the coordinate permutation $\tau_\sigma$, which permutes the classes $\pi_j^{\ast}\omega$; hence all $d_j$ are equal to a common integer $d$.
3. Let $\Delta\colon S^{m-1}\to(S^{m-1})^n$ be the diagonal, so $\pi_j\circ\Delta$ is the identity and $\Delta^{\ast}\pi_j^{\ast}\omega=\omega$. Then $(F\circ\Delta)^{\ast}\omega=n\,d\,\omega$.
4. Respect of unanimity says $F\circ\Delta$ is the identity of $S^{m-1}$, so $(F\circ\Delta)^{\ast}\omega=\omega$. Thus $n\,d=1$ in $\mathbb{Z}$, impossible for $n\ge 2$.
5. For $m=2$ the same argument reads as a winding-number computation on the circle, which is Chichilnisky's original formulation; the 1982 paper extends the impossibility to broader spaces of smooth preferences.

## Depends on

- [Multidimensional Spatial Voting Model](multidimensional-spatial-voting-model.md)

## Proof depends on

- [Multidimensional Spatial Voting Model](multidimensional-spatial-voting-model.md)

## Sources

- Graciela Chichilnisky, "Social choice and the topology of spaces of preferences", *Advances in Mathematics* 37(2):165–176, 1980, [doi:10.1016/0001-8708(80)90032-8](https://doi.org/10.1016/0001-8708(80)90032-8).
- Graciela Chichilnisky, "Social Aggregation Rules and Continuity", *The Quarterly Journal of Economics* 97(2):337–352, 1982, [doi:10.2307/1880762](https://doi.org/10.2307/1880762).
