# Fibres of constant rank

Let $f:M\to N$ be a smooth map between Hausdorff, second-countable real smooth manifolds without boundary of finite dimensions $m$ and $n$. Fix $a\in f(M)$ and put $F=f^{-1}(a)$. Suppose there is an open set $U\supseteq F$ and an integer $0\le r\le\min(m,n)$ such that $\dim\operatorname{im}df_z=r$ for every $z\in U$.

Then $F$ is a closed embedded smooth submanifold of $M$ of dimension $m-r$. At every $x\in F$ there are smooth coordinates $u_1,\ldots,u_m$ centred at $x$ in which the part of $F$ in the chart is exactly the slice $u_1=\cdots=u_r=0$ (no equations if $r=0$). Identifying its tangent space with its image under the differential of inclusion, one has

$$
T_xF=\ker(df_x:T_xM\to T_aN).
$$

## Depends on

- [The differential at a point](../../derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md)
- [Smooth embeddings](../smooth-embeddings/smooth-embedding.md)

## Proof depends on

- [The constant rank theorem and its fibre slices](../../../../../Analysis/calculus-in-normed-spaces/constant-rank-theorem.md)
- [The chain rule in charts](../../derivatives/derivatives-and-tangent-maps-on-manifolds/chain-rule-on-manifolds/chain-rule-for-the-derivative.md)
- [Compact subsets of Hausdorff spaces are closed](../../../../../Topology/general-topology/hausdorff-separation/compact-in-hausdorff-closed.md), for the singleton $\{a\}$
- [Closed preimages under continuous maps](../../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-iff-closed-preimages.md)

## Sources

- Frédéric Paulin, [*Variétés différentielles et formes différentielles*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/polyPaulin2018.pdf#page=13), Université Paris-Saclay, 2018–19, Proposition 1.20, p. 25, and [Exercise E.23(1), p. 47](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/polyPaulin2018.pdf#page=24) (tangent formula for the constant-rank map on $U$).
- Marco Gualtieri, [*Geometry and Topology I*](https://www.math.utoronto.ca/mgualt/courses/MAT1300F-2012/docs/1300-2012-notes.pdf#page=17), University of Toronto, 2012, Theorem 2.11 and Proposition 2.12, pp. 17–18 (local coordinates and the fibre slice).
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=141), Orsay M1, 2025–26, Theorem 4.8 and Proposition 4.9(1), p. 141 (the neighbourhood hypothesis and closedness for submanifolds of Euclidean spaces).
