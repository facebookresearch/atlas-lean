# A fixed-point-free homeomorphism with Lefschetz number one

There is a compact connected set $Y$ in the plane with exactly three path components and a homeomorphism $f:Y\to Y$ with no fixed point, homotopic to the identity. On ordinary singular homology with real coefficients, $f_*$ is the identity in every degree: $H_0(Y;\mathbb R)\cong\mathbb R^3$, $H_1(Y;\mathbb R)\cong\mathbb R^2$, and the higher groups vanish. Thus its Lefschetz number, the alternating sum of the traces, is $L(f)=3-2=1$.

## Proof sketch

Let $C_a=\{z\in\mathbb C:|z|=a\}$ and set

$$\gamma(u)=(2+\tanh u)e^{iu},\qquad Y=C_1\cup\gamma(\mathbb R)\cup C_3.$$

The spiral accumulates on both circles, so $Y$ is closed; it is bounded, hence compact. It is connected, as the closure of the spiral, which is connected because it is homeomorphic to $\mathbb R$. Its three path components are the spiral, homeomorphic to $\mathbb R$ by $\gamma$ and hence contractible, and the two circles. The homology of a space is the direct sum of the homology of its path components, which gives the groups above. Let $f$ rotate both circles through one radian and send $\gamma(u)$ to $\gamma(u+1)$. It is a homeomorphism with no fixed point, and it induces the identity on every homology group, so $L(f)=3-2=1$. The example shows that local properties of the space matter in the [finite-simplicial-complex and retract theorem](README.md), beyond compactness.

## Expansion

Derived here, not stated by the cited sources: the details of the claims above, and an isotopy from the identity to $f$.

The radius increases strictly from $1$ to $3$ along the spiral, so it recovers the parameter by $u=\operatorname{artanh}(|z|-2)$. The spiral is therefore a copy of the line. At an interior limiting radius the parameter has a finite limit, while at either end every angular phase occurs along $u=\theta+2\pi k$ as $k$ tends to the corresponding infinity. Thus $Y$ is the closure of the spiral.

$Y$ has **three path components**. If a path met both the spiral and a limiting circle, consider an interval component of the times at interior radii, ending at a time on a limiting circle (reverse the path if necessary). Along this interval the continuous spiral parameter tends to signed infinity at the endpoint. Arbitrarily near the endpoint it crosses values of phase $0$ and of phase $\pi$, by the intermediate value theorem. The angular coordinate of the path thus cannot be continuous there. Nor can a path join the two circles without crossing an interior radius. Each of the three pieces is itself path connected.

Each singular simplex lies in a single path component and all its faces remain there. Consequently the singular chains split into three chain complexes even though the path components are not all open. Use one vertex and one edge on each circle: the two ends of its oriented edge have the same vertex and opposite signs, so the cellular boundary is zero. The two circles contribute a copy of $\mathbb R$ each in degrees zero and one; the contractible line contributes one in degree zero only. The ordinary real [singular homology groups](../../homology-cohomology/singular-homology-functor.md) are therefore $H_0(Y)=\mathbb R^3$, $H_1(Y)=\mathbb R^2$, and zero in all higher degrees. This is a singular-chain calculation on $Y$, not a cell structure on the spiral closure.

Slide $\gamma(u)$ to $\gamma(u+s)$ and rotate both circles through $s$ radians. To check continuity across both limiting circles, write $v=|z|-2$ and $w=z/|z|$. The same formula on the closed annulus gives the whole motion:

$$F_s(v,w)=\left(\frac{v+\tanh s}{1+v\tanh s},\ e^{is}w\right).$$

The denominator is positive for $-1\leq v\leq1$. The new radial coordinate fixes both endpoints and equals $\tanh(u+s)$ when $v=\tanh u$. This proves joint continuity on $Y$ and gives inverse $F_{-s}$. Time one changes every spiral parameter and rotates each circle through one radian, so $F_1$ has no fixed point. But times zero to one give a homotopy from the identity to $F_1$. Its induced maps in degrees zero and one are identities, and hence $L(F_1)=3-2=1$. For every $0<s\leq 1$ the same shift and nontrivial rotation give no fixed point; the identity at $s=0$ does have fixed points. The failure is in extending the finite-simplicial-complex and retract theorem to this compact space, not in forming or computing its trace.

## Depends on

- [Compact space](../../../topological-spaces/compact-space.md): compactness is for the subspace topology on the planar set.
- [Path component](../../../general-topology/path-component.md): these are classes under joining by a path, not connected components.
- [Homeomorphism](../../../topological-spaces/homeomorphism.md): the map $f$ is a self-homeomorphism of $Y$.
- [Singular homology functor](../../homology-cohomology/singular-homology-functor.md): the traces are of the induced endomorphisms with real coefficients.

## Proof depends on

- [Singular chain complex](../../homology-cohomology/singular-chain-complex-functor.md): each simplex and its faces lie in one path component, so the chain complex splits even though those components need not be open.
- [Cellular chains compute singular homology](../../homology-cohomology/cellular-homology.md): apply the comparison with real coefficients to the two circles, not to their union with the spiral.

## Sources

See Frédéric Paulin, [*Topologie algébrique élémentaire*, E.85(3), p.178](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=178) and [the worked indication, p.193](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=193). The same example occurs immediately after Theorem 2C.3 in Allen Hatcher, [*Algebraic Topology*, §2.C, p.179](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=188).
