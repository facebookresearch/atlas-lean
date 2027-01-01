# Origin condition in the full-space radial realization

Let $H=-\Delta+V(|x|)$ on $H^2(\mathbb R^3;\mathbb C)$. Suppose the real radial potential is $V=V_1+V_2$, where $V_1$ is bounded and vanishes at infinity and $\int_0^\infty |V_2(r)|^2r^2\,dr<\infty$. In the channel $u=rR$ with $\ell\ge0$ an integer, let $A_\ell$ be the reduced half-line operator induced by $H$. Its domain consists of the $u\in L^2((0,\infty),dr)$ such that $u$ and $u'$ have locally absolutely continuous representatives, $\tau_\ell u=-u''+[\ell(\ell+1)/r^2+V]u$ is square integrable for $dr$, and, **only if $\ell=0$**,

$$\lim_{r\downarrow0}\bigl(u(r)-ru'(r)\bigr)=0.$$

There is no additional endpoint condition at infinity, nor one at zero for $\ell>0$. This domain is independent of the magnetic index $m$. The derivatives and the origin limit use the locally absolutely continuous representatives.

## Depends on

- [Unitary removal of the three-dimensional radial weight](unitary-removal-of-the-three-dimensional-radial-weight.md)
- [Reducing spherical harmonic channels of a radial potential](reducing-spherical-harmonic-channels-of-a-radial-potential.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): use the order-two weak-derivative space at exponent two, applied componentwise to the real and imaginary parts.
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on


- [Unitary removal of the three-dimensional radial weight](unitary-removal-of-the-three-dimensional-radial-weight.md): in the free reduced equation at energy zero the two independent powers are $r^{\ell+1}$ and $r^{-\ell}$. They are both square integrable near zero only for $\ell=0$, and at infinity the growing one is never square integrable. In the exceptional channel the boundary vector $r$ has modified Wronskian $ru'-u$ with $u$, so its vanishing is exactly the displayed condition.
- [Sobolev embedding into continuous functions on bounded Lipschitz domains](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/higher-dimensional-finite-element-methods/lagrange-elements-and-bramble-hilbert/sobolev-embedding-into-continuous-functions-on-lipschitz-domains.md): apply the local embedding with order two and exponent two on a ball in three dimensions. The continuous representative of the physical field is bounded near the origin: for the free zero-energy solutions in the $\ell=0$ channel, $u=r$ gives bounded $R=u/r$ whereas $u=1$ gives $R=1/r$.
- [Endpoint square integrability persists across spectral parameters](endpoint-square-integrability-in-energy.md)
- [Equality of free and perturbed full-space operator domains](full-space-schrodinger-domain-equality.md)

## Expansion

Attach the remaining equivalence in the Weyl alternative (§9.2, Theorem 9.9, pp. 227–228): the endpoint Wronskian is nonzero for some pair of functions in the maximal domain exactly when every homogeneous solution is square integrable near that endpoint at one spectral parameter. Attach the separated self-adjoint boundary-domain theorem (§9.2, Theorem 9.6, p. 223), which imposes a vanishing Wronskian against a boundary vector at each limit-circle endpoint and no condition at a limit-point endpoint. In the free-channel application on p. 266, infinity is limit point for every $\ell$, zero is limit point for $\ell>0$, and the limit-circle condition at zero for $\ell=0$ uses a boundary vector equal to $r$ near zero.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=278), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.4, Theorem 10.9, (10.50)–(10.51) and proof, p. 266; §2.7, locally absolutely continuous convention, p. 95, and Lemma 10.1 and Theorem 10.2, pp. 257–258.
