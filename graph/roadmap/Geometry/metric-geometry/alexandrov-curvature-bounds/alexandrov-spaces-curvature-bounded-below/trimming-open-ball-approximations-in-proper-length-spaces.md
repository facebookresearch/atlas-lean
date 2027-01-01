# Trimming open ball approximations in proper length spaces

Let $(X,p)$ and $(Y,q)$ be pointed proper length metric spaces. Write $B$ for an open ball and $\bar B$ for a closed ball. Fix $R>0$ and $0<\varepsilon<1$. Suppose $f:B(p,R+1)\to Y$ satisfies the approximation conditions for pointed Gromov–Hausdorff convergence at this radius and error:

- $f(p)=q$.
- For all $u,v\in B(p,R+1)$, $|d_Y(f(u),f(v))-d_X(u,v)|\le\varepsilon$.
- Every point of $B(q,R+1-\varepsilon)$ lies at distance less than $\varepsilon$ from some value of $f$.

Then there is a relation $C\subseteq\bar B(p,R)\times\bar B(q,R)$ containing $(p,q)$ whose projections cover both closed balls. For any $(x,y),(x',y')\in C$,

$$
|d_X(x,x')-d_Y(y,y')|\le 7\varepsilon.
$$

## Depends on

- [Length space](../../geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/is-length-space.md)
- [Compactness of all closed balls](../../../../Topology/metric-spaces/proper-pseudometric-spaces/compactness-of-all-closed-balls.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Pointed Gromov–Hausdorff convergence](../../pointed-gromov-hausdorff-convergence/pointed-ghconverges.md)

## Proof depends on

- [Metric Hopf–Rinow (Cohn–Vossen) theorem](../../pointed-gromov-hausdorff-convergence/gromov-hausdorff-theory/metric-hopf-rinow-cohn-vossen.md)
- [Points along a geodesic segment](../../geodesics-in-metric-spaces/exists-dist-eq-dist-eq.md)
- [Triangle inequality for pseudometric distance](../../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md)

## Sources

The bound for a single map on an open ball is derived here.

- D. Jansen, [*Notes on pointed Gromov–Hausdorff convergence*](https://arxiv.org/pdf/1703.09595v1), 28 March 2017, Definition 1.3 and Propositions 1.4–1.5, pp. 3–5 (approximation maps), Definition 2.1, p. 17 (closed balls), Lemma 2.3(a), pp. 18–19 (radial trimming for two-sided approximations) (not read; unverified).
