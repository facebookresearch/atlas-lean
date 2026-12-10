# The differential at zero and a normal chart

Let $(M,g)$ be a Riemannian manifold with its Levi–Civita connection, fix $p$ and let $E_p=\exp_p:D_p\to M$ be the time-one exponential. Identify $T_0(T_pM)$ with $T_pM$ by translation and $T_{E_p(0)}M$ with $T_pM$ since $E_p(0)=p$. The differential $(dE_p)_0$ is the identity. Moreover, for some $\varepsilon>0$, $E_p$ is a diffeomorphism from the open ball $B_\varepsilon(0)\subseteq T_pM$ onto its image $U_p=E_p(B_\varepsilon(0))$, an open neighbourhood of $p$; such a neighbourhood is called a normal neighbourhood of $p$.

## Proof

For every $w\in D_p$, the curve $t\mapsto E_p(tw)$ is the geodesic with initial velocity $w$, and differentiation at zero gives $(dE_p)_0w=w$; as $D_p$ is an open neighbourhood of zero, this determines $(dE_p)_0$. It follows from the inverse function theorem that $E_p$ is a diffeomorphism from some open ball about zero onto an open subset of $M$.

## Expansion

Derived here, not stated by the cited sources: the normal chart is the **inverse** $U_p\to B_\varepsilon(0)$, followed by a choice of linear coordinates if desired. On a finite-dimensional Hausdorff, second-countable smooth Riemannian manifold without boundary the proof runs as follows. The partial exponential is smooth on an open neighbourhood of zero, so it already has a linear differential there. For any $w\in T_pM$, the curve $t\mapsto E_p(tw)$ agrees near zero with the geodesic having initial velocity $w$, even if $w$ itself is outside $D_p$. Differentiation at zero gives $(dE_p)_0w=w$.

In positive dimension take linear coordinates in the fibre and a manifold chart about $p$. The resulting smooth map has invertible derivative at zero. Apply the $C^1$ inverse function theorem there. Its inverse $h$ on the open image satisfies $Dh(y)=(Df(h(y)))^{-1}$ in coordinates. Since matrix inversion on invertible matrices is smooth, this formula inductively upgrades $h$ to every finite order on the **same** open set. Restrict the source to a ball about zero within this branch; its image is still open. In dimension zero both coordinate neighbourhoods are singletons and the assertion is immediate.

## Depends on

- [The exponential on its time-one domain](time-one-domain.md)

## Proof depends on

- [Inverse function theorem](../../../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), vol. I, 9 October 2025, Proposition 16.4 and its proof (p. 448), Proposition 16.5 (3) (p. 449) and Definition 16.8 (p. 450).
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), author manuscript of 12 January 2011 (archived copy of the second author's former ETH page), Corollaries 2.37 and 2.38, printed pp. 106–107 (PDF pp. 114–115), for submanifolds of $\mathbb R^n$ with the induced metric.
