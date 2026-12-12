# Hawking's black hole topology theorem

Cross-sections of the event horizon of a stationary four-dimensional black hole obeying the dominant energy condition are $2$-spheres; Galloway and Schoen showed that in higher dimensions outermost marginally outer trapped surfaces are of positive Yamabe type.

Setting: signature $(-,+,\dots,+)$, units $G=c=1$. Let $(M^{n+1},g)$, $n\ge 3$, satisfy Einstein's equations $G_{\mu\nu}=8\pi T_{\mu\nu}$ with $T$ obeying the dominant energy condition. For a spacelike hypersurface $V$ with future unit normal $u$ and a closed two-sided hypersurface $\Sigma\subset V$ with outward unit normal $\nu$, put $\ell^\pm=u\pm\nu$ and let $\theta^\pm=\mathrm{tr}_\Sigma\chi^\pm$ be the null expansions, where $\chi^\pm(X,Y)=g(\nabla_X\ell^\pm,Y)$. $\Sigma$ is a marginally outer trapped surface (MOTS) if $\theta^+=0$, and it is outermost if no outer trapped or marginally outer trapped surface lies outside and homologous to it.

**Theorem (Hawking 1972; Galloway–Schoen 2006).** (a) (Hawking) Let $n=3$ and let $(M,g)$ be a stationary, asymptotically flat black hole spacetime with vanishing cosmological constant satisfying the dominant energy condition whose domain of outer communications is globally hyperbolic. Then every connected component of the intersection of the event horizon with a Cauchy surface of the closure of the domain of outer communications is diffeomorphic to $S^2$. (b) (Galloway–Schoen) Let $\Sigma^{n-1}\subset V$ be an outermost marginally outer trapped surface in a spacetime of dimension $n+1\ge 4$ satisfying the dominant energy condition. Then $\Sigma$ is of positive Yamabe type, that is, it admits a metric of positive scalar curvature, unless $\Sigma$ is Ricci-flat, $\chi^+$ vanishes on $\Sigma$ and $G(u,\ell^+)=0$ along $\Sigma$. For $n=3$, positive Yamabe type forces each component of $\Sigma$ to be a $2$-sphere by the Gauss–Bonnet theorem.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Closed trapped surface](../black-holes-and-singularities/is-closed-trapped-surface.md)
- [Null convergence condition](../lorentzian-geometry-and-causal-structure/null-convergence.md)
- [Einstein equation with matter](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)

## Proof depends on

- [Focusing of null geodesic congruences](../black-holes-and-singularities/null-congruence-focusing.md)
- [Hawking's area theorem](hawking-area-theorem.md)
- [Chronological and causal futures](../causal-hierarchy-and-einstein-cauchy-problem/chronological-and-causal-futures.md)

## Expansion

(1) Define the dominant energy condition, initial data sets, null second fundamental forms and null expansions; (2) prove that outer trapped surfaces cannot lie in the domain of outer communications, so the horizon cross-section is a limit of outermost MOTS; (3) define the MOTS stability operator

$$
L\phi=-\Delta\phi+2\langle X,\nabla\phi\rangle+\left(\tfrac12 S_\Sigma-G(u,\ell^+)-\tfrac12|\chi^+|^2+\mathrm{div}X-|X|^2\right)\phi,
$$

where $S_\Sigma$ is the scalar curvature of $\Sigma$ and $X$ is the tangential part of the connection one-form, and prove that its principal eigenvalue is real; (4) show outermost MOTS are stable, so the principal eigenvalue is non-negative; (5) symmetrize the operator to obtain a positive principal eigenvalue for $-\Delta+\tfrac12 S_\Sigma$ under the dominant energy condition outside the rigid case; (6) for $n\ge 4$ make a conformal change to a metric of positive scalar curvature, and for $n=3$ apply Gauss–Bonnet; (7) recover Hawking's stationary statement, including exclusion of the torus case, from the deformation argument along the horizon.

## Sources

- S. W. Hawking, Black holes in general relativity, Communications in Mathematical Physics 25 (1972), 152–166, doi:10.1007/BF01877517.
- S. W. Hawking and G. F. R. Ellis, The Large Scale Structure of Space-Time, Cambridge University Press, 1973, Section 9.3, ISBN 978-0-521-09906-6.
- G. J. Galloway and R. Schoen, A generalization of Hawking's black hole topology theorem to higher dimensions, Communications in Mathematical Physics 266 (2006), 571–576, doi:10.1007/s00220-006-0019-z.
