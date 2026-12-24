# Variational formulation and existence of clamped incompatible Föppl–von Kármán equilibria

For a clamped bounded planar plate with square-integrable target Gaussian curvature $K_{\bar a}$ and transverse load $q$, the incompatible Föppl–von Kármán system arises as the Euler–Lagrange equations of a coercive, weakly lower semicontinuous functional on $H^2_0(\omega)$ that admits at least one global minimizer.

**Theorem.** Let $\omega \subset \mathbb{R}^2$ be a bounded simply connected open domain with $C^{1,1}$ boundary, let $h > 0$, $Y > 0$, $\nu \in (-1, 1/2)$, and $D = Y h^3/(12(1-\nu^2)) > 0$. Given $K_{\bar a} \in L^2(\omega)$ and $q \in L^2(\omega)$, for each $w \in H^2_0(\omega)$ let $\Phi(w) \in H^2_0(\omega)$ be the unique weak solution of the clamped biharmonic compatibility equation

$$
\frac{1}{Y} \Delta^2 \Phi(w) = -\frac{1}{2}[w, w] + K_{\bar a} \quad \text{in } \omega.
$$

Then the reduced incompatible Föppl–von Kármán energy functional

$$
\mathcal{J}[w] = \frac{D}{2} \int_\omega \bigl[(\Delta w)^2 - 2(1 - \nu)\det D^2 w\bigr]\, dx + \frac{h}{2 Y} \int_\omega \bigl(\Delta \Phi(w)\bigr)^2\, dx - \int_\omega q w\, dx
$$

is coercive and weakly sequentially lower semicontinuous on $H^2_0(\omega)$, attains its global minimum at some $w_* \in H^2_0(\omega)$, and $(w_*, \Phi(w_*))$ is a weak solution of the incompatible Föppl–von Kármán equations.

## Depends on

- [Incompatible Föppl–von Kármán equations with target Gaussian curvature](incompatible-foppl-von-karman-equations.md)
- [Boundary regularity of class $C^{1,1}$](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/ck-and-holder-boundary-regularity-on-rn.md)
- [Weak form of the clamped biharmonic equation](weak-clamped-biharmonic-equation.md)
- [Monge–Ampère bracket of Sobolev plate fields](sobolev-monge-ampere-bracket.md)
- [Coercive functional on a Hilbert space](../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/coercive-functional.md)
- [Weak sequential lower semicontinuity](../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/sequential-lower-semicontinuity.md)

## Proof depends on

- [Hessian identity and coercivity of the clamped Laplacian form](clamped-laplacian-coercivity.md)
- [Completeness of Sobolev spaces](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md)
- [Existence for a coercive variational problem](../../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/exists-variational-solution.md)
- [Uniqueness for a coercive variational problem](../../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/eq-of-forall-bilin.md)
- [Stability bound for the variational solution](../../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/norm-variational-solution-le.md)
- [Moving a clamped test function into the Monge–Ampère bracket](clamped-bracket-integration-by-parts.md)
- [Rellich–Kondrachov compactness](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md)
- [Weak lower semicontinuity of the norm](../../../../Analysis/banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md)
- [Minimisation on a weakly closed bounded set](../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/minimum-on-a-weakly-closed-bounded-set.md)
- [First variations of the Airy–deflection coupling](airy-deflection-coupling-variations.md)

## Expansion

For general $K_{\bar a}\in L^2(\omega)$, establish well-posedness of the Airy solve and the passage from weak $H^2_0$ convergence of deflections to strong $H^{-2}$ convergence of their diagonal brackets and strong $H^2_0$ convergence of their Airy potentials. The reduced energy still needs a direct-method argument and a calculation of its first variation with the dependence of $\Phi$ on $w$ included.

## Sources

- P. G. Ciarlet, *Mathematical Elasticity, Volume II: Theory of Plates* (North-Holland, 1997), Chapter 5, Theorem 5.8-3, [ISBN 978-0-444-82570-4](https://www.sciencedirect.com/bookseries/studies-in-mathematics-and-its-applications/vol/27/suppl/C).
- M. Lewicka, L. Mahadevan, and M. R. Pakzad, "The Föppl–von Kármán equations for plates with incompatible strains", *Proceedings of the Royal Society A* 467 (2011), 402–426, Section 5, [doi:10.1098/rspa.2010.0138](https://doi.org/10.1098/rspa.2010.0138).
- E. Fabbrini, A. A. León Baldelli and P. Cesana, Applied Mathematical Modelling 148 (2025), 116234 ([Kyushu University publication record](https://hyoka.ofc.kyushu-u.ac.jp/html/100023051_en.html#11937597_gaiyo1)), [arXiv:2501.15959v1, §3, (5)–(8), p. 5](https://arxiv.org/pdf/2501.15959v1#page=5) and [Lemma A.3, (A.12), p. 20](https://arxiv.org/pdf/2501.15959v1#page=20) for the mixed coupling and bracket identity. [Theorem 2.1 and (2)–(3), p. 4](https://arxiv.org/pdf/2501.15959v1#page=4) treat a finite sum of point masses, not arbitrary square-integrable incompatibility.
- J. Droniou, B. P. Lamichhane and D. Shylaja, Journal of Scientific Computing 78 (2019), 1405–1437 ([author's publication list](https://imag.umontpellier.fr/~droniou/)), [arXiv:1803.06985v3, §2, (2.3) and §2.1.1, pp. 3–4](https://arxiv.org/pdf/1803.06985v3#page=3), for the clamped Laplacian form.
