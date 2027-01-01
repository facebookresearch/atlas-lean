# Positive energy by the Jang reduction

Let $3\le n\le7$ and let $(M^n,g,k)$ be asymptotically flat of type
$(2,p,q,q_0,\alpha)$, with $\mu\ge |J|_g$ everywhere. In dimension three
assume also that $\operatorname{tr}_g k=O(r^{-\gamma})$ for some $\gamma>2$
on the ends, where $r$ is the Euclidean coordinate radius. Then at each
end the ADM energy satisfies

$$
E\ge0.
$$

The trace hypothesis in dimension three is the correction to the Jang
argument given by Eichmair, Huang, Lee and Schoen (§6, p. 42). It is not
inferred from harmonic asymptotics.

## Depends on

- [Initial data and the dominant energy condition](initial-data-dominant-energy.md)
- [Weighted asymptotic flatness for initial data](weighted-flat-initial-data.md)
- [ADM energy and momentum (sphere fluxes)](../../../../../../../Physics/relativity-and-mathematical-physics/positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md)

## Proof depends on

- [Harmonic asymptotics of the metric and momentum tensor](harmonic-asymptotics-momentum-tensor.md)
- [Approximation by strict data with harmonic asymptotics](strict-dominant-energy-approximation.md)
- [The Jang equation and its capillarity term](jang-operator.md)
- [Global solutions of the regularized Jang equation](capillary-jang-solutions.md)
- [Exterior Jang graph and its cylindrical ends](exterior-jang-graph.md)
- [Schoen–Yau scalar curvature identity on the Jang graph](schoen-yau-graph-identity.md)
- [Conformal energy estimate on the exterior Jang graph](jang-conformal-energy.md)
- [Conformal scaling](../../../conformal-classes-of-riemannian-metrics/conformal-scale.md)
- [Laplace–Beltrami operator](../laplacian.md)
- [Scalar curvature](../../../curvature-of-riemannian-manifolds/scalar-curvature.md)

## Expansion

1. Separate the chosen end as in §1. In the approximation step track the
   additional trace estimate when $n=3$ (Proposition 15), not just
   convergence of energies. For the conformal analysis §3 assumes strict
   dominance, harmonic asymptotics and density decay of order $n+q'_0$
   with $q'_0>1$. Check the required asymptotics explicitly: Eichmair's
   (2) prescribes $k$, whereas Definition 4 of Eichmair, Huang, Lee and
   Schoen prescribes $\pi$. The approximation step needs a justification
   with the correct tensor, not an identification of these formulas.
2. Extend the energy estimate to the test functions used in Proposition 9.
   Prove positivity of the cross-section operators, then straighten the
   cylindrical ends and conformally shrink them as in (14)–(15). Separate
   this step from solving the scalar-flat equation: the intermediate metric
   can be incomplete.
3. Obtain the bounded positive conformal factor with nonpositive leading
   correction $a_1$ (Proposition 12). Use the positive superharmonic function
   of Proposition 13 to restore completeness and get nonnegative scalar
   curvature. In Proposition 14, (18) gives $a+a_1+\varepsilon a_2\ge0$
   for small $\varepsilon>0$, with $a$ the original leading coefficient and
   $a_2$ that of the superharmonic function. Pass to the limit rather than
   assuming every perturbation decreases energy.
4. Isolate the Riemannian argument for the nonstandard ends in the proof
   of Proposition 14, including control of minimizing hypersurfaces there.
   The three-dimensional asymptotically flat theorem alone is not this step.

## Sources

- M. Eichmair, [*The Jang equation reduction of the spacetime positive energy theorem in dimensions less than eight*](https://arxiv.org/abs/1206.2553v3), Comm. Math. Phys. 319 (2013), arXiv:1206.2553v3, §1, (2), p. 2, Theorem 3 (energy conclusion) and multiple ends, pp. 3–4; Propositions 9–11 and (14)–(15), pp. 9–12; §3 assumptions and Proposition 12, p. 12, (17) and Proposition 13, pp. 15–16; §4, Proposition 14 and (18), pp. 16–18; Proposition 15, p. 18.
- M. Eichmair, L.-H. Huang, D. A. Lee and R. Schoen, [*The spacetime positive mass theorem in dimensions less than eight*](https://arxiv.org/abs/1110.2087v2), J. Eur. Math. Soc. 18 (2016), arXiv:1110.2087v2, Definition 4, p. 7, and §6, second remark on p. 42 (trace-decay correction to reference [16], identified on p. 44).
