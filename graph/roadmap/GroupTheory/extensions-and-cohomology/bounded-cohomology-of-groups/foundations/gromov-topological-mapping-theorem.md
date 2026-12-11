# Gromov's topological mapping theorem for bounded singular cohomology

If $f \colon X \to Y$ is a continuous map between path-connected countable CW complexes inducing a surjection on $\pi_1$ with amenable kernel, then $H^n_b(f) \colon H^n_b(Y, \mathbb{R}) \to H^n_b(X, \mathbb{R})$ is an isometric isomorphism in every degree $n \ge 0$.

**Theorem (Gromov, 1982; Ivanov, 1985).** Let $f \colon X \to Y$ be a continuous map between path-connected countable CW complexes such that the induced homomorphism $f_* \colon \pi_1(X, x_0) \to \pi_1(Y, f(x_0))$ is surjective with amenable kernel. Then for every integer $n \ge 0$, the induced map on bounded singular cohomology

$$
H^n_b(f) \colon H^n_b(Y, \mathbb{R}) \longrightarrow H^n_b(X, \mathbb{R})
$$

is an isometric isomorphism. In particular, for any path-connected countable CW complex $X$, the classifying map induces an isometric isomorphism $H^n_b(\pi_1(X), \mathbb{R}) \cong H^n_b(X, \mathbb{R})$ in every degree $n \ge 0$.

## Depends on

- [Bounded cohomology of a discrete group](bounded-cohomology-of-a-group.md)
- [Bounded singular cohomology of a topological space](bounded-singular-cohomology-of-a-topological-space.md)
- [CW complexes](../../../../Topology/algebraic-topology/homotopy-theory/cw-complex.md)
- [Left-invariant mean on a group](../../../../Geometry/geometric-group-theory/amenable-groups/left-invariant-mean.md)

## Proof depends on

- [Gromov's algebraic mapping theorem for bounded cohomology](gromov-algebraic-mapping-theorem.md)
- [Fundamental lemma of homological algebra for bounded cohomology](fundamental-lemma-of-bounded-cohomology.md)

## Expansion

Split out: (1) construction of the bounded singular cochain complex $C^\bullet_b(\widetilde{X}, \mathbb{R})$ on the universal cover $\widetilde{X}$ as a strong resolution of $\mathbb{R}$ as a normed $\mathbb{R}[\pi_1(X)]$-module (via the singular-simplex cone homotopy on $\widetilde{X}$ or the simplicial-set formulation of Frigerio Chapter 5); (2) relative injectivity of $C^n_b(\widetilde{X}, \mathbb{R})$ using free deck transformations of $\pi_1(X)$ on singular simplices (Frigerio Section 5.2); (3) isometric identification $H^n_b(X, \mathbb{R}) \cong H^n_b(\pi_1(X), \mathbb{R})$ (Frigerio Theorem 5.9); and (4) combining this with the algebraic mapping theorem for $f_* \colon \pi_1(X) \to \pi_1(Y)$ to obtain the mapping theorem for path-connected countable CW complexes (Frigerio Corollary 5.11).

## Sources

- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 5, Theorem 5.9 and Corollary 5.11.
- Mikhail Gromov, *Volume and bounded cohomology*, Publ. Math. IHÉS 56 (1982), 5–99, [DOI 10.5802/pmihes.3](https://doi.org/10.5802/pmihes.3), Section 3.1.
- Nikolai V. Ivanov, *Foundations of the theory of bounded cohomology*, J. Soviet Math. 37 (1987), 1090–1115 (Russian original: Zap. Nauchn. Sem. LOMI 143, 1985), [DOI 10.1007/BF01086634](https://doi.org/10.1007/BF01086634), Section 4.
