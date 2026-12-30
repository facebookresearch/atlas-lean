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
- [Isometric descent of bounded cochains along a universal cover](bounded-cochain-descent.md)
- [Relative injectivity of bounded cochains on a universal cover](universal-cover-cochain-injectivity.md)
- [The vertex-label map from bounded bar cochains to cover cochains](vertex-label-bounded-comparison.md)
- [The natural comparison from bounded group to bounded singular cohomology](group-to-bounded-singular-comparison.md)

## Expansion

1. Establish that the augmented bounded singular cochain complex of the universal cover, with constant real cochains as the augmentation, is a strong resolution of the trivial real module. The simplex-cone construction alone does not give a full contraction on a general simply connected cover. Frigerio’s Section 5.4 describes partial contractions and refers to Ivanov for the compatible choices needed to obtain one contracting homotopy in all degrees.
2. Degreewise relative injectivity is supplied by the universal-cover cochain injectivity lemma, using the free deck action on singular simplices. Cochain descent separately identifies the invariant complex isometrically with the bounded singular complex of the base.
3. The vertex-label map gives the canonical seminorm-nonincreasing comparison from group to space. Prove that this comparison is an isometric isomorphism for path-connected countable CW complexes, using the strong resolution in item 1 and the isometric resolution comparison in Frigerio’s Corollary 4.17, as in Theorem 5.9. Identify the resulting isometry with the pullback by a classifying map after identifying the bounded cohomology of the classifying space with that of its fundamental group.
4. The natural comparison supplies the commuting square for continuous maps of path-connected countable CW complexes. Once the vertical comparisons are isometric isomorphisms by item 3, use the existing algebraic mapping theorem for the surjective fundamental-group map with amenable kernel to deduce that the singular pullback is an isometric isomorphism, as in Corollary 5.11.

## Sources

- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 5, Theorem 5.9 and Corollary 5.11.
- Mikhail Gromov, *Volume and bounded cohomology*, Publ. Math. IHÉS 56 (1982), 5–99, [DOI 10.5802/pmihes.3](https://doi.org/10.5802/pmihes.3), Section 3.1.
- Nikolai V. Ivanov, *Foundations of the theory of bounded cohomology*, J. Soviet Math. 37 (1987), 1090–1115 (Russian original: Zap. Nauchn. Sem. LOMI 143, 1985), [DOI 10.1007/BF01086634](https://doi.org/10.1007/BF01086634), Section 4.
