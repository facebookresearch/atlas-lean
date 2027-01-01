# Relative injectivity of weak-star bounded functions on amenable G-spaces

If $(S, \nu)$ is a Zimmer-amenable Lebesgue $G$-space and $V$ is a coefficient $G$-module, then for every $n \ge 0$ the Banach $G$-module $L^\infty_{\mathrm{w}^*}(S^{n+1}; V)$ is relatively injective and the augmented complex over $S^{\bullet+1}$ is a strong resolution of $V$.

**Theorem (Burger–Monod, 2002; Monod, 2001).** Let $G$ be a locally compact second countable group, let $(S, \nu)$ be a Zimmer-amenable Lebesgue $G$-space, and let $V = (V^\flat)'$ be a coefficient $G$-module. For each integer $n \ge 0$, let $L^\infty_{\mathrm{w}^*}(S^{n+1}; V)$ denote the Banach $G$-module of equivalence classes of essentially bounded weak-$*$ measurable maps $S^{n+1} \to V$ with the essential supremum norm and diagonal action

$$
(\pi(g)f)(s_0, \dots, s_n) = g \cdot f(g^{-1}s_0, \dots, g^{-1}s_n).
$$

Then:

1. Each $L^\infty_{\mathrm{w}^*}(S^{n+1}; V)$ ($n \ge 0$) is a relatively injective Banach $G$-module.
2. Equipped with the inclusion of constant maps $V \hookrightarrow L^\infty_{\mathrm{w}^*}(S; V)$ and the homogeneous coboundary $\delta^n$, the augmented complex

    $$
    0 \longrightarrow V \longrightarrow L^\infty_{\mathrm{w}^*}(S; V) \xrightarrow{\;\delta^0\;} L^\infty_{\mathrm{w}^*}(S^2; V) \xrightarrow{\;\delta^1\;} \cdots
    $$

    is a strong resolution of $V$.

## Depends on

- [Banach G-module and coefficient module](banach-g-module-and-coefficient-module.md)
- [Relatively injective Banach G-module and strong resolution](relatively-injective-banach-g-module-and-strong-resolution.md)
- [Zimmer-amenable G-space](zimmer-amenable-g-space.md)
- [Weak-star bounded functions form a coefficient module](weak-star-bounded-functions-form-coefficient-module.md)

## Proof depends on

- [Zimmer-amenable G-space](zimmer-amenable-g-space.md)
- [Relatively injective Banach G-module and strong resolution](relatively-injective-banach-g-module-and-strong-resolution.md)
- [Banach–Alaoglu–Bourbaki theorem](../../../Analysis/banach-spaces/duality-and-weak-topologies/banach-alaoglu-theorem/banach-alaoglu-bourbaki.md)

## Expansion


The [coefficient-module construction](weak-star-bounded-functions-form-coefficient-module.md) gives the ambient action. In the discrete setting, [first-coordinate evaluation](contracting-homotopy-for-bounded-cochains-on-a-set.md) contracts the augmented complex, and [amenability of diagonal powers](amenability-of-diagonal-powers-of-an-amenable-set.md) reduces relative injectivity to the [extension by stabilizer means](relative-injectivity-by-stabilizer-means.md) in degree zero. For Lebesgue $G$-spaces, it remains to spell out the isometric predual identification with $L^1(S;V^\flat)$, the contraction by integration against a probability measure in the measure class, Zimmer-amenability of the diagonal powers, and the equivariant extension using the conditional expectation.

## Sources

- Marc Burger and Nicolas Monod, *Continuous bounded cohomology and applications to rigidity theory*, Geom. Funct. Anal. 12 (2002), 219–280, [DOI 10.1007/s00039-002-8245-9](https://doi.org/10.1007/s00039-002-8245-9).
- Nicolas Monod, *Continuous Bounded Cohomology of Locally Compact Groups*, Lecture Notes in Mathematics, vol. 1758, Springer (2001), [DOI 10.1007/b80626](https://doi.org/10.1007/b80626).
- Nicolas Monod, *On the bounded cohomology of semi-simple groups, S-arithmetic groups and products*, J. Reine Angew. Math. 640 (2010), 167–202, [DOI 10.1515/CRELLE.2010.024](https://doi.org/10.1515/CRELLE.2010.024); [arXiv:0710.5361v1](https://arxiv.org/abs/0710.5361v1), Section 3.A.
- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 4, Lemmas 4.21–4.22.
