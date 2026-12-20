# Godement–Jacquet global L-function and functional equation for GLₙ

For a cuspidal automorphic representation $\pi = \bigotimes'_v \pi_v$ of $\mathrm{GL}_n(\mathbb{A}_K)$ with $n \ge 2$, the completed Godement–Jacquet $L$-function $L(s, \pi) = \prod_v L(s, \pi_v)$ is entire and satisfies a functional equation relating $L(s, \pi)$ and $L(1 - s, \tilde{\pi})$.

Let $K$ be a number field with adele ring $\mathbb{A}_K$, and let $\pi = \bigotimes'_v \pi_v$ be a cuspidal automorphic representation of $\mathrm{GL}_n(\mathbb{A}_K)$ ($n \ge 2$) with contragredient $\tilde{\pi} = \bigotimes'_v \tilde{\pi}_v$. Fix a nontrivial continuous additive character $\psi = \prod_v \psi_v$ of $\mathbb{A}_K / K$.

**Theorem (Godement–Jacquet global theorem).** The Euler product $L(s, \pi) = \prod_v L(s, \pi_v)$, convergent in a right half-plane, extends to an entire function on $\mathbb{C}$ and satisfies a functional equation relating $L(s, \pi)$ and $L(1 - s, \tilde{\pi})$.

Key mechanism: cuspidality of $\pi$ eliminates all degenerate (singular-matrix, including the zero-matrix $X = 0$) terms in Poisson summation on $M_n(\mathbb{A}_K)$ whenever $n \ge 2$: every nonzero singular matrix in $M_n(K)$ integrates against a unipotent radical of a proper parabolic subgroup and vanishes by cuspidality, while the $X = 0$ term vanishes because cusp forms on $\mathrm{GL}_n$ ($n \ge 2$) have zero integral over the quotient of $\mathrm{GL}_n(\mathbb{A}_K)$ by $Z(\mathbb{A}_K)\mathrm{GL}_n(K)$.

## Depends on

- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for the restricted tensor product factorization $\pi = \bigotimes'_v \pi_v$
- [Rapid decay of cusp forms](../automorphic-forms-on-reductive-groups/rapid-decay-of-cusp-forms.md), for rapid decay of cusp forms ensuring convergence of global matrix coefficients
- [Poisson summation formula for adeles](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/adelic-poisson-summation.md), for Poisson summation on the adelic vector space $M_n(\mathbb{A}_K)$

## Proof depends on

- [Poisson summation formula for adeles](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/adelic-poisson-summation.md), for the global symmetry $Z(\Phi, s, f) = Z(\widehat{\Phi}, 1-s, \check{f})$ via Poisson summation on $M_n(\mathbb{A}_K)$
- [Rapid decay of cusp forms](../automorphic-forms-on-reductive-groups/rapid-decay-of-cusp-forms.md), for rapid decay and vanishing of singular-matrix terms by cuspidality when $n \ge 2$
- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for expressing global matrix coefficients as products of local matrix coefficients

## Sources

- S. Gelbart and H. Jacquet, "A relation between automorphic representations of GL(2) and GL(3)", *Ann. Sci. École Norm. Sup.* (4) 11 (1978), 471–542, Introduction ([DOI](https://doi.org/10.24033/asens.1355)).
- R. Godement and H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Math. 260, Springer, 1972, Part II, §13, Theorem 13.8, pp. 176–184 ([DOI](https://doi.org/10.1007/BFb0070263)).
- H. Jacquet, "Principal L-functions of the linear group", Proc. Sympos. Pure Math. 33, Part 2, AMS, 1979, pp. 63–86, §11 ([AMS](https://www.ams.org/books/pspum/033.2/)).
