# Clozel's purity lemma for cuspidal algebraic representations of GLₙ

Fix a number field $F$ and a representation $\pi$ of $\mathrm{GL}_n(\mathbb{A}_F)$ that is cuspidal automorphic and [algebraic](algebraic-and-regular-automorphic-representations-of-gl-n.md). Then some integer $w$ has the following property: for each archimedean place $v$ of $F$, the restriction to $\mathbb{C}^\times$ of $\sigma_v \otimes \lvert \cdot \rvert_v^{(n-1)/2}$ decomposes into characters $z \mapsto z^{p_j} \bar z^{q_j}$, $j = 1, \dots, n$, with $p_j + q_j = w$ for every $j$.

Here $\sigma_v$, a representation of $W_{F_v}$, is the Langlands parameter of $\pi_v$ given by the [archimedean local Langlands correspondence](../../reductive-groups-over-local-fields/weil-groups-and-the-archimedean-local-langlands-correspondence.md); the factor $\lvert \cdot \rvert_v$ is the normalized absolute value of $F_v$, viewed as a character of $W_{F_v}$ through $W_{F_v}^{\mathrm{ab}} \cong F_v^\times$; on $\mathbb{C}^\times$ it is $z \mapsto z \bar z$. The subgroup $\mathbb{C}^\times$ of $W_{F_v}$ is taken with the isomorphism of an algebraic closure of $F_v$ with $\mathbb{C}$ fixed as on the page on algebraic and regular representations. Cuspidal automorphic representations are those of the page on [automorphic forms, cusp forms and automorphic representations](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md).

## Depends on

- [Algebraic and regular automorphic representations of GLₙ](algebraic-and-regular-automorphic-representations-of-gl-n.md)
- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for the archimedean components $\pi_v$
- [Automorphic forms, cusp forms and automorphic representations](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md), for cuspidal representations
- [Weil groups of local fields and the archimedean local Langlands correspondence for GLₙ](../../reductive-groups-over-local-fields/weil-groups-and-the-archimedean-local-langlands-correspondence.md)

## Proof depends on

Dependencies not recorded.

## Expansion

The proof is in Clozel's article (not read; unverified); Ramakrishnan states the lemma as a result of that article without giving a proof. A good expansion reads Clozel's proof, states its steps as pages and links them under Proof depends on.

## Sources

- D. Ramakrishnan, "Decomposition and parity of Galois representations attached to GL(4)", in *Automorphic Representations and L-Functions* (Mumbai, 2012), Tata Institute of Fundamental Research Studies in Mathematics 22, Hindustan Book Agency, 2013, pp. 427–454 (not read; unverified); read in arXiv:1301.1668v2 (2013), https://arxiv.org/abs/1301.1668v2, the author's version with the same title, whose locators are given: introduction, p. 1, which defines a fixed archimedean weight and states that every cuspidal algebraic representation has one, crediting Clozel's article.
- L. Clozel, "Motifs et formes automorphes : applications du principe de fonctorialité", in *Automorphic Forms, Shimura Varieties, and L-functions*, Vol. I, Perspectives in Mathematics 10, Academic Press, 1990, pp. 77–159, to which the first source attributes the result (not read; unverified).
- Provenance: Alpöge's Lean code in the repository leanprover-community/riemann-hypothesis, commit
  79c751e0b0a5ea3bbfc20198c852fa85f28661e6
  (<https://github.com/leanprover-community/riemann-hypothesis/tree/79c751e0b0a5ea3bbfc20198c852fa85f28661e6>),
  whose README (read on 11 December 2026, at commit f2af39bd) says that the proof was originally published without a license and that the repository uses the Apache License 2.0,
  states forms of this result over totally complex and CM fields as
  `GlobalTheory.Published.ClozelPurity` and `GlobalTheory.Published.RegularAlgebraicPurity`.
