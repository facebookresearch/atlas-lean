# Algebraic and regular automorphic representations of GLₙ

Fix a number field $F$ and an automorphic representation $\pi$ of $\mathrm{GL}_n(\mathbb{A}_F)$, with archimedean components $\pi_v$ as in the [tensor product theorem](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md). For an archimedean place $v$, let $\sigma_v$ be the $n$-dimensional representation of the Weil group $W_{F_v}$ attached to $\pi_v$ by the [archimedean local Langlands correspondence](../../reductive-groups-over-local-fields/weil-groups-and-the-archimedean-local-langlands-correspondence.md). Fix an isomorphism of an algebraic closure of $F_v$ with $\mathbb{C}$, so that $W_{F_v}$ contains $\mathbb{C}^\times$ as a subgroup of index at most $2$. The restriction of $\sigma_v$ to $\mathbb{C}^\times$ is then a direct sum of $n$ characters $z \mapsto z^{a_j} \bar z^{b_j}$ with $a_j, b_j \in \mathbb{C}$ and $a_j - b_j \in \mathbb{Z}$, where $z^{a} \bar z^{b}$ stands for $z^{a - b} (z \bar z)^{b}$.

- $\pi_v$ is *C-algebraic* if, for some ordering of the characters, $(a_1, \dots, a_n) - \delta \in \mathbb{Z}^n$, where $\delta = \bigl(\tfrac{n-1}{2}, \tfrac{n-3}{2}, \dots, \tfrac{1-n}{2}\bigr)$ is the half-sum of the positive roots of $\mathrm{GL}_n$ for its diagonal torus and its upper triangular Borel subgroup; that is, every $a_j$ lies in $\tfrac{n-1}{2} + \mathbb{Z}$, and then so does every $b_j$. The condition does not depend on the isomorphism fixed above, which only exchanges the exponents $a_j$ and $b_j$.
- $\pi$ is *C-algebraic* if $\pi_v$ is C-algebraic at every archimedean place $v$, and $\pi$ is *algebraic*, in Clozel's sense, if it is both [isobaric](jacquet-shalika-classification.md) and C-algebraic.
- $\pi$ is *regular* if at every archimedean place $v$ the restriction of $\sigma_v$ to $\mathbb{C}^\times$ is multiplicity free, that is, its $n$ characters are pairwise distinct. It is *regular algebraic* if it is regular and algebraic.

## Remarks

The source's claims beyond the statement above. At a real place $v$, C-algebraicity of $\pi_v$ is a condition on the infinitesimal character of $\pi_v$ alone, whose Weyl group orbit, read through the Harish-Chandra isomorphism, contains $(a_1, \dots, a_n)$; complex places reduce to this case by restriction of scalars (Buzzard and Gee, §2.3, pp. 12–13, citing Vogan for the containment).

## Depends on

- [Automorphic forms, cusp forms and automorphic representations](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md), for automorphic representations
- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md)
- [Weil groups of local fields and the archimedean local Langlands correspondence for GLₙ](../../reductive-groups-over-local-fields/weil-groups-and-the-archimedean-local-langlands-correspondence.md)
- [Jacquet–Shalika classification of automorphic representations of GLₙ](jacquet-shalika-classification.md), for isobaric representations

## Proof depends on

None.

## Sources

- K. Buzzard and T. Gee, "The conjectural connections between automorphic representations and Galois representations", in *Automorphic Forms and Galois Representations*, Cambridge University Press, 2014, pp. 135–187, https://doi.org/10.1017/CBO9781107446335.006 (not read; unverified); read in arXiv:1009.0785v3 (2015), https://arxiv.org/abs/1009.0785v3, the authors' version with the same title, whose locators are given: the exponents attached to the restriction of a Weil group representation to $\mathbb{C}^\times$ and C-algebraic local representations (§2.3, pp. 10–13, Definition 2.3.3), C-algebraic automorphic representations (Definition 3.1.2, p. 16), and Clozel's algebraic representations of $\mathrm{GL}_n$ as the C-algebraic isobaric ones (§8.1, p. 37).
- D. Ramakrishnan, "Decomposition and parity of Galois representations attached to GL(4)", in *Automorphic Representations and L-Functions* (Mumbai, 2012), Tata Institute of Fundamental Research Studies in Mathematics 22, Hindustan Book Agency, 2013, pp. 427–454 (not read; unverified); read in arXiv:1301.1668v2 (2013), https://arxiv.org/abs/1301.1668v2, the author's version with the same title, whose locators are given: regular representations (introduction, p. 1).
