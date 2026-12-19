# Vincent Lafforgue's automorphic-to-Galois correspondence for reductive groups over function fields

For a split connected reductive group $G$ over a global function field (and, in the form of his §2.1, for a non-split one) $F = \mathbb{F}_q(X)$, Vincent Lafforgue uses excursion operators on the cohomology of moduli stacks of $G$-shtukas to attach a semisimple global $L$-parameter $\sigma_\pi$ from $\mathrm{Gal}(F^{\mathrm{sep}}/F)$ to ${}^L G(\overline{\mathbb{Q}}_\ell)$ to every cuspidal automorphic representation $\pi$.

Let $X$ be a smooth projective geometrically connected curve over a finite field $\mathbb{F}_q$ with function field $F = \mathbb{F}_q(X)$, let $G$ be a split connected reductive group over $F$ (the non-split case is stated in V. Lafforgue's §2.1), let $N \subset X$ be a finite subscheme with level $K_N = \ker\bigl(G(\mathbb{O}) \to G(\mathcal{O}_N)\bigr)$, where $\mathbb{O}$ is the ring of integral adeles, let $\Xi$ be a lattice in $Z(F) \backslash Z(\mathbb{A}_F)$, and fix a prime $\ell \nmid q$. Let ${}^L G$ as the semidirect product of $\widehat{G}(\bar{\mathbb{Q}}_\ell)$ by $\mathrm{Gal}(F^{\mathrm{sep}}/F)$ be the $\ell$-adic Langlands $L$-group of $G$.

**Theorem (V. Lafforgue's automorphic-to-Galois construction, 2018).** Via the commutative algebra $\mathcal{B}$ of **excursion operators** $S_{I, W, x, \xi, (\gamma_i)_{i \in I}}$, the space of cuspidal automorphic forms decomposes canonically as a direct sum

$$C_c^{\mathrm{cusp}}\bigl(G(F) \backslash G(\mathbb{A}_F) / K_N \Xi, \overline{\mathbb{Q}}_\ell\bigr) = \bigoplus_{\sigma} \mathfrak{H}_{\sigma}$$

indexed by $\widehat{G}(\overline{\mathbb{Q}}_\ell)$-conjugacy classes of continuous **semisimple** global Langlands parameters

$$\sigma \colon \mathrm{Gal}(F^{\mathrm{sep}}/F) \longrightarrow {}^L G(\overline{\mathbb{Q}}_\ell)$$

compatible with the projection to $\mathrm{Gal}(F^{\mathrm{sep}}/F)$ and unramified outside $N$, such that:

1. every cuspidal automorphic representation $\pi = \bigotimes'_v \pi_v$ of $G(\mathbb{A}_F)$ with nonzero $K_N$-fixed vectors, on which $\Xi$ acts trivially, occurs in at least one summand $\mathfrak{H}_\sigma$;
2. for every closed point $v \in X - N$ and every summand $\mathfrak{H}_\sigma$ meeting $\pi$, the semisimple $\widehat{G}(\overline{\mathbb{Q}}_\ell)$-conjugacy class of $\sigma(\mathrm{Frob}_v)$ in ${}^L G$ coincides with the **Satake parameter** $A_{\pi_v} \rtimes \mathrm{Frob}_v$ of the unramified local component $\pi_v$ (without claiming uniqueness of $\sigma$ from its Frobenius conjugacy classes alone, since distinct $\widehat{G}$-parameters can share Frobenius classes).

Key conceptual innovation: unlike the $\mathrm{GL}_r$ trace-formula proof, V. Lafforgue avoids any comparison of trace formulas and works for arbitrary reductive groups $G$ (including exceptional groups) by constructing excursion operators on the middle-degree cohomology of moduli of $G$-shtukas with arbitrarily many legs using the geometric Satake equivalence and Drinfeld's lemma, and reconstructing $\sigma_\pi$ from its invariant traces via Richardson's / Lafforgue's pseudocharacter theorem.

## Expansion

The iterated Hecke stack supplies the chains of modifications with level structure, and the Grassmannian factorization separates their local models over disjoint blocks of legs. What remains is to impose the Frobenius condition defining shtukas, describe the Satake bounds and coalescence on cohomology, and obtain the Galois action using partial Frobenius, the Eichler–Shimura relations, and Drinfeld's lemma. The construction and commutativity of the excursion operators, reconstruction of semisimple parameters from invariant functions of tuples, and comparison with spherical Hecke operators at unramified places also remain.

## Depends on

- [Global Langlands correspondence for GLᵣ over function fields (Drinfeld, L. Lafforgue)](laurent-lafforgue-global-langlands-glr-function-fields.md), for the $\mathrm{GL}_r$ global function-field correspondence
- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for restricted tensor-product decompositions of cuspidal automorphic representations
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for unramified Satake parameters of $G(F_v)$

## Proof depends on

- [Geometric Satake equivalence (Mirković–Vilonen)](../geometric-langlands/geometric-satake-equivalence.md), for realizing $W \in \mathrm{Rep}(\widehat{G}^I)$ as perverse sheaves on the Beilinson–Drinfeld Grassmannian bounding $G$-shtukas
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for identifying single-leg excursion operators with spherical Hecke operators via trace of Frobenius
- [Iterated Hecke stack with level structure](iterated-hecke-stack-with-level-structure.md), for the chains of bundle modifications in the definition of a multi-leg shtuka
- [Disjoint-block factorization of iterated Beilinson–Drinfeld Grassmannians](iterated-beilinson-drinfeld-grassmannian-factorization.md), for separating the local modification data at disjoint blocks of legs

## Sources

- V. Lafforgue, "Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale", J. Amer. Math. Soc. 31 (2018), 719–891, Théorème 0.1 and §10–§11 ([DOI](https://doi.org/10.1090/jams/897)).
- V. Lafforgue, "Shtukas for reductive groups and Langlands correspondence for function fields", Proc. ICM Rio de Janeiro 2018, Vol. 1, World Scientific, 2019, pp. 635–668 ([DOI](https://doi.org/10.1142/9789813272880_0025)).
