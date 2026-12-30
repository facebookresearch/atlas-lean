# Principle of Langlands functoriality

Given connected reductive groups $H$ and $G$ over a number field $K$ with $G$ quasi-split and an $L$-homomorphism $\rho \colon {}^L H \to {}^L G$, the global Langlands functoriality conjecture predicts that every automorphic representation $\pi$ of $H(\mathbb{A}_K)$ transfers to an automorphic representation $\Pi$ of $G(\mathbb{A}_K)$ matching unramified Satake parameters via $\rho$.

Let $K$ be a number field, and let $H$ and $G$ be connected reductive algebraic groups over $K$, with $G$ assumed **quasi-split** over $K$. Let ${}^L H = \widehat{H}(\mathbb{C}) \rtimes \mathrm{Gal}(\bar{K}/K)$ and ${}^L G = \widehat{G}(\mathbb{C}) \rtimes \mathrm{Gal}(\bar{K}/K)$ be their Langlands $L$-groups. An **$L$-homomorphism** is a continuous group homomorphism $\rho \colon {}^L H \to {}^L G$ compatible with the projections to $\mathrm{Gal}(\bar{K}/K)$ whose restriction to $\widehat{H}(\mathbb{C}) \to \widehat{G}(\mathbb{C})$ is a homomorphism of complex algebraic groups.

**Conjecture (Global Langlands Functoriality Principle).** For every irreducible automorphic representation $\pi = \bigotimes'_v \pi_v$ of $H(\mathbb{A}_K)$ (or, in the refined packet formulation, every global $L$-packet $\Pi(\pi)$), there exists an irreducible automorphic representation $\Pi = \bigotimes'_v \Pi_v$ of $G(\mathbb{A}_K)$ that is a **weak functorial transfer** of $\pi$ along $\rho$: for almost all finite places $v$ of $K$ where $H$, $G$, $\pi_v$, and $\Pi_v$ are unramified, the Satake parameters satisfy

$$A_{\Pi_v} \rtimes \mathrm{Frob}_v \;\sim_{\widehat{G}(\mathbb{C})}\; \rho\bigl(A_{\pi_v} \rtimes \mathrm{Frob}_v\bigr)$$

in ${}^L G_v$, and consequently for every algebraic representation $r$ of ${}^L G$ the partial Langlands $L$-functions agree:

$$L^S(s, \Pi, r) = L^S(s, \pi, r \circ \rho).$$

Role of the quasi-split hypothesis: without assuming $G$ is quasi-split, transfers need not exist (for example, the trivial $L$-homomorphism from $\mathrm{GL}_2$ to a quaternion division algebra $D^\times$ transfers only representations of $\mathrm{GL}_2(\mathbb{A}_K)$ that are discrete series at the ramified places of $D$, as in the Jacquet–Langlands correspondence). Established landmark instances include cyclic base change and automorphic induction for $\mathrm{GL}_n$, the Gelbart–Jacquet $\mathrm{Sym}^2$ lift, the Kim–Shahidi $\mathrm{Sym}^3$ and $\mathrm{Sym}^4$ lifts, and Arthur's endoscopic transfer from classical groups to $\mathrm{GL}_N$.

## Expansion

The remaining definitions and results are:

- quasi-split reductive groups over a field;
- the $L$-group ${}^L G$ of a connected reductive group over a number field, with the maps ${}^L G_v \to {}^L G$ at the places $v$ of $K$;
- $L$-homomorphisms between the $L$-groups of connected reductive groups over a number field;
- the Satake parameter $A_{\pi_v} \rtimes \mathrm{Frob}_v$ of an unramified representation of an unramified group that is not split over $K_v$;
- the homomorphism $\rho^*$ of spherical Hecke algebras from $\mathcal{H}(G(K_v), K_{G,v})$ to $\mathcal{H}(H(K_v), K_{H,v})$, for hyperspecial subgroups $K_{G,v} \subset G(K_v)$ and $K_{H,v} \subset H(K_v)$, attached to an unramified $L$-homomorphism $\rho$ through the Satake isomorphisms;
- weak functorial transfers, which match Satake parameters at almost all places, and strong ones, which match local Langlands parameters at every place;
- the equality of the partial $L$-functions $L^S(s, \Pi, r)$ and $L^S(s, \pi, r \circ \rho)$ for a weak functorial transfer $\Pi$ of $\pi$ along $\rho$;
- the global $L$-packets of the refined formulation;
- the archimedean local Langlands correspondence for connected reductive groups other than $\mathrm{GL}_n$, and the local functorial transfer that it gives at the archimedean places;
- Arthur's endoscopic transfer from classical groups to $\mathrm{GL}_N$.

## Depends on

- [Automorphic Langlands L-function attached to an L-group representation](automorphic-langlands-l-function.md), for partial Langlands $L$-functions $L^S(s, \pi, r)$ and $L$-groups
- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for the restricted tensor-product factorization of automorphic representations
- [Base change and automorphic induction for GLₙ](../automorphic-representations-of-gl-n/base-change-and-automorphic-induction-for-gl-n.md), for established cyclic base change and automorphic induction instances
- [Linear algebraic groups over local fields and their groups of rational points](../../reductive-groups-over-local-fields/linear-algebraic-groups-over-local-fields.md), for connected reductive groups over a field
- [Semidirect product of groups](../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md), for the semidirect products ${}^L H$ and ${}^L G$
- [Langlands dual group and L-group of a reductive group](../../reductive-groups-over-local-fields/reductive-structure-and-satake-theory/langlands-dual-group-and-l-group.md), for the dual group with its pinned Galois action over the completions of $K$ at the finite places
- [Automorphic forms, cusp forms and automorphic representations](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md), for automorphic representations of $H(\mathbb{A}_K)$ and $G(\mathbb{A}_K)$
- [Unramified Satake parameters and local Langlands L-factors for split reductive groups](../../reductive-groups-over-local-fields/reductive-structure-and-satake-theory/unramified-satake-isomorphism-and-parameters.md), for Satake parameters as semisimple conjugacy classes in the dual group at the places where the group is split

## Proof depends on

- [Automorphic Langlands L-function attached to an L-group representation](automorphic-langlands-l-function.md), for the equality of partial Euler products $L^S(s, \Pi, r) = L^S(s, \pi, r \circ \rho)$
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for unramified Satake parameters and the induced map on spherical Hecke algebras

## Related topics

- [Weak base change for GLₙ](../automorphic-representations-of-gl-n/cyclic-base-change/weak-base-change.md), for weak transfer along cyclic extensions of number fields
- [Weak lifting and descent in prime degree](../automorphic-representations-of-gl-n/cyclic-base-change/weak-lifting-and-descent.md), for the lifts and descents of cuspidal representations under cyclic base change
- [Automorphic induction for a cyclic extension of prime degree](../automorphic-representations-of-gl-n/cyclic-base-change/cyclic-automorphic-induction.md)
- [Dihedral automorphic induction from quadratic extensions to GL₂](hecke-dihedral-automorphic-induction-gl2.md)
- [Global Jacquet–Langlands correspondence between inner forms of GLₙ](global-jacquet-langlands-correspondence.md)
- [Gelbart–Jacquet symmetric-square functorial lift from GL₂ to GL₃](gelbart-jacquet-symmetric-square-lift.md)
- [Kim–Shahidi symmetric-cube and Kim symmetric-fourth functorial lifts](kim-shahidi-symmetric-cube-and-fourth-lifts.md)
- [Endoscopic classification and base change for unitary groups](../endoscopic-classification-and-base-change-for-unitary-groups.md), for weak base change from unitary groups to $\mathrm{GL}_N$
- [Local Langlands correspondence for GLₙ](../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/local-langlands-correspondence-for-gl-n.md), for local parameters of representations of $\mathrm{GL}_n$ over p-adic fields
- [Weil groups of local fields and the archimedean local Langlands correspondence for GLₙ](../../reductive-groups-over-local-fields/weil-groups-and-the-archimedean-local-langlands-correspondence.md), for local parameters of representations of $\mathrm{GL}_n(\mathbb{R})$ and $\mathrm{GL}_n(\mathbb{C})$
- [Characters, principal series and the Langlands classification for real reductive groups](../../reductive-groups-over-local-fields/representations-of-real-reductive-groups/principal-series-of-real-reductive-groups.md), for the Langlands classification of irreducible Harish-Chandra modules

## Sources

- R. P. Langlands, "Problems in the theory of automorphic forms", Lecture Notes in Math. 170, Springer, 1970, §2, pp. 18–26 ([DOI](https://doi.org/10.1007/BFb0079065)).
- A. Borel, "Automorphic L-functions", Proc. Sympos. Pure Math. 33, Part 2, AMS, 1979, §15–§17, pp. 50–56 ([AMS](https://www.ams.org/books/pspum/033.2/)).
- J. Arthur, "The principle of functoriality", Bull. Amer. Math. Soc. (N.S.) 40 (2003), 39–53 ([DOI](https://doi.org/10.1090/S0273-0979-02-00963-1)).
