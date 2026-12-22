# Affine Grassmannian and spherical Schubert varieties

The affine Grassmannian $\mathrm{Gr}_G = LG / L^+G$ of a split reductive group $G$ is an ind-projective ind-scheme parametrizing $G$-torsors on the formal disc trivialized on the punctured disc, stratified by dominant coweight orbits $\mathrm{Gr}_G^\mu$ of dimension $\langle 2\rho, \mu \rangle$.

Let $k$ be a field and let $G$ be a split connected reductive algebraic group over $k$ with split maximal torus $T$, Borel subgroup $B$, dominant coweights $X_*(T)^+$, and half-sum of positive roots $\rho = \frac{1}{2} \sum_{\alpha \in \Phi^+} \alpha$. Define the **loop group** $LG$ and **positive loop (arc) group** $L^+G$ as the group-valued functors on $k$-algebras $R$ given by

$$LG(R) = G\bigl(R((t))\bigr), \qquad L^+G(R) = G\bigl(R[[t]]\bigr),$$

where $R[[t]]$ is the ring of formal power series and $R((t)) = R[[t]][t^{-1}]$.

**Definition (Affine Grassmannian and Schubert stratification).**

1. **Moduli and quotient realization.** The **affine Grassmannian** $\mathrm{Gr}_G$ is the fpqc quotient sheaf $LG / L^+G$ on $k$-algebras. Equivalently, for every $k$-algebra $R$, $\mathrm{Gr}_G(R)$ is the set of isomorphism classes of pairs $(\mathcal{E}, \beta)$ consisting of a $G$-torsor $\mathcal{E}$ on $\mathrm{Spec} R[[t]]$ together with a trivialization $\beta$ trivializing $\mathcal{E}$ over $\mathrm{Spec} R((t))$ over the punctured disc. For $G = \mathrm{GL}_n$, $\mathrm{Gr}_{\mathrm{GL}_n}(R)$ parametrizes $R[[t]]$-lattices $\Lambda \subset R((t))^n$ (projective $R[[t]]$-submodules of rank $n$ with $\Lambda[t^{-1}] = R((t))^n$).
2. **Ind-projectivity.** Because $G$ is reductive, $\mathrm{Gr}_G$ is representable by an **ind-projective ind-scheme** over $k$, i.e. a filtered colimit $\varinjlim_i Y_i$ of projective $k$-schemes along closed immersions (and in the mixed-characteristic Witt-vector analogue over $\mathbb{F}_p$, an ind-perfect projective scheme by Bhatt–Scholze and Zhu).
3. **Cartan stratification and spherical Schubert varieties.** Assume $k$ is algebraically closed. The $L^+G$-orbits on $\mathrm{Gr}_G$ are indexed bijectively by the dominant coweights $\mu \in X_*(T)^+$ via $\mu \mapsto \mathrm{Gr}_G^\mu = L^+G \cdot t^\mu$:

    $$\mathrm{Gr}_G = \bigsqcup_{\mu \in X_*(T)^+} \mathrm{Gr}_G^\mu, \qquad \overline{\mathrm{Gr}_G^\mu} = \bigsqcup_{\lambda \le \mu} \mathrm{Gr}_G^\lambda,$$

    where $\lambda \le \mu$ denotes dominance order ($\mu - \lambda \in \mathbb{Z}_{\ge 0} \Phi^\vee_+$). Each orbit $\mathrm{Gr}_G^\mu$ is a smooth locally closed subscheme of dimension $\langle 2\rho, \mu \rangle$, and its closure $\overline{\mathrm{Gr}_G^\mu}$ is a projective (generally singular) variety over $k$, the **spherical Schubert variety** of coweight $\mu$.

## Depends on

- [Moduli stack Bun_G of principal G-bundles and Weil's adelic uniformization](moduli-stack-bun-g-and-adelic-uniformization.md), for $G$-torsors and formal-disc uniformization
- [Meromorphic Group Factorization unique](../../../AlgebraicGeometry/moduli-of-bundles/affine-grassmannians/meromorphic-modifications-of-g-torsors/meromorphic-group-factorization-unique.md), for meromorphic modifications of $G$-torsors on punctured discs
- [Bounded Perfect Projective Representation](../../../AlgebraicGeometry/moduli-of-bundles/affine-grassmannians/witt-vector-affine-grassmannians/witt-lattice-grassmannian/bounded-perfect-projective-representatio.md), for the mixed-characteristic Witt-vector affine Grassmannian parallel

## Proof depends on

- [Meromorphic Group Factorization unique](../../../AlgebraicGeometry/moduli-of-bundles/affine-grassmannians/meromorphic-modifications-of-g-torsors/meromorphic-group-factorization-unique.md), for uniqueness of meromorphic factorization and lattice descriptions
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for the Cartan decomposition $G(k[[t]]) \backslash G(k((t))) / G(k[[t]]) \cong X_*(T)^+$

## Sources

- X. Zhu, "An introduction to affine Grassmannians and the geometric Satake equivalence", in *Geometry of Moduli Spaces and Representation Theory*, IAS/Park City Math. Ser. 24, AMS, 2017, pp. 59–154, §1–§2, Theorem 1.2.2 and Proposition 2.1.5 ([AMS](https://bookstore.ams.org/pcms-24)).
- I. Mirković and K. Vilonen, "Geometric Langlands duality and representations of algebraic groups over commutative rings", Ann. of Math. (2) 166 (2007), 95–143, §2 ([DOI](https://doi.org/10.4007/annals.2007.166.95)).
- B. Bhatt and P. Scholze, "Projectivity of the Witt vector affine Grassmannian", Invent. Math. 209 (2017), 329–423, Theorem 1.1 ([DOI](https://doi.org/10.1007/s00222-016-0710-4)).
