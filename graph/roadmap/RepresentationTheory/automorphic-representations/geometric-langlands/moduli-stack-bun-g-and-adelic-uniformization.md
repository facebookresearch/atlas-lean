# Moduli stack Bun_G of principal G-bundles and Weil's adelic uniformization

For a smooth projective curve $X$ over $k$ and a split connected reductive group $G$, the moduli stack $\mathrm{Bun}_G$ of principal $G$-bundles on $X$ is a smooth algebraic stack locally of finite type of dimension $(g - 1)\dim G$, whose $\mathbb{F}_q$-points realize the automorphic double-coset quotient via Weil uniformization.

Let $X$ be a smooth projective geometrically connected curve of genus $g \ge 0$ over a field $k$, and let $G$ be a split connected reductive algebraic group over $k$.

**Definition (The moduli stack $\mathrm{Bun}_G$).** The **moduli stack of principal $G$-bundles on $X$** is the category fibered in groupoids $\mathrm{Bun}_G$ over the fppf site of $k$-schemes whose groupoid of $S$-points $\mathrm{Bun}_G(S)$ is the groupoid of étale-locally trivial (equivalently fppf-locally trivial, since $G$ is smooth) principal $G$-bundles ($G$-torsors) $\mathcal{P} \to X \times_k S$ and their isomorphisms.

**Fundamental structural properties.**

1. **Algebraicity and dimension.** $\mathrm{Bun}_G$ is a smooth algebraic (Artin) stack locally of finite type over $k$, of pure dimension $(g - 1)\dim G$. Its connected components over an algebraically closed field are canonically indexed by the algebraic fundamental group $\pi_1(G) = X_*(T) / \mathbb{Z}\Phi^\vee$ (for $G = \mathrm{GL}_n$, $\pi_1(\mathrm{GL}_n) = \mathbb{Z}$, recording the degree of a rank-$n$ vector bundle).
2. **Weil's adelic uniformization.** When $k = \mathbb{F}_q$ with function field $F = \mathbb{F}_q(X)$, adele ring $\mathbb{A}_F$, and integral adeles $\mathcal{O}_{\mathbb{A}} = \prod_v \mathcal{O}_{F_v}$, choosing a generic trivialization of a $G$-bundle and local trivializations at every closed point $v \in \lvert X \rvert$ yields a canonical equivalence of groupoids (and bijection on isomorphism classes)

    $$\mathrm{Bun}_G(\mathbb{F}_q) \simeq G(F) \backslash G(\mathbb{A}_F) / G(\mathcal{O}_{\mathbb{A}}).$$

    Under Grothendieck's function-sheaf dictionary, unramified automorphic functions on $G(F) \backslash G(\mathbb{A}_F) / G(\mathcal{O}_{\mathbb{A}})$ correspond to Frobenius trace functions of $\ell$-adic complexes on $\mathrm{Bun}_G$.
3. **Beauville–Laszlo uniformization.** For a semisimple $G$ and a single $k$-point $x \in X(k)$ with formal disc $D_x = \mathrm{Spec} \widehat{\mathcal{O}}_{X,x}$, punctured disc $D_x^\circ$, and affine Grassmannian $\mathrm{Gr}_{G, x}$, restricting to $X \setminus \{x\}$ gives the uniformization morphism $\mathrm{Gr}_{G, x} \to \mathrm{Bun}_G$ identifying $\mathrm{Bun}_G$ with $G(X \setminus \{x\}) \backslash \mathrm{Gr}_{G, x}$ (when $G$ is semisimple over an algebraically closed field of characteristic $0$, or more generally via Harder–Drinfeld–Simpson).

## Depends on

- [Meromorphic Group Factorization unique](../../../AlgebraicGeometry/moduli-of-bundles/affine-grassmannians/meromorphic-modifications-of-g-torsors/meromorphic-group-factorization-unique.md), for $G$-torsors and meromorphic modifications along punctured discs
- [Adelic points of reductive groups: the norm-one subgroup and maximal compact subgroups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/adelic-points-of-reductive-groups.md), for adelic double-coset quotients $G(F) \backslash G(\mathbb{A}_F) / K$
- [Linear algebraic groups over local fields and their groups of rational points](../../reductive-groups-over-local-fields/linear-algebraic-groups-over-local-fields.md), for connected reductive algebraic groups

## Proof depends on

- [Meromorphic Group Factorization unique](../../../AlgebraicGeometry/moduli-of-bundles/affine-grassmannians/meromorphic-modifications-of-g-torsors/meromorphic-group-factorization-unique.md), for formal gluing of $G$-torsors along punctured formal discs (Beauville–Laszlo)
- [Adelic points of reductive groups: the norm-one subgroup and maximal compact subgroups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/adelic-points-of-reductive-groups.md), for identifying adelic double cosets with isomorphism classes of bundles over $\mathbb{F}_q$

## Sources

- C. Sorger, "Lectures on moduli of principal G-bundles over algebraic curves", in *School on Algebraic Geometry (Trieste, 1999)*, ICTP Lect. Notes 1, 2000, pp. 1–57, §2–§3 ([ICTP](https://publications.ictp.it/lns/vol1.html)).
- J. Heinloth, "Uniformization of $\mathcal{G}$-bundles", Math. Ann. 347 (2010), 499–528, Theorem 1 and §2 ([DOI](https://doi.org/10.1007/s00208-009-0443-4)).
- E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced Mathematics 103, Cambridge University Press, 2007, Chapter 1, §1.3 and Chapter 3 ([DOI](https://doi.org/10.1017/CBO9780511618796)).
