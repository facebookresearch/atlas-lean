# Shimura datum and complex Shimura variety

A Shimura datum $(G, X)$ consists of a connected reductive $\mathbb{Q}$-group $G$ and a $G(\mathbb{R})$-conjugacy class $X$ of homomorphisms $\mathbb{S} \to G_{\mathbb{R}}$ satisfying Deligne's axioms SV1–SV3, giving complex Shimura varieties $\mathrm{Sh}_K(G, X)(\mathbb{C})$ as $G(\mathbb{Q}) \backslash (X \times G(\mathbb{A}_f)/K)$.

Let $\mathbb{S} = \mathrm{Res}_{\mathbb{C}/\mathbb{R}} \mathbb{G}_m$ be the Deligne torus over $\mathbb{R}$ (so $\mathbb{S}(\mathbb{R}) = \mathbb{C}^\times$).

**Definition (Shimura datum, Deligne).** A **Shimura datum** is a pair $(G, X)$ consisting of a connected reductive algebraic group $G$ over $\mathbb{Q}$ and a $G(\mathbb{R})$-conjugacy class $X$ of homomorphisms $h \colon \mathbb{S} \to G_{\mathbb{R}}$ satisfying axioms (SV1)–(SV3):

1. **(SV1)** For every $h \in X$, the Hodge structure induced on $\mathrm{Lie}(G_{\mathbb{R}})$ by $\mathrm{Ad} \circ h$ has only weights $(-1, 1)$, $(0, 0)$, and $(1, -1)$.
2. **(SV2)** For every $h \in X$, $\mathrm{ad}(h(i))$ is a Cartan involution of the adjoint group $G_{\mathbb{R}}^{\mathrm{ad}}$ (so the real form of $G^{\mathrm{ad}}$ twisted by $\mathrm{ad}(h(i))$ is compact).
3. **(SV3)** The adjoint group $G^{\mathrm{ad}}$ has no nontrivial $\mathbb{Q}$-factor $H$ on which the projection of $h$ is trivial (equivalently, $H(\mathbb{R})$ is compact).

Under (SV1)–(SV3), every connected component $X^+$ of $X$ is a Hermitian symmetric domain, and $X$ carries a canonical $G(\mathbb{R})$-invariant complex structure.

**Complex Shimura variety and reflex field.**

- For any compact open subgroup $K \subset G(\mathbb{A}_f)$, the **complex Shimura variety** at level $K$ is the finite disjoint union of arithmetic quotients of Hermitian symmetric domains

    $$\mathrm{Sh}_K(G, X)(\mathbb{C}) = G(\mathbb{Q}) \backslash \bigl(X \times G(\mathbb{A}_f) / K\bigr).$$

    By the Baily–Borel theorem, $\mathrm{Sh}_K(G, X)(\mathbb{C})$ is the set of complex points of a normal quasi-projective algebraic variety over $\mathbb{C}$, which is smooth whenever $K$ is **neat** (in Borel's eigenvalue sense, which implies that for every $g \in G(\mathbb{A}_f)$ the image of $G(\mathbb{Q}) \cap g K g^{-1}$ in $G^{\mathrm{ad}}(\mathbb{Q})$ is torsion-free).
- Associated to any $h \in X$ is the Hodge cocharacter $\mu_h \colon \mathbb{G}_{m,\mathbb{C}} \to G_{\mathbb{C}}$ defined by $\mu_h(z) = h_{\mathbb{C}}(z, 1)$ under $\mathbb{S}_\mathbb{C} \cong \mathbb{G}_{m,\mathbb{C}}^2$. The **reflex field** $E(G, X) \subset \mathbb{C}$ is the finite extension of $\mathbb{Q}$ equal to the field of definition of the $G(\mathbb{C})$-conjugacy class of $\mu_h$.

Prototype: taking $G = \mathrm{GL}_{2,\mathbb{Q}}$ and $X = \mathbb{H}^{\pm}$ (the conjugacy class of $h(x + iy) = \begin{pmatrix} x & y \\ -y & x \end{pmatrix}$) gives $E(\mathrm{GL}_2, \mathbb{H}^{\pm}) = \mathbb{Q}$, and for $K = K_0(N)$ or $K_1(N)$ recovers the open modular curves $Y_0(N)(\mathbb{C})$ and $Y_1(N)(\mathbb{C})$.

## Depends on

- [Adelic points of reductive groups: the norm-one subgroup and maximal compact subgroups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/adelic-points-of-reductive-groups.md), for adelic points $G(\mathbb{A}_f)$ and finiteness of $G(\mathbb{Q}) \backslash G(\mathbb{A}_f) / K$
- [Hermitian symmetric spaces and their compact duals](../../reductive-groups-over-local-fields/representations-of-real-reductive-groups/hermitian-symmetric-spaces.md), for Hermitian symmetric spaces attached to real reductive groups
- [Modular curve of a group of level $N$ and its standard model over $\mathbb{Q}$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/modular-curve-of-a-group-of-level-n.md), for modular curves as the $\mathrm{GL}_2$ Shimura variety prototype

## Proof depends on

- [Hermitian symmetric spaces and their compact duals](../../reductive-groups-over-local-fields/representations-of-real-reductive-groups/hermitian-symmetric-spaces.md), for the complex structure on connected components $X^+$ from axioms SV1–SV2
- [Adelic points of reductive groups: the norm-one subgroup and maximal compact subgroups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/adelic-points-of-reductive-groups.md), for finiteness of connected components indexed by $G(\mathbb{Q})_+ \backslash G(\mathbb{A}_f) / K$

## Sources

- P. Deligne, "Variétés de Shimura: interprétation modulaire, et techniques de construction de modèles canoniques", Proc. Sympos. Pure Math. 33, Part 2, AMS, 1979, pp. 247–289, §2.1 ([AMS](https://www.ams.org/books/pspum/033.2/)).
- J. S. Milne, "Introduction to Shimura varieties", in *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4, AMS, 2005, pp. 265–378, §5, Definition 5.5 and §12 ([Clay](https://www.claymath.org/publications/harmonic-analysis-the-trace-formula-and-shimura-varieties/)).
