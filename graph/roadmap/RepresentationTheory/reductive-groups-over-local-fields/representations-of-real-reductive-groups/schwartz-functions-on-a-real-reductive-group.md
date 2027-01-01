# Schwartz functions and densities on a real reductive group

Let $G$ be a real reductive group in the sense of Sun and Zhu: its Lie algebra $\mathfrak{g}$ is reductive, the group of components of $G$ is finite, and the connected Lie subgroup of $G$ with Lie algebra $[\mathfrak{g}, \mathfrak{g}]$ has finite centre. The [universal enveloping algebra](../../../Algebra/nonassociative-algebras/universal-enveloping-algebra.md) $\mathrm{U}(\mathfrak{g}_{\mathbb{C}})$ of the complexified Lie algebra acts on smooth functions on $G$ as the left-invariant differential operators.

- A function $f : G \to \mathbb{C}$ has **moderate growth** if, for some $n \ge 1$ and some continuous homomorphism $\rho : G \to \mathrm{GL}_n(\mathbb{C})$, every $x \in G$ satisfies $\lvert f(x) \rvert \le \operatorname{tr}\bigl(\overline{\rho(x)}^{\,t} \rho(x)\bigr) + \operatorname{tr}\bigl(\overline{\rho(x^{-1})}^{\,t} \rho(x^{-1})\bigr)$.
- A smooth function $f$ on $G$ is **tempered** if $Xf$ has moderate growth for every $X \in \mathrm{U}(\mathfrak{g}_{\mathbb{C}})$. The tempered functions form the space $C^{\xi}(G)$.
- A smooth function $f$ on $G$ is **Schwartz** if $\lvert f \rvert_{X, \phi} = \sup_{x \in G} \phi(x) \lvert (Xf)(x) \rvert$ is finite for every $X \in \mathrm{U}(\mathfrak{g}_{\mathbb{C}})$ and every positive function $\phi$ on $G$ of moderate growth. With the seminorms $\lvert \cdot \rvert_{X, \phi}$, the Schwartz functions form a nuclear Fréchet space $C^{\varsigma}(G)$.
- For a Haar measure $dg$ on $G$, the **Schwartz densities** on $G$ are the densities $f\,dg$ with $f$ Schwartz. They form the nuclear Fréchet space $D^{\varsigma}(G)$, whose topology makes $f \mapsto f\,dg$ a topological linear isomorphism from $C^{\varsigma}(G)$ onto $D^{\varsigma}(G)$.

## Depends on

- [Universal enveloping algebra of a Lie algebra](../../../Algebra/nonassociative-algebras/universal-enveloping-algebra.md)
- [Vector-valued integrals and distributions on Lie groups](../../lie-and-topological-representations/vector-valued-integrals-and-distributions-on-lie-groups.md)

## Sources

- B. Sun and C.-B. Zhu, *A general form of Gelfand–Kazhdan criterion*, Manuscripta Mathematica 136 (2011), 185–197, doi:[10.1007/s00229-011-0437-x](https://doi.org/10.1007/s00229-011-0437-x) (not read; unverified); read in arXiv:0903.1409v6: §1, conditions (a)–(c), moderate growth and tempered functions, p. 1, and Schwartz functions and densities, p. 2. <https://arxiv.org/abs/0903.1409v6>
