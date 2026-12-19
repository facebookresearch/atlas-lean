# Schwartz functions and tempered generalized functions on a real reductive group

A *real reductive group*, in the sense of Sun and Zhu, is a Lie group $G$ whose Lie algebra $\mathfrak{g}$ is reductive, with finitely many connected components, such that the connected subgroup with Lie algebra $[\mathfrak{g}, \mathfrak{g}]$ has finite centre; for example, $G=\mathrm{GL}_n(\mathbb R)$. A function $f$ on $G$ has *moderate growth* if there is a continuous homomorphism $\rho \colon G \to \mathrm{GL}_n(\mathbb{C})$ with $\lvert f(x) \rvert \le \operatorname{tr}(\overline{\rho(x)}^{t} \rho(x)) + \operatorname{tr}(\overline{\rho(x^{-1})}^{t} \rho(x^{-1}))$ for all $x \in G$. A smooth function $f$ is *tempered* if $Xf$ has moderate growth for every $X$ in the universal enveloping algebra $\mathrm{U}(\mathfrak{g}_{\mathbb{C}})$, acting as left-invariant differential operators.

A smooth function $f$ on $G$ is *Schwartz* if $\lvert f \rvert_{X,\phi} = \sup_{x \in G} \phi(x) \lvert (Xf)(x) \rvert$ is finite for every $X \in \mathrm{U}(\mathfrak{g}_{\mathbb{C}})$ and every positive function $\phi$ on $G$ of moderate growth; with these seminorms the Schwartz functions have their Schwartz topology. Fix a left Haar measure $dg$; the space of Schwartz densities consists of $f\,dg$ for Schwartz $f$, with the transported topology. Sun and Zhu use that this is a nuclear Fréchet space. Their Schwartz functions are not the Harish-Chandra Schwartz space (Remark 1.1). A *tempered generalized function* on $G$ is a continuous linear functional on the space of Schwartz densities; these form a space with the strong dual topology, the topology of uniform convergence on bounded sets of test densities. A tempered function defines such a functional by integration against the density.

## Depends on

- [Vector-valued integrals and distributions on Lie groups](../../lie-and-topological-representations/vector-valued-integrals-and-distributions-on-lie-groups.md), for distributions on Lie groups, to which tempered generalized functions restrict

## Proof depends on

None.

## Sources

- B. Sun and C.-B. Zhu, "A general form of Gelfand–Kazhdan criterion", [arXiv:0903.1409v6](https://arxiv.org/abs/0903.1409v6): §1, pp. 1–3 (real reductive groups, moderate growth, tempered functions, Schwartz functions and densities, tempered generalized functions).
