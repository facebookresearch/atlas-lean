# Yau's variational formula for resolvents of generators with antisymmetric drift

For any generator $\mathcal{L} = \mathcal{L}_0 + \mathcal{A}$ with symmetric nonpositive $\mathcal{L}_0$ and antisymmetric $\mathcal{A}$, the resolvent quadratic form $\langle f, (\mu - \mathcal{L})^{-1} f \rangle$ admits a dual supremum–infimum variational characterization over the core $\mathcal{C}$.

Let $(\mathcal{L}, \mathcal{C})$ be a Markov generator on $L^2(\mu_0)$ with core $\mathcal{C}$ decomposing as $\mathcal{L} = \mathcal{L}_0 + \mathcal{A}$, where $\mathcal{L}_0 = \mathcal{L}_0^* \le 0$ and $\mathcal{A}^* = -\mathcal{A}$ on $\mathcal{C}$. Let $\mu > 0$ and $f \in L^2(\mu_0)$.

**Lemma (Yau's variational representation for nonsymmetric resolvents).** For every $\mu > 0$,

$$
\bigl\langle f,\, (\mu - \mathcal{L})^{-1} f \bigr\rangle = \sup_{g \in \mathcal{C}} \Bigl\{ 2 \langle f, g \rangle - \bigl\langle g,\, (\mu - \mathcal{L}_0) g \bigr\rangle - \bigl\langle \mathcal{A} g,\, (\mu - \mathcal{L}_0)^{-1} \mathcal{A} g \bigr\rangle \Bigr\},
$$

and symmetrically for the dual infimum bound:

$$
\bigl\langle f,\, (\mu - \mathcal{L})^{-1} f \bigr\rangle = \inf_{g \in \mathcal{C}} \Bigl\{ \bigl\langle (f + \mathcal{A} g),\, (\mu - \mathcal{L}_0)^{-1} (f + \mathcal{A} g) \bigr\rangle + \bigl\langle g,\, (\mu - \mathcal{L}_0) g \bigr\rangle \Bigr\}.
$$

Because both functionals are quadratic in $g$, restricting the supremum to finite-chaos subspaces yields rigorous **lower bounds** on $\langle f, (\mu - \mathcal{L})^{-1} f \rangle$, while evaluating the infimum at explicit trial functions or truncating the continued-fraction resolvent yields rigorous **upper bounds**.

## Depends on

- [Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators](fock-space-generator-decomposition.md)

## Proof depends on

- [Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators](fock-space-generator-decomposition.md)

## Sources

- H.-T. Yau, *$(log t)^{2/3}$ law of the two dimensional asymmetric simple exclusion process*, Ann. of Math. (2) 159 (2004), 377–405, Section 2, Lemma 2.1, [Annals](https://doi.org/10.4007/annals.2004.159.377).
- T. Komorowski, C. Landim, and S. Olla, *Fluctuations in Markov Processes: Time Symmetry and Martingale Approximation*, Grundlehren der mathematischen Wissenschaften 345, Springer (2012), Chapter 2, Lemma 2.5, [Springer](https://doi.org/10.1007/978-3-642-29880-6).
- G. Cannizzaro, D. Erhard, and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), 3044–3103, Section 3.1, [Wiley](https://doi.org/10.1002/cpa.22108).
