# Completed unramified descent

Let $R$ be a complete discrete valuation ring with residue field $k$, $k_s$ a separable closure of $k$, and $R' = \widehat{R^{\mathrm{un}}}$ the completion of the maximal unramified extension of $R$ with residue field $k_s$, with its canonical action of $G_k = \operatorname{Gal}(k_s/k)$ over $R$. Let $M$ be a finitely generated $R'$-module with a semilinear action of $G_k$ that is continuous for the natural topology of $M$. Then:

- $M^{G_k}$ is a finitely generated $R$-module;
- the natural map $\alpha_M \colon R' \otimes_R M^{G_k} \to M$ is an isomorphism, so $M^{G_k}$ has the same rank and invariant factors over $R$ as $M$ over $R'$;
- the functor $M \mapsto M^{G_k}$ is exact, and $M^{G_k}$ is free over $R$ if and only if $M$ is free over $R'$.

With $R = \mathcal{O}_K$ for a $p$-adic field $K$, after inverting $p$: for an unramified continuous character $\eta \colon G_k \to \mathcal{O}_K^\times$, $\widehat{K^{\mathrm{un}}}(\eta) \cong \widehat{K^{\mathrm{un}}}$ as $\widehat{K^{\mathrm{un}}}$-vector spaces with semilinear $G_k$-action, so $C(\eta) \cong C$ as $C$-representations of $G_K$.

## Depends on

None among the pages.

## Proof depends on

- [Galois descent for semilinear actions](galois-descent-for-semilinear-actions.md), clause 1 for $k_s/k$, in the $\pi$-torsion case, where $M$ is a finite-dimensional $k_s$-vector space with a semilinear action of $G_k$ having open stabilizers; it also makes a $\pi$-torsion $M'$ equivariantly isomorphic to $k_s^n$
- additive Hilbert 90, $H^1(G_k, k_s) = 0$ for the discrete topology on $k_s$ (Fontaine–Ouyang, Theorem 1.114 (1)), which then gives $H^1(G_k, M') = 0$
- faithful flatness of $R \to R'$; exactness of inverse limits on sequences of finite-length $R$-modules; and $\pi$-adic completeness with a successive approximation argument

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: Lemma 3.2.6 with its proof, pp. 36–37; proof of Theorem 14.3.4, pp. 254–255 (degree $0$: $C_K(\eta)^{G_K} = (\mathcal{O}_{\widehat{K^{\mathrm{un}}}}(\eta))^{G_k}[1/p]$ by Lemma 3.2.6, then ordinary Galois descent along $K'/K$; degree $1$: "$\widehat{K^{\mathrm{un}}}(\eta) \simeq \widehat{K^{\mathrm{un}}}$" and "$C_K(\eta) \simeq C_K$ in $\mathrm{Rep}_{C_K}(G_K)$").
- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  Theorem 1.114 (1) ("$H^1(L/K, L) = 0$", for a Galois extension "finite or not"), p. 45.
