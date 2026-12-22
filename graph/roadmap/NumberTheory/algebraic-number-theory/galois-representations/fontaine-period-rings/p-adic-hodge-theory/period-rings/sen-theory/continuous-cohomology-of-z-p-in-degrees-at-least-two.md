# Vanishing in degrees at least two of the continuous cohomology of the cyclotomic Z_p-quotient on the completed tower

This node is still to be broken down. It covers the vanishing in degrees $n \ge 2$ used in the [continuous cohomology of the cyclotomic Z_p-quotient on the twists of the completed tower](cohomology-of-gamma-on-twists-of-the-completed-tower.md). Let $K$ be a $p$-adic field, $\chi$ the cyclotomic character, $K_\infty$ the cyclotomic $\mathbb{Z}_p$-extension of $K$ with $\Gamma_K = \operatorname{Gal}(K_\infty/K) \cong \mathbb{Z}_p$, and $\hat K_\infty(i)$ the completion $\hat K_\infty$ with $\sigma \cdot x = \chi(\sigma)^i\sigma(x)$, for $i \in \mathbb{Z}$. The statement is that $H^n_{\mathrm{cont}}(\Gamma_K, \hat K_\infty(i)) = 0$ for all $i$ and all $n \ge 2$, in continuous cochain cohomology. Fontaine–Ouyang obtain the corresponding vanishing of $H^n(G_K, C(i))$ from a Hochschild–Serre spectral sequence, "noting that the cohomological dimension of $\Gamma_K$ is 1". Those tools, as stated on the pages on the [Hochschild–Serre spectral sequence](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/hochschild-serre-spectral-sequence.md), the [cohomology of torsion-free procyclic groups](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-of-torsion-free-procyclic-groups.md) and the [cohomological dimension of a profinite group](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/cohomological-dimension.md), concern discrete (torsion) modules, whereas $\hat K_\infty(i)$ is a $p$-adic Banach space. The [Tate–Sen theorem](../../tate-sen-theorem.md) states the degree $\ge 2$ vanishing only for finite extensions of $\mathbb{Q}_p$, and this node may be restricted to that case.

## Depends on

- [Tate's normalized traces](tate-normalized-traces.md), for $\hat K_\infty$, $K_m$ and $\gamma_m$
- [Cyclotomic character and Tate twists](../../../../cyclotomic-character/exists-cyclotomic-character-tate-twists.md), for $\chi$
- [Continuous cohomology](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/continuous-cohomology.md), for continuous cochain cohomology

## Proof depends on

- the inputs listed under Expansion; none of them is supplied by the cited sources in the form needed

## Expansion

A good expansion states and links:

1. the reduction to a finite layer: for $m$ large, the decomposition $\hat K_\infty(i) = K_m(i) \oplus X_m(i)$ by [Tate's normalized traces](tate-normalized-traces.md), stable under $\Gamma_K$, with $\chi(\gamma_m)^i\gamma_m - 1$ invertible on $X_m$ with bounded inverse; and the passage from $\Gamma_{K_m}$ to $\Gamma_K$ in degrees $n \ge 2$ for continuous cochains, through the finite group $\operatorname{Gal}(K_m/K)$ acting on $\mathbb{Q}$-vector spaces;
2. the vanishing of $H^n_{\mathrm{cont}}(\Gamma_{K_m}, X_m(i))$ for $n \ge 2$, from the bounded invertibility of $\chi(\gamma_m)^i\gamma_m - 1$ on $X_m$;
3. the vanishing of $H^n_{\mathrm{cont}}(\Gamma_{K_m}, K_m(i))$ for $n \ge 2$. When $K$ is a finite extension of $\mathbb{Q}_p$, $K_m(i)$ is a finite-dimensional $\mathbb{Q}_p$-vector space, and Tate's results on continuous cohomology with coefficients in finitely generated $\mathbb{Z}_\ell$-modules and $\mathbb{Q}_\ell$-vector spaces apply ([Rational ℓ-adic cohomology](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/rational-l-adic-cohomology.md)), together with $\operatorname{cd}_p \mathbb{Z}_p = 1$ ([Cohomology of torsion-free procyclic groups](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-of-torsion-free-procyclic-groups.md), [Cohomological dimension of a profinite group](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/cohomological-dimension.md)).

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  proof of Proposition 4.46, p. 106 (for $n \ge 2$: "the Hochschild-Serre spectral sequence", "noting that the cohomological dimension of $\Gamma_K$ is 1"; for $m$ with $v_K(\chi(\gamma_m) - 1) > d$, $\chi(\gamma_m)^i\gamma_m - 1$ is invertible in $X_m$ by Proposition 1.104).
- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: proof of Proposition 14.3.2, p. 252 ("There is no Hochschild-Serre spectral sequence, due to the continuity conditions, but we can adapt the idea by working “by hand” as follows.").
