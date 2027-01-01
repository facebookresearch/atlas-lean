# Vanishing in degrees at least two of the continuous cohomology of the cyclotomic Z_p-quotient on the completed tower

Let $K$ be a $p$-adic field, that is, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$. Let $\chi$ be the cyclotomic character, $K_\infty$ the cyclotomic $\mathbb{Z}_p$-extension of $K$ with $\Gamma_K = \operatorname{Gal}(K_\infty/K) \cong \mathbb{Z}_p$, and for $i \in \mathbb{Z}$ let $\hat K_\infty(i)$ be the completion $\hat K_\infty$ with the action $\sigma \cdot x = \chi(\sigma)^i\sigma(x)$. Then

$$
H^n_{\mathrm{cont}}(\Gamma_K, \hat K_\infty(i)) = 0 \qquad\text{for all } i \in \mathbb{Z} \text{ and all } n \ge 2,
$$

in continuous cochain cohomology. The field $K$ need not be a finite extension of $\mathbb{Q}_p$.

This is used in the [continuous cohomology of the cyclotomic Z_p-quotient on the twists of the completed tower](cohomology-of-gamma-on-twists-of-the-completed-tower.md).

## Depends on

- [Tate's normalized traces](tate-normalized-traces.md), for $\hat K_\infty$
- [Cyclotomic character and Tate twists](../../../../cyclotomic-character/exists-cyclotomic-character-tate-twists.md), for $\chi$
- [Continuous cohomology](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/continuous-cohomology.md), for continuous cochain cohomology

## Proof depends on

- [Continuous cohomology of $\mathbb Z_p$ on $p$-adically complete modules in degrees at least two](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/cohomology-of-z-p-on-p-adically-complete-modules.md), for the Banach space $\hat K_\infty(i)$ over $\mathbb{Q}_p$, whose norm is ultrametric

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  proof of Proposition 4.46, p. 106 (for $n \ge 2$: "the Hochschild-Serre spectral sequence", "noting that the cohomological dimension of $\Gamma_K$ is 1"; for $m$ with $v_K(\chi(\gamma_m) - 1) > d$, $\chi(\gamma_m)^i\gamma_m - 1$ is invertible in $X_m$ by Proposition 1.104).
- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: proof of Proposition 14.3.2, p. 252 ("There is no Hochschild-Serre spectral sequence, due to the continuity conditions, but we can adapt the idea by working “by hand” as follows.").
