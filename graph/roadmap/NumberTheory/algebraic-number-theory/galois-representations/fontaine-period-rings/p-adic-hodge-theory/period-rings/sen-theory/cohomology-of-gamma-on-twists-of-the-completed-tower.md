# Continuous cohomology of the cyclotomic Z_p-quotient on the twists of the completed tower

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, and $v_K$ as on [Tate's normalized traces](tate-normalized-traces.md). Let $\chi$ be the cyclotomic character and $K_\infty \subset \bar K$ the cyclotomic $\mathbb{Z}_p$-extension of $K$, with $\Gamma_K = \operatorname{Gal}(K_\infty/K) \cong \mathbb{Z}_p$, topological generator $\gamma$, $\Gamma_{K_m} = \Gamma_K^{p^m} = \operatorname{Gal}(K_\infty/K_m)$ and $\gamma_m = \gamma^{p^m}$. Fix $n_0$ with $K_\infty/K_{n_0}$ totally ramified, and let $d$ be the constant of Tate's normalized traces for $K_\infty/K_{n_0}$. For $i \in \mathbb{Z}$, let $\hat K_\infty(i)$ be $\hat K_\infty$ with $\sigma \cdot x = \chi(\sigma)^i\sigma(x)$. Then:

1. for every $m \ge n_0$ with $v_K(\chi(\gamma_m) - 1) > d$,

    $$H^1_{\mathrm{cont}}(\Gamma_{K_m}, \hat K_\infty(i)) = \begin{cases} K_m & \text{if } i = 0, \\ 0 & \text{if } i \ne 0; \end{cases}$$

    for $i = 0$, through $c \mapsto c(\gamma_m)$ on $\operatorname{Hom}_{\mathrm{cont}}(\Gamma_{K_m}, K_m)$;
2. $H^1_{\mathrm{cont}}(\Gamma_K, \hat K_\infty(i)) = 0$ for $i \ne 0$, and $H^1_{\mathrm{cont}}(\Gamma_K, \hat K_\infty) = H^1_{\mathrm{cont}}(\Gamma_K, K) = \operatorname{Hom}_{\mathrm{cont}}(\Gamma_K, K) = K \cdot \log\chi$ is a one-dimensional $K$-vector space;
3. $H^n_{\mathrm{cont}}(\Gamma_K, \hat K_\infty(i)) = 0$ for all $i$ and all $n \ge 2$.

## Depends on

- [Tate's normalized traces](tate-normalized-traces.md), for $\hat K_\infty$, $K_m$, $\gamma_m$ and $d$
- [Cyclotomic character and Tate twists](../../../../cyclotomic-character-and-tate-twists.md), for $\chi$ and the twists
- [Continuous cohomology](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/continuous-cohomology.md), for continuous cochain cohomology

## Proof depends on

- [Tate's normalized traces](tate-normalized-traces.md), for Proposition 1.104 over $K_{n_0}$. Clause 1 gives $\hat K_\infty = K_m \oplus X_m$, a decomposition stable under $\Gamma_K$. Clause 2 makes $\gamma_m - 1$ invertible on $X_m$ ($i = 0$). The Neumann-series argument of clause 3, valid when $v_K(\chi(\gamma_m)^{-i} - 1) > d$, makes $\chi(\gamma_m)^i\gamma_m - 1$ invertible on $X_m$ ($i \ne 0$). On $K_m$, $\Gamma_{K_m}$ acts trivially, so $\chi(\gamma_m)^i\gamma_m - 1$ acts as $\chi(\gamma_m)^i - 1$, which is invertible for $i \ne 0$ because $\chi(\gamma_m)$ is not a root of unity, and zero for $i = 0$.
- [Cyclotomic character and Tate twists](../../../../cyclotomic-character-and-tate-twists.md), for $\chi(\Gamma_K)$ being open in $\mathbb{Z}_p^\times$, so that $\chi(\gamma_m) \to 1$ and $\chi(\gamma_m)$ is not a root of unity, and for $\log\chi \colon \Gamma_K \to \mathbb{Z}_p$ being a nonzero continuous homomorphism, which spans $\operatorname{Hom}_{\mathrm{cont}}(\Gamma_K, K)$ since $\Gamma_K \cong \mathbb{Z}_p$ is procyclic
- the description of continuous $1$-cocycles of a procyclic group by their value at a topological generator: $(\gamma_m - 1) \cdot c(g) = (g - 1) \cdot c(\gamma_m)$, by induction on powers of $\gamma_m$ and density. It identifies $H^1_{\mathrm{cont}}(\Gamma_{K_m}, M)$ with $M/(\chi(\gamma_m)^i\gamma_m - 1)M$ for the summands above. Fontaine–Ouyang use this implicitly; Brinon–Conrad write it out in the proof of Theorem 14.3.4, p. 254. The description of the [cohomology of torsion-free procyclic groups](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-of-torsion-free-procyclic-groups.md) is for discrete modules.
- [Inflation–restriction in degree one for continuous cocycles](inflation-restriction-in-degree-one-for-continuous-cocycles.md), for the passage from $\Gamma_{K_m}$ to $\Gamma_K$ (clause 2), with $\hat K_\infty(i)^{\Gamma_{K_m}} = K_m(i)$ from the decomposition above, and [Vanishing of cohomology on modules uniquely divisible by the primes dividing the order](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/vanishing-on-modules-uniquely-divisible-by-the-order.md), for the vanishing of the cohomology of the finite group $\operatorname{Gal}(K_m/K)$ in positive degrees on $\mathbb{Q}$-vector spaces
- [Continuous cohomology of Z_p in degrees at least two](continuous-cohomology-of-z-p-in-degrees-at-least-two.md), for clause 3. Fontaine–Ouyang argue from "the cohomological dimension of $\Gamma_K$ is 1" with a Hochschild–Serre spectral sequence; the forms of these on the pages on the [Hochschild–Serre spectral sequence](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/hochschild-serre-spectral-sequence.md) and the [cohomological dimension of a profinite group](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/cohomological-dimension.md) are for discrete modules, while the coefficients here are $p$-adic Banach spaces.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  Proposition 4.46 with its proof, pp. 105–106. The proof covers the computation $H^1(\Gamma_{K_m}, \hat K_\infty(i)) = \hat K_\infty/(\chi^i(\gamma_m)\gamma_m - 1)$, the conditions "$m$ large enough such that $v_K(\chi(\gamma_m) - 1) > d$" and "$\#\operatorname{Gal}(K_m/K)$ is invertible", and $K = H^1(\Gamma_K, \hat K_\infty) = H^1(\Gamma_K, K) = \operatorname{Hom}(\Gamma_K, K) = K \cdot \log\chi$. For $n \ge 2$ it uses "the Hochschild-Serre spectral sequence", "noting that the cohomological dimension of $\Gamma_K$ is 1". Proof of Corollary 4.45, p. 105 (there is $n$ with $K_\infty/K_n$ totally ramified).
- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: proof of Theorem 14.3.4, p. 254 (continuous $1$-cocycles of $\operatorname{Gal}(K_\infty/K) \cong \mathbb{Z}_p$ through their value at $\gamma$, and $H^1(G_K, C_K) \cong H^1(\operatorname{Gal}(K_\infty/K), K) \oplus H^1(\operatorname{Gal}(K_\infty/K), X) \cong \operatorname{Hom}_{\mathrm{cont}}(\mathbb{Z}_p, K)$).
