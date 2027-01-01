# Continuous cohomology of the cyclotomic Z_p-quotient on the twists of the completed tower

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, and $v_K$ as on [Tate's normalized traces](tate-normalized-traces.md). Let $K_\infty \subset \bar K$ be the cyclotomic $\mathbb{Z}_p$-extension of $K$, with $\Gamma_K = \operatorname{Gal}(K_\infty/K) \cong \mathbb{Z}_p$, topological generator $\gamma$, $\Gamma_{K_m} = \Gamma_K^{p^m} = \operatorname{Gal}(K_\infty/K_m)$ and $\gamma_m = \gamma^{p^m}$. Choose a closed $\mathbb Z_p$ factor complementary to the finite torsion in the Galois group of the full cyclotomic extension. Identify this factor with $\Gamma_K$ by restriction. Throughout all three clauses, $\chi$ denotes the cyclotomic character restricted to this factor and transported to $\Gamma_K$. Fix $n_0$ with $K_\infty/K_{n_0}$ totally ramified, and let $d$ be the constant of Tate's normalized traces for $K_\infty/K_{n_0}$. For $i \in \mathbb{Z}$, let $\hat K_\infty(i)$ be $\hat K_\infty$ with $\sigma \cdot x = \chi(\sigma)^i\sigma(x)$. Then:

1. for every $m \ge n_0$ with $v_K(\chi(\gamma_m) - 1) > d$,

    $$H^1_{\mathrm{cont}}(\Gamma_{K_m}, \hat K_\infty(i)) = \begin{cases} K_m & \text{if } i = 0, \\ 0 & \text{if } i \ne 0; \end{cases}$$

    for $i = 0$, through $c \mapsto c(\gamma_m)$ on $\operatorname{Hom}_{\mathrm{cont}}(\Gamma_{K_m}, K_m)$;
2. $H^1_{\mathrm{cont}}(\Gamma_K, \hat K_\infty(i)) = 0$ for $i \ne 0$, and $H^1_{\mathrm{cont}}(\Gamma_K, \hat K_\infty) = H^1_{\mathrm{cont}}(\Gamma_K, K) = \operatorname{Hom}_{\mathrm{cont}}(\Gamma_K, K) = K \cdot \log\chi$ is a one-dimensional $K$-vector space;
3. $H^n_{\mathrm{cont}}(\Gamma_K, \hat K_\infty(i)) = 0$ for all $i$ and all $n \ge 2$.

## Depends on

- [Tate's normalized traces on a totally ramified Z_p-extension](tate-normalized-traces.md), for $\hat K_\infty$, $K_m$, $\gamma_m$ and $d$
- [Cyclotomic character and Tate twists](../../../../cyclotomic-character/exists-cyclotomic-character-tate-twists.md), for the full character before restriction
- [Continuous cohomology](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/continuous-cohomology.md), for continuous cochain cohomology

## Proof depends on

- The trace decomposition in Proposition 1.104 on the totally ramified tail, with invertibility of the twisted generator difference on the trace kernel under the bound in clause 1.
- The infinite order of the image of the chosen generator and the nonvanishing of its cyclotomic logarithm.
- [Inflation–restriction in degree one for continuous cocycles](inflation-restriction-in-degree-one-for-continuous-cocycles.md), for the passage from $\Gamma_{K_m}$ to $\Gamma_K$ (clause 2), using the kernel of $\chi(\gamma_m)^i\gamma_m-1$ at the indicated deep layers: $K_m$ for $i=0$ and $0$ for $i\ne0$, and [Vanishing of cohomology on modules uniquely divisible by the primes dividing the order](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/vanishing-on-modules-uniquely-divisible-by-the-order.md), for the vanishing of the cohomology of the finite group $\operatorname{Gal}(K_m/K)$ in positive degrees on $\mathbb{Q}$-vector spaces
- [Two-term continuous cohomology and the completed cyclotomic tower](two-term-cohomology-of-the-completed-cyclotomic-tower.md), for the generator calculation in degree one and the vanishing in clause 3, with the same chosen factor throughout
- [Vanishing in degrees at least two of the continuous cohomology of the cyclotomic Z_p-quotient on the completed tower](continuous-cohomology-of-z-p-in-degrees-at-least-two.md), which states clause 3 on its own

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §4.2.1, pp. 93–94, for the cyclotomic factors; Proposition 4.46 with its proof, pp. 105–106. The proof covers the computation $H^1(\Gamma_{K_m}, \hat K_\infty(i)) = \hat K_\infty/(\chi^i(\gamma_m)\gamma_m - 1)$, the conditions "$m$ large enough such that $v_K(\chi(\gamma_m) - 1) > d$" and "$\#\operatorname{Gal}(K_m/K)$ is invertible", and $K = H^1(\Gamma_K, \hat K_\infty) = H^1(\Gamma_K, K) = \operatorname{Hom}(\Gamma_K, K) = K \cdot \log\chi$. For $n \ge 2$ it uses "the Hochschild-Serre spectral sequence", "noting that the cohomological dimension of $\Gamma_K$ is 1". Proof of Corollary 4.45, p. 105 (there is $n$ with $K_\infty/K_n$ totally ramified).
- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: proof of Theorem 14.3.4, p. 254 (continuous $1$-cocycles of $\operatorname{Gal}(K_\infty/K) \cong \mathbb{Z}_p$ through their value at $\gamma$, and $H^1(G_K, C_K) \cong H^1(\operatorname{Gal}(K_\infty/K), K) \oplus H^1(\operatorname{Gal}(K_\infty/K), X) \cong \operatorname{Hom}_{\mathrm{cont}}(\mathbb{Z}_p, K)$).
