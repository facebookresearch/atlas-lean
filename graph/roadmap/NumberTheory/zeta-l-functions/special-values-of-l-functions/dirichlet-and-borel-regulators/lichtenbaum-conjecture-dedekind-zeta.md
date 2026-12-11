# Lichtenbaum's conjecture for Dedekind zeta functions

Lichtenbaum's conjecture refines Borel's rationality theorem by predicting the exact $\ell$-adic valuation of the rational quotient $\zeta_K^*(1 - n)/R_n^{\mathrm{Be}}(K)$ at every odd prime $\ell$ as the ratio of orders of finite étale cohomology (or algebraic $K$-) groups of $\mathcal{O}_K$.

**Conjecture (Lichtenbaum, 1973; cohomological formulation).** Let $K$ be a number field and let $n \ge 2$ be an integer. Let $R_n^{\mathrm{Be}}(K) = 2^{-d_n} R_n^{\mathrm{Bo}}(K) > 0$ be the Beilinson-normalized Borel regulator on $K_{2n-1}(\mathcal{O}_K)$, so that by Borel's theorem the quotient

$$
q_n(K) := \frac{\zeta_K^*(1 - n)}{R_n^{\mathrm{Be}}(K)} \in \mathbb{Q}^\times
$$

is a nonzero rational number. Then for every odd prime $\ell$, the $\ell$-adic absolute value of $q_n(K)$ satisfies

$$
\bigl|q_n(K)\bigr|_\ell^{-1} = \frac{\left|H^2_{\mathrm{\acute{e}t}}(\mathcal{O}_K[1/\ell],\, \mathbb{Z}_\ell(n))\right|}{\left|H^1_{\mathrm{\acute{e}t}}(\mathcal{O}_K[1/\ell],\, \mathbb{Z}_\ell(n))_{\mathrm{tors}}\right|}.
$$

In particular, when $K$ is totally real and $n \ge 2$ is even ($d_n = 0$, $R_n^{\mathrm{Be}}(K) = 1$, and $\zeta_K(1 - n) \in \mathbb{Q}^\times$), the conjecture predicts up to powers of $2$:

$$
\bigl|\zeta_K(1 - n)\bigr| \sim_{2^{\mathbb{Z}}} \frac{\left|K_{2n-2}(\mathcal{O}_K)\right|}{\left|K_{2n-1}(\mathcal{O}_K)_{\mathrm{tors}}\right|}.
$$

The denominators are nonzero because $H^1_{\mathrm{\acute{e}t}}(\mathcal{O}_K[1/\ell], \mathbb{Z}_\ell(n))_{\mathrm{tors}}$ and $K_{2n-1}(\mathcal{O}_K)_{\mathrm{tors}}$ are finite abelian groups.

## Expansion

This is a frontier conjecture whose odd-primary part for abelian number fields follows from the Mazur–Wiles/Wiles Iwasawa main conjecture together with the Voevodsky–Rost Bloch–Kato conjecture in motivic cohomology (establishing the Quillen–Lichtenbaum comparison between algebraic $K$-theory and étale cohomology). A complete expansion requires:

- the Quillen–Lichtenbaum spectral sequence relating $K_*(\mathcal{O}_K) \otimes \mathbb{Z}_\ell$ to $H^*_{\mathrm{\acute{e}t}}(\mathcal{O}_K[1/\ell], \mathbb{Z}_\ell(n))$;
- the comparison between Borel's regulator and the Beilinson/Chern regulator (Burgos Gil 2002);
- the Iwasawa main conjecture for totally real fields (Wiles 1990) and its consequence for odd-primary Lichtenbaum identities;
- the $2$-primary Euler characteristic refinement for arbitrary number fields $K$.

## Depends on

- [Borel's theorem on special values of Dedekind zeta functions](borel-theorem-on-dedekind-zeta-values.md)
- [Borel regulator map and higher regulators](borel-regulator-map.md)

## Proof depends on

- [Borel's theorem on special values of Dedekind zeta functions](borel-theorem-on-dedekind-zeta-values.md)

## Sources

- Stephen Lichtenbaum, *Values of zeta-functions, étale cohomology, and algebraic $K$-theory*, in *Algebraic $K$-Theory II*, Lecture Notes in Mathematics 342, Springer, 1973, 489–501, <https://doi.org/10.1007/BFb0073737>.
- Andrew Wiles, *The Iwasawa conjecture for totally real fields*, Annals of Mathematics (2) 131 (1990), no. 3, 493–540, <https://doi.org/10.2307/1971468>.
- José Ignacio Burgos Gil, *The Regulators of Beilinson and Borel*, CRM Monograph Series 15, American Mathematical Society, 2002, Chapter 9, <https://doi.org/10.1090/crmm/015>.
