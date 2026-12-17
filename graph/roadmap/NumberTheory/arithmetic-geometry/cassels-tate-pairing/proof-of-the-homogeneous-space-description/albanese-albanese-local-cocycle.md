# The local Albanese–Albanese cochain is a 2-cocycle

Use the notation and hypotheses of the [global cocycle construction](albanese-albanese-global-cocycle.md), and let $\epsilon\in C^2(G_K,\bar K^\times)$ satisfy $d\epsilon=\eta$. Let $v$ be a place of $K$, let $K_v$ be its completion, and choose an algebraic closure $\overline{K_v}$ and an embedding $\bar K\hookrightarrow\overline{K_v}$ over $K$. Put $G_v=\operatorname{Gal}(\overline{K_v}/K_v)$ and denote cochain restriction, with base change of the coefficients, by a subscript $v$. Use the same cycle groups, summation maps, and evaluation cup products over $K_v$.

Since $a$ is locally trivial at $v$, choose $\beta_v\in A(\overline{K_v})$ with $d\beta_v=\alpha_v$, and let $b_v$ be a degree-zero cycle mapping to $\beta_v$. Assume that the product of any $G_v$-conjugate of $b_v$ and any $G_v$-conjugate of a value of $\mathfrak a'_v$ has support disjoint from $\mathcal P_{\overline{K_v}}$. With the law on $\overline{K_v}^{\times}$ written additively, the cochain

$$\gamma_v=(\mathfrak a_v-db_v)\cup\mathfrak a'_v-b_v\cup d\mathfrak a'_v-\epsilon_v\in C^2(G_v,\overline{K_v}^{\times})$$

satisfies $d\gamma_v=0$.

## Depends on

- [The global Albanese–Albanese cochain is a 3-cocycle](albanese-albanese-global-cocycle.md)
- [The Shafarevich–Tate and Selmer groups of an abelian variety](../selmer-and-shafarevich-tate-groups/selmer-and-shafarevich-tate-groups.md)
- [Cup products for profinite groups](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cup-products.md)

## Proof depends on

- [Lang's reciprocity law for divisors on a product](../construction-of-the-cassels-tate-pairing/lang-reciprocity-law.md)

## Sources

- B. Poonen and M. Stoll, The Cassels-Tate pairing on polarized abelian varieties, Ann. of Math. (2) 150 (1999), 1109–1149, doi:10.2307/121064: §3.2, p. 1117; §12, p. 1142; §12.1, p. 1143; §12.3, proof of Proposition 34, p. 1147.
