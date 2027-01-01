# The global Albanese–Albanese cochain is a 3-cocycle

Let $K$ be a number field with algebraic closure $\bar K$ and absolute Galois group $G_K$. Let $A$ be an abelian variety over $K$, let $A^\vee$ be its dual, and fix a Poincaré divisor $\mathcal P$ over $K$ on $A\times A^\vee$. For $B=A$ or $A^\vee$, let $Z_B$ be the group of finite integral sums of points of $B(\bar K)$ whose coefficients add to zero. Write $s_B:Z_B\to B(\bar K)$ for the map $\sum_i n_i[P_i]\mapsto\sum_i n_iP_i$, and put $Y_B=\ker s_B$.

Use $C^i(G,M)$ for continuous cochains of a profinite group $G$ with values in a discrete $G$-module $M$, and $d$ for their differential. Choose 1-cocycles $\alpha,\alpha'$ representing $a\in\text{Ш}(K,A)$ and $a'\in\text{Ш}(K,A^\vee)$, and choose 1-cochain lifts $\mathfrak a,\mathfrak a'$ through $s_A,s_{A^\vee}$. Assume that the product of any $G_K$-conjugate of a value of $\mathfrak a$ and any $G_K$-conjugate of a value of $\mathfrak a'$ has support disjoint from $\mathcal P_{\bar K}$. Write $\cup$ for the cochain cup products induced by $(y,z')\mapsto\mathcal P(y,z')$ on $Y_A\times Z_{A^\vee}$ and $(z,y')\mapsto{}^t\mathcal P(y',z)$ on $Z_A\times Y_{A^\vee}$, where ${}^t\mathcal P$ is the divisor obtained by exchanging the factors. With the law on $\bar K^\times$ written additively, the cochain

$$\eta=d\mathfrak a\cup\mathfrak a'-\mathfrak a\cup d\mathfrak a'\in C^3(G_K,\bar K^\times)$$

satisfies $d\eta=0$.

## Depends on

- [Abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md)
- [Dual abelian variety](../../../../AlgebraicGeometry/abelian-varieties/rigidity-line-bundles-and-duality/dual-abelian-variety.md)
- [The Weil pairing through a Poincaré divisor](../construction-of-the-cassels-tate-pairing/weil-pairing-through-a-poincare-divisor.md)
- [The Shafarevich–Tate and Selmer groups of an abelian variety](../selmer-and-shafarevich-tate-groups/selmer-and-shafarevich-tate-groups.md)
- [Cup products for profinite groups](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cup-products.md)

## Proof depends on

- [Lang's reciprocity law for divisors on a product](../construction-of-the-cassels-tate-pairing/lang-reciprocity-law.md)

## Sources

- B. Poonen and M. Stoll, The Cassels-Tate pairing on polarized abelian varieties, Ann. of Math. (2) 150 (1999), 1109–1149, doi:10.2307/121064: §3.2, pp. 1116–1117; §12.1, p. 1143; §12.3, proof of Proposition 34, p. 1147.
