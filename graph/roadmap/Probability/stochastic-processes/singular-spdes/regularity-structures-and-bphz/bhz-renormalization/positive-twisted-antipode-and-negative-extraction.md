# The positive twisted antipode and negative extraction

Use the extended Hopf quotients with the type split $L=L_-\sqcup L_+$ by negative and positive degree, and assume $R(t)=\{()\}$ for $t\in L_-$. Let $P_+$ be the linear projection on $\widehat{\mathcal T}_+^{\mathrm{ex}}$ retaining precisely the basis elements of strictly positive $|\cdot|_+$ degree. Write $X_i$ for the polynomial of multiindex one in coordinate $i$ supported at the root, $X^\ell$ for the corresponding monomial, and $\widehat M_+^{\mathrm{ex}}$ for the hatted positive tree product.

There is a unique algebra morphism $\widetilde A_+^{\mathrm{ex}}:\mathcal T_+^{\mathrm{ex}}\to\widehat{\mathcal T}_+^{\mathrm{ex}}$ with $\widetilde A_+^{\mathrm{ex}}X_i=-X_i$ and, on positive planted generators,

$$
\widetilde A_+^{\mathrm{ex}}J_k^t(\tau)=
-\sum_{\ell\in\mathbb N^d}\frac{(-X)^\ell}{\ell!}\,
 P_+\widehat M_+^{\mathrm{ex}}
 (\widehat J_{k+\ell}^t\otimes\widetilde A_+^{\mathrm{ex}})\Delta_+^{\mathrm{ex}}\tau.
$$

It intertwines the negative coactions as a map from $\mathcal T_+^{\mathrm{ex}}$ to $\mathcal T_-^{\mathrm{ex}}\otimes\widehat{\mathcal T}_+^{\mathrm{ex}}$:

$$
\Delta_-^{\mathrm{ex}}\widetilde A_+^{\mathrm{ex}}
=(\mathrm{id}\otimes\widetilde A_+^{\mathrm{ex}})\Delta_-^{\mathrm{ex}}.
$$

## Depends on

- [The positive and negative BHZ Hopf quotients](positive-and-negative-hopf-quotients.md)

## Proof depends on

- [The positive and negative BHZ Hopf quotients](positive-and-negative-hopf-quotients.md)
- [Cointeraction of the positive and negative BHZ coactions](cointeraction-of-bhz-coactions.md)

## Expansion

Establish (6.5) by edge-count induction. For the intertwining, use multiplicativity, the generator formulas for negative extraction on $X_i$ and $\widehat J_k^t$, and preservation of the right $|\cdot|_+$ degree, so that negative extraction commutes with $P_+$.

## Sources

- Y. Bruned, M. Hairer, and L. Zambotti, *Algebraic renormalisation of regularity structures*, Invent. Math. 215 (2019), 1039–1156, (6.1)–(6.2), Proposition 6.3 and (6.5), and Lemma 6.5, pp. 1125–1128, [published article](https://doi.org/10.1007/s00222-018-0841-x).
