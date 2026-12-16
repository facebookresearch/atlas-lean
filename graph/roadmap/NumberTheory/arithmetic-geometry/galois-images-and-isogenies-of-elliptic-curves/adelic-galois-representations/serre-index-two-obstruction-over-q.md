# Serre's index-two obstruction for adelic Galois images over Q

For every elliptic curve $E$ over $\mathbb{Q}$, the adelic Galois representation $\rho_{E,\infty} \colon G_{\mathbb{Q}} \to \mathrm{GL}_2(\widehat{\mathbb{Z}})$ is never surjective: its image has index at least $2$ in $\mathrm{GL}_2(\widehat{\mathbb{Z}})$, either at level $2$ (when $\Delta_E$ is a rational square) or via an entanglement between the $2$-division field and cyclotomic fields.

**Theorem (Serre, 1972, §5.5; Jones, 2010, §5 — Index-two obstruction).** Let $E$ be an elliptic curve over $\mathbb{Q}$ with discriminant $\Delta_E \in \mathbb{Q}^\times$. Then the image of the adelic Galois representation $\rho_{E, \infty} \colon G_{\mathbb{Q}} \to \mathrm{GL}_2(\widehat{\mathbb{Z}})$ satisfies

$$
\bigl[\mathrm{GL}_2(\widehat{\mathbb{Z}}) : \rho_{E, \infty}(G_{\mathbb{Q}})\bigr] \ge 2.
$$

Specifically, let $\varepsilon \colon \mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z}) \cong S_3 \to \{\pm 1\}$ be the signature character, let $\chi_{\Delta_E} \colon G_{\mathbb{Q}} \to \{\pm 1\}$ be the quadratic character cutting out $\mathbb{Q}(\sqrt{\Delta_E})$, and let $M = \operatorname{cond}(\chi_{\Delta_E}) \ge 1$ be the conductor of $\mathbb{Q}(\sqrt{\Delta_E}) \subseteq \mathbb{Q}(\mu_M)$ (Kronecker–Weber). Then $\varepsilon \circ \bar{\rho}_{E, 2} = \chi_{\Delta_E}$ factors through $\chi_{\mathrm{cyc}, M} = \det \circ \bar{\rho}_{E, M}$, so $\rho_{E,\infty}(G_{\mathbb{Q}})$ lies inside a proper index-$2$ subgroup of $\mathrm{GL}_2(\widehat{\mathbb{Z}})$ (unless $\Delta_E \in (\mathbb{Q}^\times)^2$, in which case $\bar{\rho}_{E, 2}$ already has index $\ge 2$ in $\mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z})$). Curves achieving the minimum index $2$ are called **Serre curves** (for instance, Serre's curve $y^2 + y = x^3 - x$ of conductor $37$ and discriminant $\Delta = 37$; Serre 1972, §5.5.6).

## Proof sketch

On a Weierstrass model $y^2 = f(x)$ of $E/\mathbb{Q}$ with monic cubic $f(x)$ of discriminant $\operatorname{disc}(f) = \Delta_E / 16$, the $2$-torsion field $\mathbb{Q}(E[2])$ is the splitting field of $f(x)$, and $\operatorname{Gal}(\mathbb{Q}(E[2])/\mathbb{Q}) \hookrightarrow S_3 \cong \mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z})$ acts via the sign character $\varepsilon(\bar{\rho}_{E,2}(\sigma)) = \sigma(\sqrt{\Delta_E})/\sqrt{\Delta_E} = \chi_{\Delta_E}(\sigma)$. If $\Delta_E$ is a rational square, $\operatorname{im}(\bar{\rho}_{E,2}) \subseteq A_3$ has index $\ge 2$ in $\mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z})$. Otherwise $\mathbb{Q}(\sqrt{\Delta_E})$ is a nontrivial quadratic extension of $\mathbb{Q}$, hence contained in $\mathbb{Q}(\mu_M)$ for $M = |D_{\mathbb{Q}(\sqrt{\Delta_E})}|$ by Kronecker–Weber; therefore $\chi_{\Delta_E} = \psi \circ \chi_{\mathrm{cyc}, M} = \psi \circ \det \circ \bar{\rho}_{E, M}$ for the associated quadratic Dirichlet character $\psi \colon (\mathbb{Z}/M\mathbb{Z})^\times \to \{\pm 1\}$. Thus every $g \in \rho_{E,\infty}(G_{\mathbb{Q}})$ satisfies $\varepsilon(g \bmod 2) = \psi(\det(g \bmod M))$, cutting out an index-$2$ subgroup of $\mathrm{GL}_2(\widehat{\mathbb{Z}})$.

## Depends on

- [Weil pairing and cyclotomic determinant of the Galois representation](weil-pairing-and-cyclotomic-determinant.md)

## Proof depends on

- [Weil pairing and cyclotomic determinant of the Galois representation](weil-pairing-and-cyclotomic-determinant.md)

## Sources

- Jean-Pierre Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*, Inventiones Mathematicae 15 (1972), no. 4, 259–331, §5.5 (discussion around Proposition 22), <https://doi.org/10.1007/BF01405086>.
- Nathan Jones, *Almost all elliptic curves are Serre curves*, Transactions of the American Mathematical Society 362 (2010), no. 3, 1547–1570, §3 and §5, <https://doi.org/10.1090/S0002-9947-09-04804-1>.
