# A cusp-normalized modular parametrization is a Gross–Zagier test vector

**Lemma (Cai–Shu–Tian, §1B, Example following Special case 2, p. 2534).** Let $E/\mathbb Q$ be an elliptic curve of conductor $N$ and $\varphi=\sum_{n\ge 1}a_nq^n$ its normalized weight-two newform of level $\Gamma_0(N)$. Let $K$ be an imaginary quadratic field of discriminant $D$ with ring of integers $\mathcal O_K$, and let $\chi$ be a primitive character of the ideal class group $\mathrm{Pic}(\mathcal O_c)$ of the order $\mathcal O_c=\mathbb Z+c\mathcal O_K$ of conductor $c\ge 1$. Assume $\gcd(c,N)=1$, no prime dividing $N$ is inert in $K$, and every prime $p$ with $p^2\mid N$ splits in $K$. For each prime $p\mid\gcd(N,|D|)$ assume $\chi([\mathfrak p_c])\ne a_p$, where $\mathfrak p_c$ is the contraction to $\mathcal O_c$ of the unique prime of $\mathcal O_K$ above $p$.

Under these hypotheses there exist $a,b\in\mathbb Z$ with $\gcd(N,a,b)=1$ and $a^2-4Nb=Dc^2$ (the Example on p. 2534). Choose such $a,b$ and take the resulting embedding $K\hookrightarrow M_2(\mathbb Q)$ from [The torus-fixed CM point on $X_0(N)$](torus-fixed-cm-point-on-x0-n.md).

Let $\mathbb A_f$ be the finite adeles of $\mathbb Q$. For each open compact subgroup $U\subset\mathrm{GL}_2(\mathbb A_f)$, write $X_U$ for the modular curve at level $U$ and $J_U$ for its Jacobian. The Hecke action on the tower gives the $\mathrm{GL}_2(\mathbb A_f)$-representation

$$\pi_E=\varinjlim_U\bigl(\mathrm{Hom}_{\mathbb Q}(J_U,E)\otimes_{\mathbb Z}\mathbb Q\bigr).$$

At each prime $p$, put $R_p=\{(r_{ij})\in M_2(\mathbb Z_p):r_{21}\in N\mathbb Z_p\}$. The curve $X_0(N)$ is $X_{U_0(N)}$ for $U_0(N)=\prod_p R_p^\times$.

Write $L$ for the field generated over $\mathbb Q$ by the values of $\chi$. Use the same symbol $\chi$ for the finite-order Hecke character on $K^\times\backslash\mathbb A_K^\times$ obtained by taking the finite idele class and applying $\chi$ via

$$\mathrm{Pic}(\mathcal O_c)\cong K^\times\backslash\widehat K^\times/\widehat{\mathcal O}_c^\times.$$

Here $\mathbb A_K^\times$ and $\widehat K^\times$ are the full and finite ideles of $K$, respectively, and $\widehat{\mathcal O}_c^\times=\prod_p(\mathcal O_c\otimes_{\mathbb Z}\mathbb Z_p)^\times$. Write $\chi_p$ for the local component on $(K\otimes_{\mathbb Q}\mathbb Q_p)^\times$.

Define $V(\pi_E,\chi)\subseteq\pi_E\otimes_{\mathbb Q}L$ to be the subspace of vectors fixed by $\prod_{p\nmid\gcd(N,|D|)}R_p^\times$ and on which every $t\in(K\otimes_{\mathbb Q}\mathbb Q_p)^\times$ at each $p\mid\gcd(N,|D|)$ acts by the scalar $\chi_p(t)^{-1}$. The product acts through its inclusion in $\mathrm{GL}_2(\mathbb A_f)$, with identity components at the omitted primes; each local torus acts through the chosen embedding into $\mathrm{GL}_2(\mathbb Q_p)$ and the inclusion at $p$. These are the two conditions of Definition 1.4 in this specialization.

Then any nonconstant modular parametrization $f:X_0(N)\to E$ sending the cusp $\infty$ to the origin of $E$, viewed via its induced homomorphism from the Jacobian of $X_0(N)$, belongs to $V(\pi_E,\chi)$.

## Depends on

- [Modular parametrization of an elliptic curve over $\mathbb Q$](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/modular-parametrization-of-an-elliptic-curve.md)
- [Galois group of a ring class field](../../algebraic-number-theory/adeles-class-field-theory/ring-class-fields/ring-class-field-galois-group.md), for the character under reciprocity
- [The torus-fixed CM point on $X_0(N)$](torus-fixed-cm-point-on-x0-n.md), for the embedding
- [Local correction sets in the ring class Gross–Zagier formula](ring-class-gross-zagier-local-correction-sets.md), for the primes at which the torus acts through $\chi_p^{-1}$

## Sources

- L. Cai, J. Shu and Y. Tian, *Explicit Gross–Zagier and Waldspurger formulae*, Algebra & Number Theory 8 (2014), no. 10, 2523–2572, [doi:10.2140/ant.2014.8.2523](https://doi.org/10.2140/ant.2014.8.2523): §1A, p. 2526 for the finite idele quotient of the order; §1B, p. 2529 for the representation on rational homomorphisms; Definition 1.4, p. 2531, for the two test-vector conditions; Special case 2 and its Example, pp. 2533–2534, for the embedding data, split modular-curve level, and membership of $f$.
