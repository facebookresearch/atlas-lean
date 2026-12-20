# The operator $T_q$ (Shimura's $T_q$ in weight 2 for $q$ prime to the level)

Let $N \geq 1$,
$\Gamma$ a subgroup of $\mathrm{SL}_2(\mathbb{Z})$ containing $\Gamma_1(N)$ (for a group of level
$N$, $\Gamma_1(N) \subseteq \Gamma \subseteq \Gamma_0(N)$), and $q \geq 1$. On cusp forms of
weight $k$ for (the image in $\mathrm{GL}_2(\mathbb{R})$ of) $\Gamma$,

$$T_q = \sum_{\Gamma \beta \Gamma} [\Gamma \beta \Gamma]_k,$$

the sum over the distinct double cosets $\Gamma \beta \Gamma$ of integral matrices $\beta$ with
$\det \beta = q$ and $\beta \equiv \begin{pmatrix} 1 & 0 \\ 0 & q \end{pmatrix} \pmod N$, which are
finitely many (`CongruenceSubgroup.finite_setOf_doubleCoset_heckeT`); each term is the double coset
operator of a representative, and does not depend on it (`heckeTq_apply_eq_sum`). When
$\Gamma \subseteq \Gamma_0(N)$, $\gcd(q, N) = 1$ and $k = 2$, this is Shimura's $T_q$; outside
that range these double cosets need not be the indices of Shimura's sum.

## Sources

- G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc. Japan 25 (1973), 523–544, §1, p. 525 ("$T_q = \sum_\beta [\Gamma \beta \Gamma]_2$, where the sum is extended over all distinct $\Gamma \beta \Gamma$ with $\det(\beta) = q$, $\beta \equiv \begin{pmatrix} 1 & 0 \\ 0 & q \end{pmatrix} \pmod N$").
