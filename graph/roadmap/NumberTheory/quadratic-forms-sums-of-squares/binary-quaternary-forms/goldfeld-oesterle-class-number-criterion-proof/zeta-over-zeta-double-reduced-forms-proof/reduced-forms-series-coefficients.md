# The coefficients of the reduced-forms series

Let $D < -4$ be a [fundamental discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md), let $Q = Q_D^{\mathrm{réd}}$, $a(q)$ and the coefficients $b_n$ of

$$B(s) = \sum_{q \in Q} \Bigl(a(q)^{-s} + \sum_{(m, k) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1},\ \gcd(m, k) = 1} q(m, k)^{-s}\Bigr)$$

be as in [the small coefficients of the reduced-forms series](../reduced-forms-series-small-coefficient-sum.md), and let $\nu_D = |\mu| \star \chi_D$
([values and Euler product of $|\mu| \star \chi_D$](../../../../zeta-l-functions/dedekind-zeta-functions/abs-moebius-mul-kronecker-sym-values-has.md)). Then $b_n = \nu_D(n)$ for every $n \ge 1$.

The argument. The primitive pairs $(x, y)$ with $y \ne 0$ come in pairs $\pm (x, y)$ with exactly one member having $y \ge 1$, and those with
$y = 0$ are $(\pm 1, 0)$, of value $a(q)$; so $b_n$ is half the number $R(n)$ of pairs $(q, (x, y))$ with $q \in Q$, $(x, y) \in \mathbb{Z}^2$,
$\gcd(x, y) = 1$ and $q(x, y) = n$. Let $N(n) = \#\{\beta \in \mathbb{Z}/2n\mathbb{Z} : \beta^2 \equiv D \pmod{4n}\}$, the condition on $\beta$
depending only on $\beta$ modulo $2n$. Two counts give $R(n) = 2N(n)$ and $N(n) = \nu_D(n)$, hence $b_n = \nu_D(n)$.

1. Dirichlet's count of the representations by a system of representative forms: $R(n) = 2N(n)$. No source cited here states this count.
   Let $\Phi$ be the set of integral forms $(n, \beta, \gamma)$ with $\beta^2 - 4n\gamma = D$ and $0 \le \beta < 2n$; $(n, \beta, \gamma) \mapsto \beta$
   is a bijection from $\Phi$ onto the set counted by $N(n)$, since $\gamma = (\beta^2 - D)/4n$. Given $q \in Q$ and a primitive $(x, y)$ with
   $q(x, y) = n$, complete $(x, y)$ to a matrix $\begin{pmatrix} x & u \\ y & v \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$; it transforms $q$ into a
   form $(n, \beta', \gamma')$ of discriminant $D$, and changing $(u, v)$ to $(u + tx, v + ty)$ changes $\beta'$ by $2nt$, so exactly one completion
   gives an element of $\Phi$. Conversely each element of $\Phi$ is properly equivalent to exactly one reduced form $q$
   ([each class contains exactly one reduced form](../../binary-quadratic-forms/exists-unique-gauss-reduced-properly-equ.md)), and the first column of
   a matrix in $\mathrm{SL}_2(\mathbb{Z})$ taking $q$ to it is a primitive representation of $n$ by $q$; two such matrices differ by a proper
   automorph of $q$, and for $D < -4$ the proper automorphs of a positive definite form of discriminant $D$ are $\pm 1$ (the solutions of
   $t^2 - Du^2 = 4$ are $(\pm 2, 0)$). So each element of $\Phi$ arises from exactly two pairs $(q, (x, y))$, namely $(x, y)$ and $(-x, -y)$.
2. The count of square roots of $D$: $N(n) = \nu_D(n)$, where $\nu_D$ is multiplicative with $\nu_D(p^k) = \chi_D(p)^{k - 1}(1 + \chi_D(p))$ and
   $\chi_D(m) = \left(\frac{D}{m}\right)$ is the [Kronecker symbol](../../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md).
   No source cited here states this count. Since $\beta^2 \equiv D \pmod 4$ fixes $\beta$ modulo $2$ (as $\beta \equiv D$), $N(n)$ is the number of
   $\beta$ modulo $2n$ with $\beta \equiv D \pmod 2$ and $\beta^2 \equiv D \pmod{4n}$, and the Chinese remainder theorem makes $N$ multiplicative.
   For an odd prime $p \nmid D$, the congruence $\beta^2 \equiv D \pmod{p^k}$ has $1 + \chi_D(p)$ solutions modulo $p^k$ (Hensel's lemma lifts each
   root modulo $p$ uniquely). For an odd prime $p \mid D$, $p^2 \nmid D$ as $D$ is fundamental, so there is one solution modulo $p$ and none modulo
   $p^k$ for $k \ge 2$, matching $\nu_D(p) = 1$ and $\nu_D(p^k) = 0$. For $p = 2$: if $D \equiv 1 \pmod 4$, the solutions of
   $\beta^2 \equiv D \pmod{2^{k + 2}}$ with $\beta$ odd, counted modulo $2^{k + 1}$, are $2$ or $0$ as $D \equiv 1$ or $5 \pmod 8$, that is
   $1 + \chi_D(2)$ (and $\chi_D(2)^{k - 1}(1 + \chi_D(2))$ is then $2$ or $0$); if $4 \mid D$, then $D/4 \equiv 2, 3 \pmod 4$ and
   $\beta = 2\beta'$ with $\beta'^2 \equiv D/4 \pmod{2^k}$, which has one solution modulo $2^k$ for $k = 1$ and none for $k \ge 2$, matching
   $\chi_D(2) = 0$.

## Depends on

- [Small coefficients of the reduced-forms series and the class number](../reduced-forms-series-small-coefficient-sum.md), for $Q$, $a(q)$ and $b_n$
- [Values and Euler product of $|\mu| \star \chi_D$](../../../../zeta-l-functions/dedekind-zeta-functions/abs-moebius-mul-kronecker-sym-values-has.md), for $\nu_D$

## Proof depends on

- [Each class of positive definite binary forms contains exactly one reduced form](../../binary-quadratic-forms/exists-unique-gauss-reduced-properly-equ.md), for the reduced form of each element of $\Phi$
- [Kronecker symbol](../../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md), for $\chi_D$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, (1.3.2) (p. 312), whose right-hand side is $B(s)$ and whose left-hand side has the coefficients $\nu_n$, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
