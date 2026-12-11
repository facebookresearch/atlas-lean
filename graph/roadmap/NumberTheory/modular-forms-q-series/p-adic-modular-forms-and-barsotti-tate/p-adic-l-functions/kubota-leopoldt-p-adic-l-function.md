# Kubota–Leopoldt p-adic L-function

For every prime $p$ and every even primitive Dirichlet character $\chi$, there exists a unique continuous (in fact Iwasawa-analytic) $p$-adic $L$-function $L_p(s, \chi)$ on $\mathbb{Z}_p$ (meromorphic with a simple pole at $s = 1$ when $\chi = 1$) interpolating $(1 - (\chi\omega^{-k})(p) p^{k-1}) L(1 - k, \chi\omega^{-k})$ at all integers $k \ge 1$.

**Theorem (Kubota–Leopoldt, 1964; Iwasawa, 1969).** Let $p$ be a prime, set $q = p$ if $p$ is odd and $q = 4$ if $p = 2$, and let $\omega \colon (\mathbb{Z}/q\mathbb{Z})^\times \to \mu_{\varphi(q)}(\mathbb{Z}_p^\times)$ be the Teichmüller character (satisfying $\omega(a) \equiv a \pmod{q}$). Let $\chi$ be a primitive Dirichlet character (valued in $\overline{\mathbb{Q}}_p^\times$) of conductor $f_\chi$. Then there exists a unique $p$-adic meromorphic function $L_p(s, \chi)$ on $\mathbb{Z}_p$ (and in fact on the disk $\{s \in \mathbb{C}_p : |s|_p < q p^{-1/(p-1)}\}$) that is:

1. (**Analyticity and pole**) identically $0$ when $\chi$ is odd; analytic on all of $\mathbb{Z}_p$ when $\chi \ne 1$ is even; and analytic on $\mathbb{Z}_p \setminus \{1\}$ with a simple pole at $s = 1$ of residue $1 - 1/p$ when $\chi = 1$ (the trivial character);
2. (**Interpolation of negative integer special values**) for every integer $k \ge 1$,

$$
L_p(1 - k,\, \chi) = -\Bigl(1 - (\chi\omega^{-k})(p)\,p^{k - 1}\Bigr)\,\frac{B_{k,\, \chi\omega^{-k}}}{k} = \Bigl(1 - (\chi\omega^{-k})(p)\,p^{k - 1}\Bigr)\,L(1 - k,\, \chi\omega^{-k}),
$$

where $\chi\omega^{-k}$ denotes the primitive character associated to $\chi\omega^{-k}$ and $B_{k, \psi}$ is the $k$-th generalized Bernoulli number of $\psi$;

3. (**Iwasawa power series representation**) For a topological generator $u$ of $1 + q\mathbb{Z}_p$, there exists a unique power series $f_\chi(T) \in \mathbb{Z}_p[\chi][[T]]$ (when $\chi$ is of the first kind, i.e. $p q \nmid f_\chi$) such that

$$
L_p(s, \chi) = \frac{f_\chi(u^{1 - s} - 1)}{H_\chi(u^{1 - s} - 1)},
$$

where $H_\chi(T) = 1$ if $\chi \ne 1$ and $H_1(T) = T$ if $\chi = 1$ (so $H_1(u^{1-s} - 1) = u^{1-s} - 1$ has a simple zero at $s = 1$; equivalently, under Washington's Theorem 7.10 variable $T' = u^s - 1$, $L_p(s, 1) = g_1(u^s - 1)/(1 - u/(1 + u^s - 1))$).

## Proof sketch

Via Mazur's $p$-adic Mellin transform on $\mathbb{Z}_p^\times$ (generalized to $\mathbb{Z}_p^\times \times \mathbb{Z}/f_0\mathbb{Z}$ for tame conductor $f_0$ prime to $p$), define for $c \in \mathbb{Z}_{> 1}$ with $\gcd(c, p f_0) = 1$ the regularized Mellin transform $(1 - \chi(c)\langle c \rangle^{1-s}) L_p(s, \chi) = -\int_{\mathbb{Z}_p^\times} \chi\omega^{-1}(x)\,\langle x \rangle^{-s}\,d\mu_{1,c}(x)$, where $\langle x \rangle = x / \omega(x) \in 1 + q\mathbb{Z}_p$. Evaluating at $s = 1 - k$ ($k \ge 1$) yields $\chi\omega^{-k}(x)\,x^{k-1}$ in the integrand, reproducing the exact Euler-modified generalized Bernoulli value by the moment formula of $\mu_{1, c}$. The Amice transform of the projected measure on $1 + q\mathbb{Z}_p \cong \mathbb{Z}_p$ gives the Iwasawa power series $f_\chi(T)$, and uniqueness follows from density of $\{1 - k : k \ge 1\}$ in $\mathbb{Z}_p$.

## Depends on

- [Kummer's congruence](../../../special-numbers/bernoulli-numbers/kummer-congruence.md)
- [p-adic measures, the Amice transform, and the Mazur Bernoulli measure](mazur-measure-and-amice-transform.md)

## Proof depends on

- [Kummer's congruence](../../../special-numbers/bernoulli-numbers/kummer-congruence.md)
- [p-adic measures, the Amice transform, and the Mazur Bernoulli measure](mazur-measure-and-amice-transform.md)

## Sources

- Tomio Kubota and Heinrich-Wolfgang Leopoldt, *Eine $p$-adische Theorie der Zetawerte. Teil I: Einführung der $p$-adischen Dirichletschen $L$-Funktionen*, Journal für die reine und angewandte Mathematik 214/215 (1964), 328–339, <https://doi.org/10.1515/crll.1964.214-215.328>.
- Kenkichi Iwasawa, *On $p$-adic $L$-functions*, Annals of Mathematics (2) 89 (1969), no. 1, 198–205, <https://doi.org/10.2307/1970817>.
- Lawrence C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics 83, Springer, 1997, Chapter 5 (§5.2, Theorem 5.11) and Chapter 7 (§7.2, Theorem 7.10), <https://doi.org/10.1007/978-1-4612-1934-7>.
