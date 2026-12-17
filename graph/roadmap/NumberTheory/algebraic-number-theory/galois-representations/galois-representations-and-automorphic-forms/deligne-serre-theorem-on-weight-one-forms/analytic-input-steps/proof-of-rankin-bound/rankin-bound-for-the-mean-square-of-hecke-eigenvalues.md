# Rankin's bound for the mean square of Hecke eigenvalues

Let $N \ge 1$, let $\varepsilon$ be a Dirichlet character mod $N$ and $k \ge 1$ an integer with
$\varepsilon(-1) = (-1)^k$, and let $f \ne 0$ be a cusp form of
[type $(k, \varepsilon)$ on $\Gamma_0(N)$](../../modular-forms-of-type-k-epsilon.md) that is an eigenvector of the Hecke
operators $T_p$, $p \nmid N$, with eigenvalues $a_p$. Then the series $\sum_{p \nmid N} |a_p|^2 p^{-s}$, over the primes
not dividing $N$, converges for every real $s > k$, and

$$\sum_{p \nmid N} |a_p|^2 p^{-s} \le \log\bigl(1/(s-k)\bigr) + O(1)$$

as the real number $s$ tends to $k$ from above.

Deligne and Serre first replace $f$ by a primitive form, in one sentence ("On se ramène aussitôt au cas où f est une
forme primitive"), and then write $N$ for its level. In detail: by the decomposition of §1.9 there are a divisor $M$ of
$N$ such that $\varepsilon$ can be defined mod $M$, that is, $\varepsilon(d) = \varepsilon_M(d \bmod M)$ for a Dirichlet
character $\varepsilon_M$ mod $M$, and a primitive cusp form $f_0 = \sum_{n \ge 1} b_n q^n$ of type
$(k, \varepsilon_M)$ on $\Gamma_0(M)$, with $b_1 = 1$, such that $b_p = a_p$ for every prime $p \nmid N$. The level $M$
may be a proper divisor of $N$; the formulas below are those of $f_0$ at its own level $M$, so that (1.7.2) has linear
factors only at the primes dividing $M$. For $p \nmid M$ choose $\varphi_p \in \mathrm{GL}_2(\mathbb{C})$ with
$\operatorname{Tr}(\varphi_p) = b_p$ and $\det(\varphi_p) = \varepsilon_M(p) p^{k-1}$, so that by (1.7.2)

$$\sum_{n \ge 1} b_n n^{-s} = \prod_{p \mid M} (1 - b_p p^{-s})^{-1} \prod_{p \nmid M} \det(1 - \varphi_p p^{-s})^{-1},$$

and compare

$$L(s) = \prod_{p \nmid M} \det(1 - \varphi_p \otimes \overline{\varphi}_p\, p^{-s})^{-1} = H(s)\, \zeta(2s - 2k + 2) \sum_{n \ge 1} |b_n|^2 n^{-s},
\qquad H(s) = \prod_{p \mid M} (1 - p^{-2s + 2k - 2})(1 - |b_p|^2 p^{-s}),$$

with the [Rankin–Selberg series](../proof-of-the-rankin-selberg-continuation/rankin-selberg-series-of-a-primitive-form.md) of $f_0$. Since $|b_p| < p^{k/2}$ for
$p \mid M$ (§1.8, for $f_0$ at level $M$), $H$ is holomorphic and nonzero on $\operatorname{Re}(s) \ge k$, so $L$ is
holomorphic there except for a simple pole at $s = k$, and nonzero for real $s > k$. The Dirichlet series
$g(s) = \sum_{m \ge 1} \sum_{p \nmid M} |\operatorname{Tr}(\varphi_p^m)|^2 p^{-ms}/m$ has nonnegative coefficients and
equals $\log L(s)$ for large real $s$; by Landau's lemma it converges for $\operatorname{Re}(s) > k$, and
$g(s) = \log(1/(s-k)) + O(1)$ as $s \to k$. Its terms with $m = 1$ give
$\sum_{p \nmid M} |b_p|^2 p^{-s} \le \log(1/(s-k)) + O(1)$. The series of the statement is this one without the terms
of the finitely many primes that divide $N$ but not $M$, which are nonnegative and bounded for real $s$ near $k$; so
it converges for real $s > k$ and satisfies the same bound.

Remark: the bound also holds by an argument that does not pass to a primitive form.
Write $f = \sum_{n \ge 1} c_n q^n$. Not all $c_n$ vanish, so by the recurrence (1.6.1) some $m$ whose prime factors all
divide $N$ has $c_m \ne 0$; then $c_{mn} = c_m \Lambda(n)$ for $n$ prime to $N$, with $\Lambda$ multiplicative,
$\Lambda(p) = a_p$ and $\sum_r \Lambda(p^r) X^r = (1 - a_p X + \varepsilon(p) p^{k-1} X^2)^{-1}$ for $p \nmid N$. The
pole of the Rankin–Selberg series of $f$ itself (the
[common-character remark of Rankin's convolution theorem](../proof-of-the-rankin-selberg-continuation/rankin-selberg-convolution-continuation.md),
applied with $g = f$) bounds $\sum_n |c_n|^2 n^{-s}$ by $C/(s-k)$ for real $s \in (k, k+1]$,
hence also $\sum_{(n, N) = 1} |\Lambda(n)|^2 n^{-s} \le |c_m|^{-2} m^{s} \sum_n |c_n|^2 n^{-s}$. This last series is
the product over $p \nmid N$ of the local sums $S_p = \sum_r |\Lambda(p^r)|^2 p^{-rs}$. For $p \nmid N$ let
$\lambda_p + \mu_p = a_p$ and $\lambda_p \mu_p = \varepsilon(p) p^{k-1}$, and let $\varphi_p \in \mathrm{GL}_2(\mathbb{C})$ have
eigenvalues $\lambda_p, \mu_p$, so that $\operatorname{Tr}(\varphi_p) = a_p$ and $\det(\varphi_p) = \varepsilon(p) p^{k-1}$. The local identity of
Rankin's Euler product
gives $S_p = (1 - p^{2k-2-2s}) \det(1 - \varphi_p \otimes \overline{\varphi}_p\, p^{-s})^{-1}$, and the convergence
of $S_p$ forces $|\lambda_p|^2 p^{-s} < 1$ and $|\mu_p|^2 p^{-s} < 1$: as a power series in $X = p^{-s}$, $S_p$ has nonnegative
coefficients, its radius of convergence is $1/\max(|\lambda_p|^2, |\mu_p|^2)$, a pole of the right side that the numerator
$1 - p^{2k-2} X^2$ does not cancel, and such a series does not converge at a pole on its circle of convergence. So
$\log \det(1 - \varphi_p \otimes \overline{\varphi}_p\, p^{-s})^{-1} = \sum_{m \ge 1} |\operatorname{Tr}(\varphi_p^m)|^2
p^{-ms}/m \ge |a_p|^2 p^{-s}$, and summing over $p \nmid N$ gives
$\sum_{p \nmid N} |a_p|^2 p^{-s} \le \log(1/(s-k)) + O(1)$. The argument needs neither the values of $b_p$ at
$p \mid M$ nor Landau's lemma.

## Depends on

- [Modular forms of type (k, ε) on Γ₀(N)](../../modular-forms-of-type-k-epsilon.md), for cusp forms of type $(k, \varepsilon)$ and the operators $T_p$

## Proof depends on

- [A Hecke eigenform of type (k, ε) has the eigenvalues of a primitive form](eigenforms-have-the-eigenvalues-of-a-primitive-form.md), for the divisor $M$ of $N$, the character $\varepsilon_M$ and the primitive form $f_0$ of level $M$ with $b_p = a_p$ for $p \nmid N$ (§1.9)
- [Hecke relations and Euler product of a primitive form](euler-product-of-a-primitive-form.md), applied to $f_0$ at level $M$, for the Euler product (1.7.2)
- [Absolute values of the eigenvalues of a primitive form at the primes dividing the level](eigenvalues-of-a-primitive-form-at-primes-dividing-the-level.md), applied to $f_0$ at level $M$, for $|b_p| < p^{k/2}$ when $p \mid M$ (§1.8)
- [Rankin's Euler product for the squared coefficients of a primitive form](rankin-euler-product-identity.md), applied to $f_0$ at level $M$, for the identity $L(s) = H(s)\, \zeta(2s - 2k + 2) \sum |b_n|^2 n^{-s}$ on $\operatorname{Re}(s) > k$
- [Rankin–Selberg series of a primitive form](../proof-of-the-rankin-selberg-continuation/rankin-selberg-series-of-a-primitive-form.md), applied to $f_0$ at level $M$, for the continuation of $\zeta(2s-2k+2)\sum |b_n|^2 n^{-s}$ to $\operatorname{Re}(s) > k - 1$, holomorphic there except for a simple pole at $s = k$
- [Landau's theorem on Dirichlet series with non-negative coefficients](../../../../../../zeta-l-functions/dirichlet-l-functions/analytic-continuation-of-dirichlet-series/landau-theorem-dirichlet-series.md), for the convergence of $g(s)$ on $\operatorname{Re}(s) > k$ (Landau's lemma, [21], p. 112, as cited by Deligne–Serre)

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): Proposition 5.1 and (5.1.1), p. 518 ("Soit f une forme
  modulaire parabolique de type (k, ε) sur Γ₀(N), non identiquement nulle. On suppose que f est fonction propre des
  $T_p$, $p \nmid N$, avec pour valeurs propres $a_p$"), and Démonstration 5.2, pp. 518–519; §1.5, p. 509, for forms of
  type $(k, \varepsilon)$; (1.6.1), p. 509, for $T_p$; §1.7 and (1.7.2), p. 509; §1.8, pp. 509–510; §1.9, p. 510, for
  the decomposition into primitive forms of levels $N_i$ dividing $N$.
- J.-P. Serre, *Cours d'arithmétique*, Presses Universitaires de France, Paris (1970), p. 112, for Landau's lemma, as
  cited in Deligne–Serre (1974), p. 519; not read.
