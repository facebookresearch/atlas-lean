# Eigenvalues of a representation of a finite group are roots of unity

Let $H$ be a finite group of order $n$, let $R$ be an integral domain in which $X^n - 1$ has $n$ roots, counted with
multiplicity, and let $\rho \colon H \to \mathrm{GL}_2(R)$ be a homomorphism. Then for every $h \in H$ there are
$n$-th roots of unity $\alpha, \beta \in R$ with

$$\det(1 - \rho(h) T) = (1 - \alpha T)(1 - \beta T),$$

that is, $\operatorname{Tr} \rho(h) = \alpha + \beta$ and $\det \rho(h) = \alpha \beta$. In particular, for every natural
number $A \ge n$, the polynomial $\det(1 - \rho(h) T)$ lies in the finite set $Y_A$ of the polynomials
$(1 - \alpha T)(1 - \beta T)$ with $\alpha, \beta \in R$ roots of unity of order at most $A$ (the two orders need not be
equal).

Proof: $\rho(h)^n = 1$, so over an algebraic closure of the fraction field of $R$ every eigenvalue of $\rho(h)$ is a
root of $X^n - 1$; these roots all lie in $R$, so the characteristic polynomial of $\rho(h)$ splits over $R$ with roots
$n$-th roots of unity.

## Remarks

The source's claims beyond the statement above. Deligne and Serre choose a bound $A$ on the orders of the finite
groups $G_\ell$ (Lemma 8.4, p. 525), enlarge the coefficient field so that it contains the $m$-th roots of unity for
every $m \le A$, and let $Y$ be the set of polynomials $(1 - \alpha T)(1 - \beta T)$ with $\alpha$, $\beta$ roots of
unity of order at most $A$ (§8.5, p. 525). For a prime $p$ not dividing $N\ell$, the lifted Frobenius element has both
eigenvalues of order at most $A$, because the image of the lift has order at most $A$. Its polynomial
$\det(1 - F_{p,\rho} T)$ thus belongs to $Y$ (§8.6, p. 526).

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): Lemma 8.4 and §8.5, p. 525; §8.6, p. 526.
