# Eigenvalues of a representation of a finite group are roots of unity

Let $H$ be a finite group of order $n$, let $R$ be an integral domain in which $X^n - 1$ has $n$ roots, counted with
multiplicity, and let $\rho \colon H \to \mathrm{GL}_2(R)$ be a homomorphism. Then for every $h \in H$ there are
$n$-th roots of unity $\alpha, \beta \in R$ with

$$\det(1 - \rho(h) T) = (1 - \alpha T)(1 - \beta T),$$

that is, $\operatorname{Tr} \rho(h) = \alpha + \beta$ and $\det \rho(h) = \alpha \beta$. In particular, if $R$ contains
the $m$-th roots of unity for every $m \le A$ and $n \le A$, the polynomials $\det(1 - \rho(h) T)$ lie in the finite set
$Y$ of the $(1 - \alpha T)(1 - \beta T)$ with $\alpha$, $\beta$ roots of unity of order at most $A$.

Proof: $\rho(h)^n = 1$, so over an algebraic closure of the fraction field of $R$ every eigenvalue of $\rho(h)$ is a
root of $X^n - 1$; these roots all lie in $R$, so the characteristic polynomial of $\rho(h)$ splits over $R$ with roots
$n$-th roots of unity.

This is the step of §8.6 of Deligne–Serre that places $\det(1 - F_{\rho,p} T)$ in $Y$.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §8.6, p. 526 ("les valeurs propres de l'élément de
  Frobenius $F_{p,\rho}$ sont des racines de l'unité d'ordre ≤ A (puisque l'image de ρ est isomorphe à $G_l$, donc
  d'ordre ≤ A); d'où det (1 − $F_{p,\rho}$ T) ∈ Y").
