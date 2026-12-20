# The generating function of the products h_r(α, β) h_r(γ, δ)

Let $\alpha, \beta, \gamma, \delta$ be elements of a commutative ring and, for $r \ge 0$,

$$h_r(\alpha, \beta) = \sum_{i + j = r} \alpha^i \beta^j,$$

the complete homogeneous symmetric polynomial of degree $r$ in two variables, evaluated at $\alpha$ and $\beta$. Then, as
formal power series in $X$,

$$\Bigl(\sum_{r \ge 0} h_r(\alpha, \beta)\, h_r(\gamma, \delta)\, X^r\Bigr) (1 - \alpha\gamma X)(1 - \alpha\delta X)(1 - \beta\gamma X)(1 - \beta\delta X)
= 1 - \alpha\beta\gamma\delta X^2.$$

Since the four factors on the left have constant term $1$, they are units of the ring of formal power series, and this is
the identity

$$\sum_{r \ge 0} h_r(\alpha, \beta)\, h_r(\gamma, \delta)\, X^r = \frac{1 - \alpha\beta\gamma\delta X^2}{(1 - \alpha\gamma X)(1 - \alpha\delta X)(1 - \beta\gamma X)(1 - \beta\delta X)},$$

with the four factors of the denominator taken with multiplicity, also when two of the products $\alpha\gamma$, $\alpha\delta$,
$\beta\gamma$, $\beta\delta$ coincide.

Proof. The sequence $u_r = h_r(\alpha, \beta)$ satisfies $u_{r+1} = \beta u_r + \alpha^{r+1}$, hence the recurrence
$u_{r+2} = (\alpha + \beta) u_{r+1} - \alpha\beta u_r$, and likewise $v_r = h_r(\gamma, \delta)$ with $\gamma, \delta$. Writing
$u_{r+2}, u_{r+3}, u_{r+4}$ and $v_{r+2}, v_{r+3}, v_{r+4}$ in terms of $u_r, u_{r+1}, v_r, v_{r+1}$ shows that $w_r = u_r v_r$
satisfies

$$w_{r+4} - e_1 w_{r+3} + e_2 w_{r+2} - e_3 w_{r+1} + e_4 w_r = 0,$$

where $1 - e_1 X + e_2 X^2 - e_3 X^3 + e_4 X^4 = (1 - \alpha\gamma X)(1 - \alpha\delta X)(1 - \beta\gamma X)(1 - \beta\delta X)$. So the
coefficients of $X^r$, $r \ge 4$, on the left vanish, and those of $X^0, \dots, X^3$ are $1$, $0$, $-\alpha\beta\gamma\delta$ and
$0$, by direct computation from $h_0 = 1$, $h_1 = \alpha + \beta$, $h_2 = \alpha^2 + \alpha\beta + \beta^2$ and
$h_3 = \alpha^3 + \alpha^2\beta + \alpha\beta^2 + \beta^3$.

This is the identity of formal power series that the proof of
[Rankin's Euler product](rankin-euler-product-identity.md) applies with $\alpha, \beta = \lambda_p, \mu_p$ and
$\gamma, \delta = \overline{\lambda}_p, \overline{\mu}_p$.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): Démonstration 5.2, p. 518. For $p \nmid N$, the Euler
  factor at $p$ of the product $L(s)$ defined there is the inverse of
  $(1 - \lambda_p\overline{\lambda}_p p^{-s})(1 - \lambda_p\overline{\mu}_p p^{-s})(1 - \mu_p\overline{\lambda}_p p^{-s})(1 - \mu_p\overline{\mu}_p p^{-s})$,
  and the expression of $L(s)$ through $\sum |a_n|^2 n^{-s}$ is stated there, with references for its proof, using
  $\lambda_p\overline{\lambda}_p\mu_p\overline{\mu}_p = p^{2k-2}$.
- A. P. Ogg, *On a convolution of L-series*, Invent. Math. 7 (1969), 297–312: Proposition, p. 305, as the proof of
  Rankin's Euler product records it, in Ogg's normalization, with its proof by cross-multiplication left to the reader;
  not read here.
- P. Garrett, *Basic Rankin–Selberg*, lecture notes, July 9, 2010,
  [pdf](https://www-users.cse.umn.edu/~garrett/m/v/basic_rankin_selberg.pdf): proof of Corollary [0.0.2], pp. 3–4. For the
  numbers $\alpha, \beta$ and $\gamma, \delta$ attached at a prime $p$ to two normalized Hecke eigenforms for
  $\mathrm{SL}_2(\mathbb{Z})$, with $\alpha \ne \beta$, $\gamma \ne \delta$ and $X = p^{-s}$, it sums four geometric series and obtains
  $\sum_{\ell \ge 0} X^\ell \cdot \frac{\alpha^{\ell+1} - \beta^{\ell+1}}{\alpha - \beta} \cdot \frac{\gamma^{\ell+1} - \delta^{\ell+1}}{\gamma - \delta}
  = \frac{1 - \alpha\beta\gamma\delta X^2}{(1 - \alpha\gamma X)(1 - \alpha\delta X)(1 - \beta\gamma X)(1 - \beta\delta X)}$, where
  $(\alpha^{\ell+1} - \beta^{\ell+1})/(\alpha - \beta) = h_\ell(\alpha, \beta)$. Its computation is algebraic and holds for all
  complex $\alpha \ne \beta$, $\gamma \ne \delta$. The identity of this page follows for arbitrary elements of a commutative ring:
  the coefficient of each $X^r$ in the difference of its two sides is a polynomial over $\mathbb{Z}$ in
  $\alpha, \beta, \gamma, \delta$ that vanishes at all complex $\alpha \ne \beta$, $\gamma \ne \delta$, hence is zero.
