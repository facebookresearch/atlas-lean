# The Petersson inner product on cusp forms on $\Gamma_1(N)$

**The Petersson inner product on cusp forms on $\Gamma_1(N)$**, for $N \ge 1$. For cusp forms
$f$, $g$ of weight $k$ on $\Gamma_1(N)$,

$$\langle f, g \rangle = \sum_{r \in \Gamma_1(N) \backslash \mathrm{SL}_2(\mathbb{Z})}
\int_{\mathcal{D}} (f \mid_k r)(z)\, \overline{(g \mid_k r)(z)}\, y^k \, \frac{dx\, dy}{y^2},$$

with $\mathcal{D}$ the standard fundamental domain `ModularGroup.fd` of $\mathrm{SL}_2(\mathbb{Z})$,
$z = x + iy$, the hyperbolic measure of Mathlib's `MeasureSpace ℍ`, and a representative $r$ of
each right coset. The integrand is `UpperHalfPlane.petersson k (g ∣[k] r) (f ∣[k] r)`, equal to
$f(rz) \overline{g(rz)} \operatorname{Im}(rz)^k$. The sum is the integral of $f \bar g y^k\, d\mu$
over a fundamental domain for $\Gamma_1(N)$ when $-I \in \Gamma_1(N)$, that is, for $N \le 2$; for
$N > 2$ the cosets of $r$ and $-r$ are distinct and give equal summands, so the sum is twice that
integral. The factor does not affect orthogonality.

The pairing on $\Gamma_0(N)$ is `CuspForm.petersson`; this one is for forms on $\Gamma_1(N)$.
