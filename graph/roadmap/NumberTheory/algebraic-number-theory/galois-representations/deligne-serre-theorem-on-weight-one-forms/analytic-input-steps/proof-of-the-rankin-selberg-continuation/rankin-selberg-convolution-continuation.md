# Rankin's theorem on the convolution of two cusp forms on Γ₀(N)

Let $N \ge 1$, let $k \ge 2$ be an even integer, and let $f = \sum_{n \ge 1} a_n q^n$ and $g = \sum_{n \ge 1} b_n q^n$ be cusp
forms of [type $(k, \varepsilon)$ on $\Gamma_0(N)$](../../modular-forms-of-type-k-epsilon.md) for the trivial character
$\varepsilon = 1$ mod $N$. Let
$\zeta_N(s) = \prod_{p \nmid N} (1 - p^{-s})^{-1}$, and let

$$\langle f, g \rangle = \int_D f(z)\, \overline{g(z)}\, y^k\, \frac{dx\, dy}{y^2}, \qquad z = x + iy,$$

with $D$ the [fundamental set](../../../../../modular-forms-q-series/modular-forms/cusps-fundamental-domains-and-indices/fundamental-domains-for-subgroups-of-the-modular/gamma-fundamental-set.md) of $\Gamma_0(N)$, the union of the translates $q^{-1}\mathcal{D}$ of the
standard fundamental domain $\mathcal{D}$ of $\mathrm{SL}_2(\mathbb{Z})$ over a set of representatives $q$ of
$\mathrm{SL}_2(\mathbb{Z})/\Gamma_0(N)$. This integral is the [Petersson pairing of cusp forms for Γ₀(N)](../../../../../modular-forms-q-series/modular-forms/petersson-inner-product-and-l-functions/petersson-inner-product/petersson.md)
of $g$ and $f$, in that order: that pairing puts the complex conjugate on its first argument, and it is not divided by the
volume. Then the function

$$L_{f,g}(s) = \zeta_N(2s) \sum_{n \ge 1} a_n \overline{b_n}\, n^{-(s+k-1)},$$

holomorphic for $\operatorname{Re}(s) > 1$, extends to a meromorphic function on $\mathbb{C}$ that is holomorphic except for at
most a simple pole at $s = 1$, where its residue is

$$\frac{2\pi^2 (4\pi)^{k-1} \varphi(N)}{N^2\, (k-1)!}\, \langle f, g \rangle,$$

with $\varphi$ Euler's function; so $L_{f,g}$ is entire exactly when $\langle f, g \rangle = 0$. More precisely, with $\mu$ the
Möbius function and $\Lambda(w, s) = \pi^{-s} \Gamma(s) Z(w, s)$ the completed Epstein zeta function,

$$\left(\frac{2\pi}{\sqrt{N}}\right)^{-2s} \Gamma(s)\, \Gamma(s + k - 1)\, L_{f,g}(s) = \frac{(4\pi)^{k-1}}{2} \sum_{d \mid N} \mu(d)\, d^{-s} \int_D f(z)\, \overline{g(z)}\, y^k\, \Lambda(Nz/d, s)\, \frac{dx\, dy}{y^2},$$

where each integral is a meromorphic function of $s$ whose only possible poles are simple poles at $s = 1$ and $s = 0$,
with residues $\langle f, g \rangle$ and $-\langle f, g \rangle$.

This is Rankin's theorem as Ogg states it (Theorem 3, from his formula (4′)), for $f$ and $g$ in his space $\mathscr{S}(N)$ of
cusp forms of even weight $k$ for $\Gamma_0(N)$ and in terms of his absolute Petersson product $(f, g)$, a positive multiple of
$\langle f, g \rangle$ (§1, pp. 298–299), and as Li recalls it for two forms in $C_1(M, 1)$ (§4).

*Proof sketch* (the route of the proof, not part of the statement). The displayed identity comes from
multiplying the [unfolding identity](rankin-unfolding-identity.md) by
$2\pi^{-s}\Gamma(s)\zeta_N(2s)$ and substituting the expression of $\zeta_N(2s) E_N(z, s)$
[through Epstein zeta functions](eisenstein-series-of-gamma0-via-epstein-zeta.md), with its
[continuation](continuation-of-the-eisenstein-series-of-gamma0.md). The residues of $\Lambda(w, s)$, $1$ at
$s = 1$ and $-1$ at $s = 0$, do not depend on $w$, which gives the residues of the integrals and, with
$\sum_{d \mid N} \mu(d)/d = \varphi(N)/N$, the residue of $L_{f,g}$ at $s = 1$. Since $1/(\Gamma(s)\Gamma(s+k-1))$ is entire and
vanishes at $s = 0$, $L_{f,g}$ has no other pole. For $g = f \ne 0$, $\langle f, f \rangle > 0$, so the pole is there and its
residue is positive. Each integral converges absolutely for $s \ne 0, 1$ and is a meromorphic function of $s$ with only the
poles stated,
because $\Lambda(w, s) - \frac{1}{s - 1} + \frac{1}{s}$ is bounded by a polynomial in $\operatorname{Im}(w)$ on
$\operatorname{Im}(w) \ge \sqrt{3}/2$, uniformly for $s$ in compact subsets of $\mathbb{C}$ (from the theta integral that
continues $\Lambda$), $\Lambda(\gamma w, s) = \Lambda(w, s)$ for $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ (Ogg, p. 304), which
together control $\Lambda(Nz/d, s)$ near each cusp of $\Gamma_0(N)$, and $f(z) \overline{g(z)} y^k$ decays exponentially at
every cusp of $\Gamma_0(N)$. The continuation alone does not bound $L_{f,g}$ in vertical strips: that needs bounds for the
$\Lambda(Nz/d, s)$ polynomial in $\operatorname{Im}(z)$ and in $|\operatorname{Im}(s)|$, with constants uniform over a Siegel
domain of $\Gamma_0(N)$, for $\operatorname{Re}(s)$ in compact intervals away from $0$ and $1$, either by
Phragmén–Lindelöf from the functional equation of $\Lambda$, or from the Fourier expansions of the Eisenstein series at the
cusps of $\Gamma_0(N)$, whose nonconstant terms are $K$-Bessel functions.

*Remark (a common character).* For cusp forms $f$ and $g$ of type $(k, \varepsilon)$ on $\Gamma_0(N)$ with one Dirichlet
character $\varepsilon$ mod $N$, $\varepsilon(-1) = (-1)^k$, and any $k \ge 1$, the function $f(z) \overline{g(z)} y^k$ is still
invariant under $\Gamma_0(N)$, since $|\varepsilon(d)| = 1$; the unfolding identity extends to them, as the remark on its page
explains, and the argument above then gives the same continuation, residue and identity. Ogg and Li do not state this case. For
$g = f$ a primitive form, Deligne and Serre quote from Rankin the continuation of $\zeta(2s - 2k + 2) \sum_n |a_n|^2 n^{-s}$, with
$s = k$ as its only pole (Démonstration 5.2).

## Depends on

- [Modular forms of type (k, ε) on Γ₀(N)](../../modular-forms-of-type-k-epsilon.md), for cusp forms of type $(k, \varepsilon)$
- [Cusp form](../../../../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for the cusp forms of weight $k$ on $\Gamma_1(N)$
- [Congruence subgroup $\Gamma_0(N)$](../../../../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md)
- [Congruence subgroup $\Gamma_1(N)$](../../../../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma1.md)
- [Fundamental sets for subgroups of the modular group](../../../../../modular-forms-q-series/modular-forms/cusps-fundamental-domains-and-indices/fundamental-domains-for-subgroups-of-the-modular/gamma-fundamental-set.md), for $D$
- [Petersson pairing of cusp forms for Γ₀(N)](../../../../../modular-forms-q-series/modular-forms/petersson-inner-product-and-l-functions/petersson-inner-product/petersson.md), for $\langle f, g \rangle$, the pairing of $g$ and $f$ there
- [Functional equation of the Epstein zeta function of a binary form](../../../../../modular-forms-q-series/modular-forms/epstein-zeta-kronecker-limit-formulas-eta-function/epstein-zeta-binary-functional-equation.md), for $Z(w, s)$ and $\Lambda(w, s)$
- [Möbius function](../../../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md), for $\mu$ in the identity
- [Euler's totient function](../../../../../arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md), for $\varphi(N)$ in the residue

## Proof depends on

- [Rankin's unfolding identity on Γ₀(N)](rankin-unfolding-identity.md), for the integral of $f \overline{g} y^k E_N(z, s)$ on $\operatorname{Re}(s) > 1$
- [Continuation of the Eisenstein series of Γ₀(N) at the cusp ∞](continuation-of-the-eisenstein-series-of-gamma0.md), for $2\pi^{-s}\Gamma(s)\zeta_N(2s)E_N(z, s)$ in terms of the $\Lambda(Nz/d, s)$
- [Functional equation of the Epstein zeta function of a binary form](../../../../../modular-forms-q-series/modular-forms/epstein-zeta-kronecker-limit-formulas-eta-function/epstein-zeta-binary-functional-equation.md), for the poles of $\Lambda(w, s)$ at $s = 1$ and $s = 0$, of residues $1$ and $-1$

## Sources

- A. P. Ogg, *On a convolution of L-series*, Invent. Math. 7 (1969), 297–312: §2, p. 303 (formulas (3) and (4)) and
  p. 304 (the function $I(\tau, s)$, its poles and its invariance under $\Gamma$, formula (4′), and Theorem 3 (Rankin));
  §1, p. 298, for the even weight $k$, and p. 299, for the space $\mathscr{S}(N)$ of cusp forms for $\Gamma_0(N)$ and the
  absolute Petersson inner product.
- W.-C. W. Li, *Newforms and functional equations*, Math. Ann. 212 (1975), 285–315: §4, pp. 312–313, for two forms in
  $C_1(M, 1)$.
- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): Démonstration 5.2, pp. 518–519, which quotes from Rankin [18],
  citing also Li [12], Miyake [13] and Ogg [15], the continuation for the squared coefficients of a primitive form of type
  $(k, \varepsilon)$.
