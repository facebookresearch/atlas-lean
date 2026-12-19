# Explicit Gross–Zagier formula for ring class characters

Let $E$ be an elliptic curve over $\mathbb{Q}$ of conductor $N$, let $\varphi = \sum_{n \ge 1} a_n q^n$ be the newform of weight $2$ and level $\Gamma_0(N)$ attached to $E$, normalized by $a_1 = 1$, and let $f \colon X_0(N) \to E$ be a [modular parametrization](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/modular-parametrization-of-an-elliptic-curve.md) that sends the cusp $\infty$ to the origin $O$, of degree $\deg f$. Let $K$ be an imaginary quadratic field of discriminant $D$, let $c \ge 1$ be an integer, let $\mathcal{O}_c = \mathbb{Z} + c\,\mathcal{O}_K$ be the order of conductor $c$ in $K$, with Picard group $\mathrm{Pic}(\mathcal{O}_c)$ and [ring class field](../../algebraic-number-theory/adeles-class-field-theory/ring-class-fields/ring-class-field.md) $H_c$, and let $\chi$ be a primitive character of $\mathrm{Pic}(\mathcal{O}_c)$, which is a character of $\mathrm{Gal}(H_c/K)$ through the [Galois group of the ring class field](../../algebraic-number-theory/adeles-class-field-theory/ring-class-fields/ring-class-field-galois-group.md). Assume:

1. $(c, N) = 1$, no prime divisor $p$ of $N$ is inert in $K$, and every prime $p$ with $p^2 \mid N$ splits in $K$;
2. for every prime $p$ dividing both $N$ and $D$, $\chi([\mathfrak{p}]) \ne a_p$, where $\mathfrak{p}$ is the prime of $\mathcal{O}_K$ above $p$ and $[\mathfrak{p}]$ is its class in $\mathrm{Pic}(\mathcal{O}_c)$.

Under these conditions there is a proper ideal $\mathfrak{N}$ of $\mathcal{O}_c$ with $\mathcal{O}_c/\mathfrak{N} \cong \mathbb{Z}/N\mathbb{Z}$. For a proper ideal $\mathfrak{a}$ of $\mathcal{O}_c$, let $P_{\mathfrak{a}} \in X_0(N)$ be the point given by the cyclic $N$-isogeny $\mathbb{C}/\mathfrak{a} \to \mathbb{C}/\mathfrak{a}\mathfrak{N}^{-1}$, as on the page on [complex points of $X_0(N)$](complex-points-of-x0-n-as-cyclic-isogenies.md); it is defined over $H_c$ and depends only on the class of $\mathfrak{a}$ in $\mathrm{Pic}(\mathcal{O}_c)$. Put

$$P_\chi(f) = \sum_{[\mathfrak{a}] \in \mathrm{Pic}(\mathcal{O}_c)} f(P_{\mathfrak{a}}) \otimes \chi([\mathfrak{a}]) \in E(H_c) \otimes_{\mathbb{Z}} \mathbb{C}.$$

Let $L(s, E, \chi)$ be the Rankin $L$-series of $\varphi$ and of the theta series attached to $\chi$, without the Euler factor at infinity; the sign of its functional equation is $-1$. Then

$$L'(1, E, \chi) = 2^{-\mu(N, D)} \cdot \frac{8\pi^2 \, (\varphi, \varphi)_{\Gamma_0(N)}}{u^2 \sqrt{\lvert D c^2 \rvert}} \cdot \frac{\hat h_K\bigl(P_\chi(f)\bigr)}{\deg f},$$

where $\mu(N, D)$ is the number of prime factors of $\gcd(N, D)$, $u = [\mathcal{O}_c^\times : \mathbb{Z}^\times]$ is half the number of roots of unity in $\mathcal{O}_c$,

$$(\varphi, \varphi)_{\Gamma_0(N)} = \iint_{\Gamma_0(N) \backslash \mathfrak{H}} \lvert \varphi(z) \rvert^2 \, dx \, dy, \qquad z = x + iy,$$

and $\hat h_K\bigl(P_\chi(f)\bigr) = \langle P_\chi(f), P_{\chi^{-1}}(f) \rangle_K$, where
$P_{\chi^{-1}}(f) = \sum_{[\mathfrak{a}] \in \mathrm{Pic}(\mathcal{O}_c)} f(P_{\mathfrak{a}}) \otimes \chi^{-1}([\mathfrak{a}])$ and $\langle \cdot, \cdot \rangle_K$ is the height pairing of the [Néron–Tate height](../../../AlgebraicGeometry/abelian-varieties/abelian-arithmetic-heights/neron-tate-height.md) of $E$ over $K$, extended $\mathbb{C}$-bilinearly to $E(H_c) \otimes_{\mathbb{Z}} \mathbb{C}$. Heights are taken over $K$, as on the [Gross–Zagier formula](../gross-zagier-formula.md) page.

## Expansion


The specialization of Theorem 1.5 (p. 2532) through Special case 2 and its Example (pp. 2533–2534) uses the local correction sets, the explicit torus-fixed CM point, and the cusp-normalized test vector. To complete the specialization, identify the adelic Heegner cycles with the ideal-class sums and track the height over $K$, the degree pairing, and the Petersson normalization. The proof of Theorem 1.5 itself remains to be expanded through §2D (p. 2553), Proposition 2.5, and Lemmas 3.13 and 3.14.

## Depends on

- [Modular parametrization of an elliptic curve over $\mathbb{Q}$](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/modular-parametrization-of-an-elliptic-curve.md), for $\varphi$, $X_0(N)$ and $f$
- [Complex points of $X_0(N)$ as cyclic $N$-isogenies](complex-points-of-x0-n-as-cyclic-isogenies.md), for the points $P_{\mathfrak{a}}$
- [Ring class field](../../algebraic-number-theory/adeles-class-field-theory/ring-class-fields/ring-class-field.md), for $H_c$
- [Galois group of a ring class field](../../algebraic-number-theory/adeles-class-field-theory/ring-class-fields/ring-class-field-galois-group.md), for $\mathrm{Pic}(\mathcal{O}_c) \cong \mathrm{Gal}(H_c/K)$
- [The Néron–Tate height of an abelian variety over a number field](../../../AlgebraicGeometry/abelian-varieties/abelian-arithmetic-heights/neron-tate-height.md), for $\hat h_K$
- [Gross–Zagier formula for the Heegner point](../gross-zagier-formula.md)

## Proof depends on

Its proof is that of the source below, as the Expansion describes.
- [Local correction sets in the ring class Gross–Zagier formula](ring-class-gross-zagier-local-correction-sets.md)
- [The torus-fixed CM point on $X_0(N)$](torus-fixed-cm-point-on-x0-n.md)
- [A cusp-normalized modular parametrization is a Gross–Zagier test vector](modular-parametrization-as-gross-zagier-test-vector.md)

## Sources

- L. Cai, J. Shu and Y. Tian, *Explicit Gross–Zagier and Waldspurger formulae*, Algebra & Number Theory 8 (2014), no. 10, 2523–2572, [doi:10.2140/ant.2014.8.2523](https://doi.org/10.2140/ant.2014.8.2523): Theorem 1.1 and the notation before it, pp. 2524–2525; the Néron–Tate height pairing over $K$, p. 2531; Theorem 1.5, p. 2532; its Special case 2 and the Example after it, pp. 2533–2534; heights over $K$, p. 2551.
