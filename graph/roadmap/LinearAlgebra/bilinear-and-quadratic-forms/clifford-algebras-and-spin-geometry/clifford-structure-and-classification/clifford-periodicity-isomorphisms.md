# Real and complex Clifford algebra periodicity isomorphisms

Hyperbolic-plane splitting yields $C\ell(p + 1, q + 1) \cong M_2(C\ell(p, q))$ and reduces any signature $(p, q)$ to $(p - q, 0)$ or $(0, q - p)$, while the two sign-swapping shift isomorphisms together with $\mathbb{H} \otimes_{\mathbb{R}} \mathbb{H} \cong M_4(\mathbb{R})$ yield real mod-8 and complex mod-2 periodicity.

For integers $p, q \ge 0$, let $C\ell(p, q) = C\ell(\mathbb{R}^{p, q}, Q_{p, q})$ denote the real Clifford algebra of $Q_{p, q}(x) = \sum_{i=1}^p x_i^2 - \sum_{j=1}^q x_{p+j}^2$ under $v^2 = Q_{p,q}(v)$, and let $\mathbb{C}\ell_n = C\ell(\mathbb{C}^n, \sum_{i=1}^n z_i^2) \cong C\ell(p, q) \otimes_{\mathbb{R}} \mathbb{C}$ ($n = p + q$). Choice of orthogonal bases yields the following associative algebra isomorphisms:

1. **Hyperbolic shift:** For all $p, q \ge 0$,

$$
C\ell(p + 1, q + 1) \cong C\ell(p, q) \otimes_{\mathbb{R}} C\ell(1, 1) \cong C\ell(p, q) \otimes_{\mathbb{R}} M_2(\mathbb{R}) \cong M_2\bigl(C\ell(p, q)\bigr).
$$

2. **Signature-swapping shifts:** For all $p, q \ge 0$,

$$
C\ell(p + 2, q) \cong C\ell(q, p) \otimes_{\mathbb{R}} C\ell(2, 0) \cong M_2\bigl(C\ell(q, p)\bigr),
$$

$$
C\ell(p, q + 2) \cong C\ell(q, p) \otimes_{\mathbb{R}} C\ell(0, 2) \cong C\ell(q, p) \otimes_{\mathbb{R}} \mathbb{H}.
$$

3. **Real mod-8 periodicity:** Combining the signature-swapping shifts with $\mathbb{H} \otimes_{\mathbb{R}} \mathbb{H} \cong M_4(\mathbb{R})$ gives, for all $p, q \ge 0$,

$$
C\ell(p + 8, q) \cong C\ell(p, q + 8) \cong C\ell(p, q) \otimes_{\mathbb{R}} M_{16}(\mathbb{R}) \cong M_{16}\bigl(C\ell(p, q)\bigr).
$$

4. **Complex mod-2 periodicity:** For every $n \ge 0$, $\mathbb{C}\ell_{n+2} \cong \mathbb{C}\ell_n \otimes_{\mathbb{C}} M_2(\mathbb{C}) \cong M_2(\mathbb{C}\ell_n)$.

## Depends on

- [Multivector grade projection in a Clifford algebra](multivector-grade-projection.md)

## Proof depends on

- [Multivector grade projection in a Clifford algebra](multivector-grade-projection.md)
- [Volume element and center of a nondegenerate Clifford algebra](clifford-volume-element-and-center.md)

## Sources

- M. F. Atiyah, R. Bott, and A. Shapiro, [*Clifford modules*](https://doi.org/10.1016/0040-9383(64)90003-5), Topology 3, Suppl. 1 (1964), 3–38, Part I.
- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. I (pp. 7–76; with $C\ell_{r,s}^{\mathrm{LM}} = C\ell(s, r)$).
- P. Lounesto, [*Clifford Algebras and Spinors*](https://doi.org/10.1017/CBO9780511526022), 2nd ed., Cambridge University Press, 2001, Ch. 16 (pp. 205–218).
- I. R. Porteous, [*Clifford Algebras and the Classical Groups*](https://doi.org/10.1017/CBO9780511470912), Cambridge University Press, 1995, Ch. 15 (pp. 123–139).
