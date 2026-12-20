# Class number formula for positive definite binary quadratic forms

Let $D < 0$ be a fundamental discriminant and let $f \ge 1$ be an integer. Then

$$h(f^2 D) = \frac{h(D)\, f}{e} \prod_{p \mid f} \left(1 - \left(\frac{D}{p}\right) \frac{1}{p}\right),$$

where $h$ is the Gauss class number, the product runs over the primes $p$ dividing $f$,
$\left(\frac{D}{p}\right)$ is the Kronecker symbol, and $e = 1$ if $f = 1$ or $D < -4$, $e = 2$ if
$D = -4$ and $f \ge 2$, and $e = 3$ if $D = -3$ and $f \ge 2$.

Here $e$ is the index $[\mathcal{O}_K^\times : \mathcal{O}^\times]$ of the unit group of the order
$\mathcal{O}$ of conductor $f$ in that of the ring of integers $\mathcal{O}_K$ of
$K = \mathbb{Q}(\sqrt{D})$: the units of $\mathcal{O}$ are $\pm 1$ when $f \ge 2$, and
$\mathcal{O}_K^\times$ has $6$, $4$ or $2$ elements as $D = -3$, $D = -4$ or $D < -4$. The Gauss class
number $h(f^2 D)$ counts one reduced form in each proper equivalence class of primitive positive
definite forms of discriminant $f^2 D$, and these classes correspond to the proper ideal classes of
$\mathcal{O}$, so $h(f^2 D)$ is the class number of $\mathcal{O}$, as in the source.

## Depends on

- [Gauss class number of a discriminant](kronecker-s-class-number-sums/gauss-class-number.md)
- [Fundamental imaginary quadratic discriminant](../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Kronecker symbol](../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md)
- [Prime number](../../../primes-primality/prime-number.md)

## Proof depends on

- [Cox's Theorem 7.24 for imaginary quadratic orders, with the unit index evaluated](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-orders-over-the-integers/nat-card-class-group-order-of-conductor-2.md), for $h(\mathcal{O})\, e = h(\mathcal{O}_K)\, f \prod_{p \mid f} (1 - \chi(p)/p)$ with $\chi(p)$ the splitting sign of $p$ in $K$, for some $e \in \{1, 2, 3\}$ with $e = 1$ if $f = 1$ and $2e = \#\mathcal{O}_K^\times$ if $f \ge 2$
- [The class number of the order $\mathbb{Z} + f\mathcal{O}_K$ is the Gauss class number $h(f^2D)$](../form-classes-and-proper-ideal-classes/nat-card-class-group-order-of-conductor.md), for $h(\mathcal{O}) = h(f^2 D)$
- [The class number of an imaginary quadratic field is the Gauss class number $h(D)$](../form-classes-and-proper-ideal-classes/nat-card-class-group-integral-closure-eq.md), for $h(\mathcal{O}_K) = h(D)$
- [A fundamental discriminant that is a square in a quadratic field is its discriminant](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-orders-over-the-integers/discr-eq-of-sq-eq-fundamental.md), for $\operatorname{disc} K = D$
- [The ring of integers in terms of the discriminant](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-orders-over-the-integers/mem-integral-closure-iff-of-sq-eq-discr.md), for $\mathcal{O}_K = \mathbb{Z} + \mathbb{Z}\, \frac{D + \delta}{2}$ with $\delta^2 = D$, which the two pages above assume
- [Decomposition of rational primes in a quadratic field](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md), for $p$ splitting, being inert or ramifying in $K$ as $\left(\frac{D}{p}\right) = 1$, $-1$ or $0$
- [Sign $1$ means $p$ splits](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-orders-over-the-integers/quadratic-splitting-sign-eq-one-iff.md), with the two pages below, for $\chi(p) = \left(\frac{D}{p}\right)$
- [Sign $-1$ means $p$ is inert](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-orders-over-the-integers/quadratic-splitting-sign-eq-neg-one-iff.md)
- [Sign $0$ means $p$ ramifies](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-orders-over-the-integers/quadratic-splitting-sign-eq-zero-iff.md)
- [Unit groups of imaginary quadratic fields](../../../algebraic-number-theory/quadratic-fields/schatunowsky-type-theorems/imag-quadratic-units-is-cyclic-card.md), for the $6$, $4$ or $2$ units of $\mathcal{O}_K$ as $D = -3$, $D = -4$ or $D < -4$, which give $e$

## Sources

- David A. Cox, *Primes of the form* $x^2 + ny^2$*: Fermat, class field theory, and complex multiplication*, 3rd ed., AMS Chelsea Publishing, Providence, RI, 2022, Theorem 7.24.
- Guy Fowler, *Some uniform effective results on André–Oort for sums of powers in* $\mathbb{C}^n$, Math. Proc. Cambridge Philos. Soc. 180 (2026), 607–641, [proof of Proposition 2.7, p. 615–616](https://doi.org/10.1017/S0305004125101825), which applies it in this form.
