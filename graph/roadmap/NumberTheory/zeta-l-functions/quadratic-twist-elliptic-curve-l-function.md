# Quadratic twist of an elliptic curve $L$-function

**Definition (Coates, §2, proof of Theorem 4, p. 65).** Let $E/\mathbb{Q}$ be an elliptic curve of conductor $N$ with Dirichlet series $L(E,s)=\sum_{n\ge 1}a_n n^{-s}$. Let $D$ be a negative fundamental discriminant prime to $N$, and let $\varepsilon_D$ be the primitive quadratic Dirichlet character attached to $D$. For $s\in\mathbb{C}$ with $\operatorname{Re}(s)>3/2$, the coefficientwise quadratic twist of the series is

$$
L(E,\varepsilon_D,s)=\sum_{n\ge 1}a_n\varepsilon_D(n)n^{-s}.
$$

Since $|\varepsilon_D(n)|\le 1$, absolute convergence on this half-plane follows by comparison with the untwisted series. Coates writes the coefficientwise series as $L(E^{(\varepsilon_D)},s)$; no identification with a Hasse–Weil $L$-series is needed for the definition.

## Depends on

- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for the conductor and the untwisted Dirichlet series
- [Fundamental imaginary quadratic discriminant](../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Quadratic Dirichlet character of a fundamental discriminant](../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/quadratic-dirichlet-character.md)

## Sources

- J. Coates, *The work of Gross and Zagier on Heegner points and the derivatives of $L$-series*, Séminaire Bourbaki, exp. 635 (1984/85), Astérisque 133–134 (1986), 57–72, <https://www.numdam.org/item/SB_1984-1985__27__57_0.pdf>, §2, p. 65, the coefficientwise definition of $L(E^{(\varepsilon)},s)$ in the proof of Theorem 4.
