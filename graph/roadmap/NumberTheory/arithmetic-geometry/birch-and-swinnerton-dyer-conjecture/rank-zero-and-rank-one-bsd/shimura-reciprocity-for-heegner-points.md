# Shimura reciprocity law for Heegner points on X_0(N)

For an imaginary quadratic order $\mathcal{O}_c$ of conductor $c$ coprime to $N$ under the Heegner hypothesis, every Heegner point $x_c(\mathfrak{a}) \in X_0(N)(\mathbb{C})$ is rational over the ring class field $H_c$, and the Artin map acts by ideal-class translation on $\operatorname{Pic}(\mathcal{O}_c)$.

Let $K$ be an imaginary quadratic field, let $N \ge 1$ be an integer whose prime factors all split in $K$, and let $c \ge 1$ be an integer with $\gcd(c, N) = 1$. Let $\mathcal{O}_c = \mathbb{Z} + c\mathcal{O}_K$ be the order of conductor $c$, let $\mathfrak{n}_c$ be an invertible $\mathcal{O}_c$-ideal with $\mathcal{O}_c/\mathfrak{n}_c \cong \mathbb{Z}/N\mathbb{Z}$, and let $H_c$ be the ring class field of $K$ of conductor $c$ with Artin map $\operatorname{rec}_c$ identifying $\operatorname{Pic}(\mathcal{O}_c)$ with $\operatorname{Gal}(H_c/K)$. For each invertible $\mathcal{O}_c$-ideal $\mathfrak{a}$, denote by $x_c(\mathfrak{a}) \in X_0(N)(\mathbb{C})$ the cyclic $N$-isogeny from $\mathbb{C}/\mathfrak{a}$ to $\mathbb{C}/\mathfrak{a}\mathfrak{n}_c^{-1}$. Then:

1. $x_c(\mathfrak{a}) \in X_0(N)(H_c)$;
2. for every invertible $\mathcal{O}_c$-ideal class $[\mathfrak{b}] \in \operatorname{Pic}(\mathcal{O}_c)$,

$$
\operatorname{rec}_c([\mathfrak{b}]) \cdot x_c(\mathfrak{a}) = x_c(\mathfrak{a}\mathfrak{b}^{-1}).
$$

## Expansion

Decompose the proof following Darmon (2004, Theorem 3.7) and Shimura (1971, Chapter 6):

- identification of the ring class field $H_c$ with the class field corresponding to $K^\times K_\infty^\times \hat{\mathcal{O}}_c^\times \subset \mathbb{A}_K^\times$ and the Artin isomorphism between $\operatorname{Pic}(\mathcal{O}_c)$ and $\operatorname{Gal}(H_c/K)$;
- Shimura's reciprocity law describing the action of $\operatorname{Aut}(\mathbb{C}/K)$ on values of modular functions of level $N$ at CM points via the idelic action on $\mathrm{GL}_2(\mathbb{A}_f)$;
- translation of the idelic action into the moduli action on pairs $(A, C)$ with $\operatorname{End}(A) = \mathcal{O}_c$ and cyclic $N$-subgroup $C = \mathfrak{a}\mathfrak{n}_c^{-1}/\mathfrak{a}$.

## Depends on

- [Complex points of $X_0(N)$ as cyclic $N$-isogenies](../../heegner-points-on-x0-n/complex-points-of-x0-n-as-cyclic-isogenies.md), for points of $X_0(N)(\mathbb{C})$ as cyclic $N$-isogenies
- [The order $\mathbb{Z} + f\mathcal{O}_K$](../../../algebraic-number-theory/discriminants-ramification/orders-in-number-fields/order-of-conductor.md), for the quadratic order $\mathcal{O}_c = \mathbb{Z} + c\mathcal{O}_K$
- [Main theorem of complex multiplication for elliptic curves](../../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/main-theorem-of-complex-multiplication.md), for the main theorem of complex multiplication
- [Ring Class Field](../../../algebraic-number-theory/adeles-class-field-theory/ring-class-fields/ring-class-field.md), for the ring class fields $H_c$

## Proof depends on

- [Main theorem of complex multiplication for elliptic curves](../../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/main-theorem-of-complex-multiplication.md), for the Galois action on torsion points of CM elliptic curves
- [Heegner points are rational over the Hilbert class field](../../heegner-points-on-x0-n/rationality-of-heegner-points.md), for the conductor-$1$ Hilbert class field case

## Sources

- Henri Darmon, [*Rational Points on Modular Elliptic Curves*](https://doi.org/10.1090/cbms/101), CBMS Regional Conference Series in Mathematics 101, AMS, 2004, Chapter 3, §3.1, Theorem 3.7, pp. 33–34.
- Benedict H. Gross, *Heegner points on $X_0(N)$*, in *Modular Forms* (Durham, 1983), Ellis Horwood, 1984, pp. 87–105, §5.
- Goro Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publications of the Mathematical Society of Japan 11, Princeton University Press, 1971, Chapter 6, Theorem 6.31.
