# Leading term of the Dedekind zeta function at s = 0

Through its meromorphic continuation and functional equation, the Dedekind zeta function $\zeta_K(s)$ of a number field $K$ has order of vanishing $r_1 + r_2 - 1$ at $s = 0$ (meaning $\zeta_K(0) \ne 0$ when $r_1 + r_2 - 1 = 0$), with leading Taylor coefficient equal to $-h_K R_K / w_K$.

**Theorem (Analytic class-number formula at $s = 0$).** Let $K$ be a number field with $r_1$ real places, $r_2$ complex places, class number $h_K \ge 1$, regulator $R_K > 0$, and $w_K = |\mu(K)| \ge 2$ roots of unity. Let $\zeta_K(s)$ denote the meromorphic continuation of the Dedekind zeta function of $K$ to $\mathbb{C}$ (holomorphic on $\mathbb{C} \setminus \{1\}$ with a simple pole at $s = 1$). Then $\zeta_K(s)$ has exact order of vanishing $r = r_1 + r_2 - 1 \ge 0$ at $s = 0$ (in particular, when $r = 0$, i.e. $K = \mathbb{Q}$ or an imaginary quadratic field, $\zeta_K(0) = -h_K R_K / w_K \ne 0$ is nonvanishing), and its leading Taylor coefficient is

$$
\zeta_K^*(0) := \lim_{s \to 0} s^{-(r_1 + r_2 - 1)}\,\zeta_K(s) = -\frac{h_K\,R_K}{w_K}.
$$

## Depends on

- [Analytic class-number formula at s = 1](analytic-class-number-formula-at-one.md)
- [Dirichlet's unit theorem: the logarithmic image of the units is a full lattice](../../../algebraic-number-theory/discriminants-ramification/units-of-number-fields/dirichlet-unit-theorem.md)
- [The class group of a number field is finite](../../../algebraic-number-theory/number-fields-embeddings/class-group-finite.md)
- [Meromorphic continuation of Hecke L-functions](../../dirichlet-l-functions/hecke-l-function-meromorphic-continuation.md)
- [Functional equation of Hecke L-functions](../../dirichlet-l-functions/hecke-l-function-functional-equation.md)

## Proof depends on

- [Analytic class-number formula at s = 1](analytic-class-number-formula-at-one.md)
- [Meromorphic continuation of Hecke L-functions](../../dirichlet-l-functions/hecke-l-function-meromorphic-continuation.md)
- [Functional equation of Hecke L-functions](../../dirichlet-l-functions/hecke-l-function-functional-equation.md)
- [Archimedean factor of an L-datum](../../axiomatic-l-functions/arch-factor.md)

## Sources

- John Tate, *Les conjectures de Stark sur les fonctions $L$ d'Artin en $s = 0$*, Progress in Mathematics 47, Birkhäuser, 1984, Chapter I, §1, ISBN 978-0-8176-3188-8.
- Jürgen Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322, Springer, 1999, Chapter VII, §5, <https://doi.org/10.1007/978-3-662-03983-0>.
