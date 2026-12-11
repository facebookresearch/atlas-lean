# Leading term of the Dedekind zeta function at s = 0

Through its meromorphic continuation and functional equation, the Dedekind zeta function $\zeta_K(s)$ of a number field $K$ vanishes at $s = 0$ to order $r_1 + r_2 - 1$, with leading Taylor coefficient equal to $-h_K R_K / w_K$.

**Theorem (Analytic class-number formula at $s = 0$).** Let $K$ be a number field with $r_1$ real places, $r_2$ complex places, class number $h_K \ge 1$, regulator $R_K > 0$, and $w_K = |\mu(K)| \ge 2$ roots of unity. Let $\zeta_K(s)$ denote the meromorphic continuation of the Dedekind zeta function of $K$ to $\mathbb{C}$ (holomorphic on $\mathbb{C} \setminus \{1\}$ with a simple pole at $s = 1$). Then $\zeta_K(s)$ has a zero of exact order $r = r_1 + r_2 - 1 \ge 0$ at $s = 0$, and its leading Taylor coefficient is

$$
\zeta_K^*(0) := \lim_{s \to 0} s^{-(r_1 + r_2 - 1)}\,\zeta_K(s) = -\frac{h_K\,R_K}{w_K}.
$$

## Proof sketch

The completed Dedekind zeta function $\Lambda_K(s) = |D_K|^{s/2}\,\Gamma_{\mathbb{R}}(s)^{r_1}\,\Gamma_{\mathbb{C}}(s)^{r_2}\,\zeta_K(s)$ satisfies $\Lambda_K(s) = \Lambda_K(1 - s)$. As $s \to 0$, $\Gamma_{\mathbb{R}}(s) \sim 2/s$ and $\Gamma_{\mathbb{C}}(s) \sim 2/s$, while $\Gamma_{\mathbb{R}}(1) = 1$, $\Gamma_{\mathbb{C}}(1) = 1/\pi$, and $(s - 1)\zeta_K(s) \to 2^{r_1}(2\pi)^{r_2} R_K h_K / (w_K \sqrt{|D_K|})$ as $s \to 1^+$. Comparing the leading asymptotics on both sides of $\Lambda_K(s) = \Lambda_K(1 - s)$ cancels $|D_K|^{1/2}$, $2^{r_1 + r_2}$, and $\pi^{r_2}$ and yields $s^{1 - r_1 - r_2}\zeta_K(s) \to -h_K R_K / w_K$ (with the minus sign arising from $1 - (1 - s) = s$ versus $(1 - s) - 1 = -s$).

## Depends on

- [Analytic class-number formula at s = 1](analytic-class-number-formula-at-one.md)
- [Dirichlet's unit theorem: the logarithmic image of the units is a full lattice](../../../algebraic-number-theory/discriminants-ramification/dirichlet-unit-theorem.md)
- [The class group of a number field is finite](../../../algebraic-number-theory/number-fields-embeddings/class-group-finite.md)
- [Meromorphic continuation of Hecke L-functions](../../dirichlet-l-functions/hecke-l-function-meromorphic-continuation.md)
- [Functional equation of Hecke L-functions](../../dirichlet-l-functions/hecke-l-function-functional-equation.md)

## Proof depends on

- [Analytic class-number formula at s = 1](analytic-class-number-formula-at-one.md)
- [Meromorphic continuation of Hecke L-functions](../../dirichlet-l-functions/hecke-l-function-meromorphic-continuation.md)
- [Functional equation of Hecke L-functions](../../dirichlet-l-functions/hecke-l-function-functional-equation.md)
- [Archimedean factor of an L-datum](../../axiomatic-l-functions/arch-factor.md)

## Sources

- John Tate, *Les conjectures de Stark sur les fonctions $L$ d'Artin en $s = 0$*, Progress in Mathematics 47, Birkhäuser, 1984, Chapter I, §1, <https://doi.org/10.1007/978-1-4684-6730-7>.
- Jürgen Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322, Springer, 1999, Chapter VII, §5, <https://doi.org/10.1007/978-3-662-03983-0>.
