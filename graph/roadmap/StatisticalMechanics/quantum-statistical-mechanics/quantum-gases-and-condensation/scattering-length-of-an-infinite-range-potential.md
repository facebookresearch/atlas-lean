# Scattering length of an infinite-range potential

Cutting off a nonnegative potential at a growing radius gives scattering lengths that do not decrease and stay bounded, and their limit defines the scattering length of a potential of infinite range.

Work in units with $\hbar^2/(2m) = 1$. For a measurable function $w : [0, \infty) \to [0, \infty)$ of finite range, write $a[w]$ for the scattering length of the radial potential $x \mapsto w(|x|)$ on $\mathbb{R}^3$, as given by its [variational characterization](variational-characterization-of-the-scattering-length.md). Let $v : [0, \infty) \to [0, \infty)$ be measurable, with

$$
\int_{R_1}^\infty v(r)\, r^2 \, dr < \infty \qquad\text{for some } R_1 > 0 .
$$

For $R_0 > R_1$ let $v_{R_0}$ be $v$ cut off at $R_0$, that is, $v_{R_0}(r) = v(r)$ for $r \le R_0$ and $v_{R_0}(r) = 0$ for $r > R_0$, and put $a(R_0) = a[v_{R_0}]$.

**Theorem (Lieb–Yngvason, 2001).**

1. (Comparison.) Let $w \ge \tilde w \ge 0$ be measurable functions of finite range, and let $R$ exceed both ranges. Then the minimizers $f_0$ and $\tilde f_0$ of the energy on the ball of radius $R$ for $w$ and $\tilde w$ satisfy $f_0(r) \le \tilde f_0(r)$ for all $0 < r < R$, and hence $a[w] \ge a[\tilde w] \ge 0$.
2. (Cut-off.) The function $R_0 \mapsto a(R_0)$ is nondecreasing on $(R_1, \infty)$ and bounded above. Hence the limit

    $$
    a = \lim_{R_0 \to \infty} a(R_0)
    $$

    exists and is finite.

The source defines the scattering length of an infinite-range nonnegative potential as this limit $a$. The source prints the conclusion of part 1 as "$a > \tilde a \ge 0$", but the inequality is not strict when $w = \tilde w$. It proves the upper bound in part 2 from its inequalities (C.9) and (C.10), which bound the scattering length above by integrals of the potential, modified for the potential that is $+\infty$ for $r \le R_1$ and equal to $v$ for $r > R_1$, with a smooth radial trial function that is $0$ for $r < R_1$ and $1$ for $r > R_2$, for some $R_2 > R_1$. No source cited here identifies this limit with the Fournais–Solovej definition on the [Scattering length](../../../Analysis/operator-theory/spectral-theory/ground-state-energy-of-dilute-bose-gases/a.md) page when $v$ has infinite range.

## Depends on

- [Variational characterization of the scattering length](variational-characterization-of-the-scattering-length.md): the scattering length of a nonnegative potential of finite range and its minimizer

## Proof depends on

- [Variational characterization of the scattering length](variational-characterization-of-the-scattering-length.md): uniqueness and nonnegativity of the minimizer and its equation, used in the comparison, and the minimum value $4\pi a/(1 - a/R)$, used for the upper bound

## Sources

- E. H. Lieb, R. Seiringer, J. P. Solovej and J. Yngvason, *The Mathematics of the Bose Gas and its Condensation*, Oberwolfach Seminars 34, Birkhäuser, 2005, Appendix C, Lemma C.2 (C) and the remark about infinite range potentials, (C.13) (numbering as in arXiv:cond-mat/0610117v1; the book takes this appendix from E. H. Lieb and J. Yngvason, "The ground state energy of a dilute two-dimensional Bose gas", *Journal of Statistical Physics* 103 (2001), 509), [doi:10.1007/b137508](https://doi.org/10.1007/b137508).
