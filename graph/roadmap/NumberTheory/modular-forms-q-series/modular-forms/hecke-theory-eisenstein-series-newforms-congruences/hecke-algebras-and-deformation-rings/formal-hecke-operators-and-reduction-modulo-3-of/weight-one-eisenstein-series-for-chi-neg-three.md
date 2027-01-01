# The weight-one Eisenstein series of the quadratic character modulo three is a modular form

Let $\chi$ be the [quadratic character modulo three](chi-neg-three.md) and, for $\tau$ in the upper half-plane, let

$$
E(\tau)=1+6\sum_{m\ge1}\Bigl(\sum_{d\mid m}\chi(d)\Bigr)e^{2\pi im\tau}
$$

be the function with the [$q$-expansion $E_{1,\chi_{-3}}$](e1-chi3.md). Then $E$ is a modular form of weight one with character $\chi$ on $\Gamma_0(3)$. That is:

- $E$ is holomorphic on the upper half-plane;
- $E(\gamma\tau)=\chi(d)\,(c\tau+d)\,E(\tau)$ for every $\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\Gamma_0(3)$;
- for every $\sigma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)$ the function $(c\tau+d)^{-1}E(\sigma\tau)$ is bounded for $\operatorname{Im}\tau\ge1$.

In particular $E$ is a modular form of weight one for $\Gamma_1(3)$.

## Depends on

- [Quadratic character modulo three](chi-neg-three.md)
- [Twisted divisor sum](sigma-chi.md)
- [The $q$-expansion of $E_{1,\chi_{-3}}$](e1-chi3.md)

## Proof depends on

- [Complex cotangent](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-cotangent.md), with its expression by the exponential function
- [Periodicity of the complex cotangent](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/periodicity-of-the-complex-cotangent.md)
- [Zeros of the complex sine](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/zeros-of-the-complex-sine.md), for the poles of the cotangent
- [Modulus of the complex exponential](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md), for $|e^{2\pi iu}|<1$ when $\operatorname{Im}u>0$
- [Uniform convergence of the complex geometric series on closed subdiscs](../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/uniform-convergence-of-the-complex-geometric-series.md), for the expansion of the cotangent in powers of $e^{2\pi iu}$
- [Elliptic functions without poles are constant](../../../../../../Analysis/special-functions/elliptic-functions/elliptic-functions-without-poles-are-constant.md)

## Expansion

A good expansion has pages for two steps. The first is the symmetric cotangent sum $\varphi(z,\tau)=\lim_{M\to\infty}\sum_{m=-M}^{M}\pi\cot\pi(z+m\tau)$, with its behaviour under $z\mapsto z+1$, $z\mapsto z+\tau$ and $\mathrm{SL}_2(\mathbb Z)$. The second is its value at $z=1/3$, which is $\pi/\sqrt3$ times $E(\tau)$. A source check should compare the normalization with the Eisenstein series of weight one in Diamond and Shurman, §4.8.

## Sources

- F. Diamond and J. Shurman, [*A First Course in Modular Forms*](https://doi.org/10.1007/978-0-387-27226-9), Graduate Texts in Mathematics 228, Springer, 2005, §4.8: background for Eisenstein series of weight one with a character.
- Anthropic, *Fermat's Last Theorem in Lean 4*, [Eisenstein coefficients](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_ModularForm_EisensteinChiNegThree.lean#L7-L17), for the coefficients only.

The proof of the transformation law from the cotangent sum is derived here.
