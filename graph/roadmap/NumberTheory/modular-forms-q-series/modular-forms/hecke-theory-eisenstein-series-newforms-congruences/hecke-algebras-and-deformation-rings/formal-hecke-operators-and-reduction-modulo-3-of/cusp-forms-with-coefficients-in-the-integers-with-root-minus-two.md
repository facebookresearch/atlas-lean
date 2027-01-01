# Cusp forms with coefficients in $\mathbb Z[\sqrt{-2}]$ and their reduction modulo three

Let $R=\mathbb Z[\sqrt{-2}]$, let $\iota:R\to\mathbb C$ be a ring homomorphism, and let $r:R\to\mathbb F_3$ be the ring homomorphism with $r(\sqrt{-2})=-1$. Let $N\ge1$ and $k$ be integers, and let $g$ be a cusp form of weight $k$ for $\Gamma_0(N)$ whose [Fourier coefficients](../../../modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/q-coeff.md) are $\iota(c_n)$ with $c_n=x_n+y_n\sqrt{-2}\in R$ and $x_n,y_n\in\mathbb Z$, for $n\ge0$.

Then there are cusp forms $g_1$ and $g_2$ of weight $k$ for $\Gamma_0(N)$ with the Fourier coefficients $x_n$ and $y_n$, respectively. In particular $g_1-g_2$ is a cusp form of weight $k$ for $\Gamma_0(N)$ with integer Fourier coefficients, so it lies in the [integral lattice](../../../modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/int-lattice.md), and

$$
(x_n-y_n)\bmod 3=r(c_n)\qquad\text{for every }n\ge0.
$$

## Depends on

- [Width-one Fourier coefficients](../../../modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/q-coeff.md)
- [Integral lattice of cusp forms](../../../modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/int-lattice.md)

## Proof depends on

- [Complex conjugation of q-coefficients preserves cusp forms](../../../modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/exists-q-coeff-conj.md)

## Expansion

A good expansion writes the two integer sequences as linear combinations of the coefficients of $g$ and their complex conjugates.

## Sources

- Anthropic, *Fermat's Last Theorem in Lean 4*, [lattice](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_CuspForm_IntegralLattice.lean#L11-L30), for the forms with integral coefficients only.
- F. Diamond and J. Shurman, [*A First Course in Modular Forms*](https://doi.org/10.1007/978-0-387-27226-9), Graduate Texts in Mathematics 228, Springer, 2005, §6.5: background for conjugating the Fourier coefficients of cusp forms and for cusp forms with integer coefficients (not read; unverified).

The statement and its proof are derived here.
