# The modular polynomial

Let $N > 1$ be an integer and let $j$ be the [modular $j$-function](../level-nalgebra/j-function.md) on the upper half-plane $\mathcal{H}$, with $j_N(\tau) = j(N\tau)$. The function $j_N$ is a [modular function](../../modular-functions/is-modular-function.md) for $\Gamma_0(N)$ and is algebraic over the field $\mathbb{C}(j)$ of modular functions for $\mathrm{SL}_2(\mathbb{Z})$. The *modular polynomial* $\Phi_N$ of level $N$ is the minimal polynomial of $j_N$ over $\mathbb{C}(j)$:

$$\Phi_N(Y) = \prod_{i=1}^{n} \bigl(Y - j_N(\gamma_i \tau)\bigr), \qquad n = [\mathrm{SL}_2(\mathbb{Z}) : \Gamma_0(N)],$$

where $\gamma_1, \ldots, \gamma_n$ are representatives of the right cosets of $\Gamma_0(N)$ in $\mathrm{SL}_2(\mathbb{Z})$. Its coefficients are polynomials in $j$, and replacing $j$ by a variable $X$ gives $\Phi_N(X, Y) \in \mathbb{C}[X, Y]$. For $N = p$ prime,

$$\Phi_p\bigl(j(\tau), Y\bigr) = \bigl(Y - j(p\tau)\bigr) \prod_{k=0}^{p-1} \Bigl(Y - j\Bigl(\frac{\tau + k}{p}\Bigr)\Bigr).$$

## Remarks

In Lean, `ModularCurve.ModularPolynomialData` packages an integer polynomial of level $\ell$: monic of degree $\psi(\ell)$ in $Y$, with $\psi$ the Dedekind psi function and $\psi(\ell) = \ell + 1$ for prime $\ell$, and vanishing at the $q$-expansions of $j(\tau)$ and $j(\ell\tau)$. For a prime $\ell$ such data [exists](../symmetry/exists-modular-polynomial-data-eval-symm.md), is [unique](../symmetry/eq-of-prime.md), and its polynomial at $X = j(\tau)$ is the [product over cosets](../../modular-functions/map-eval-j-function-eq-prod.md) above; so it is $\Phi_\ell$, which therefore has integer coefficients (Sutherland, Lecture 19, Theorem 19.17).

## Depends on

- [J Function](../level-nalgebra/j-function.md)
- [Modular functions](../../modular-functions/is-modular-function.md)
- [Congruence subgroup $\Gamma_0(N)$](../../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md)
- [Right cosets of `Γ₀(N)` and `C_N`](gamma0-right-cosets-equiv.md)
- [`C_p` for a prime `p`](../../../../algebraic-number-theory/quadratic-fields/coset-representatives-for-the-modular-polynomial/modular-polynomial-reps-prime.md), for the coset product at prime level

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT OpenCourseWare, Fall 2025, [Lecture 19](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec19.pdf), Theorems 19.13 and 19.14, Definition 19.15 and the paragraph after it (pp. 6–7), and the coset product at the start of the proof of Theorem 19.17 (p. 8), from Lemma 19.16.
