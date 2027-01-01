# The Hecke recurrence of the coefficients implies the transformation law for the given character

Let $N\ge1$ and $k$ be integers, let $\chi$ be a complex Dirichlet character modulo $N$, and let $f$ be a cusp form of weight $k$ for $\Gamma_1(N)$ with the [Fourier coefficients](../../../modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/q-coeff.md) $b_n$, so that $f(\tau)=\sum_{n\ge1}b_ne^{2\pi in\tau}$. Suppose that for every prime $p$ not dividing $N$ there is a complex number $\lambda_p$ with

$$
b_{pn}+\chi(p)\,p^{k-1}\,b_{n/p}=\lambda_p\,b_n\qquad\text{for all }n\ge1,
$$

where $b_{n/p}$ is read as $0$ when $p\nmid n$. Then $f$ satisfies the transformation law of weight $k$ on $\Gamma_0(N)$ for the given character $\chi$:

$$
f(\gamma\tau)=\chi(d)\,(c\tau+d)^k f(\tau)\qquad\text{for all }\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\Gamma_0(N).
$$

No transformation law for $\Gamma_0(N)$ is assumed, and nothing is assumed about the coefficients at the primes dividing $N$.

## Depends on

- [Width-one Fourier coefficients](../../../modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/q-coeff.md)

## Proof depends on

- [A cusp form that keeps its level when rescaled by a prime outside the level is zero](../../oldforms-and-level-raising/cusp-forms-that-keep-their-level-under-rescaling.md)
- [The Hecke operator `T_p` on cusp forms on `Γ₁(N)` as a sum over cosets](../../hecke-operators-on-q-expansions/hecke-operators/coe-hecke-t-gamma1-eq-sum.md)
- [`Γ₁(M)` is normal in `Γ₀(M)`](../../../modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/conj-mem-gamma1-of-mem-gamma0.md)
- [`q`-expansion coefficients determine a modular form](../../hecke-operators-on-q-expansions/eq-of-forall-q-coeff-eq.md)

## Expansion

A good expansion computes the $q$-expansion of $T_pf$ for a form without a character, and shows that $T_pf-\lambda_pf$ is the rescaling by $p$ of a multiple of $f|_k\sigma_p-\chi(p)f$, where $\sigma_p\in\Gamma_0(N)$ has lower right entry $p$ modulo $N$. The last step passes from primes to all residue classes prime to $N$.

## Sources

- F. Diamond and J. Shurman, [*A First Course in Modular Forms*](https://doi.org/10.1007/978-0-387-27226-9), Graduate Texts in Mathematics 228, Springer, 2005, §5.2: background for the operators $T_p$ and the action of $\Gamma_0(N)$ on forms for $\Gamma_1(N)$.

The statement and its proof are derived here.
