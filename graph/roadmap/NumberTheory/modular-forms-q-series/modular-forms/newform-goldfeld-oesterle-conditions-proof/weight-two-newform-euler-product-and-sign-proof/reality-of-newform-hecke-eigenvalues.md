# Hecke eigenvalues of a weight-two eigenform at primes not dividing the level are real

Let $N \ge 1$ and let $f = \sum_{n \ge 1} a_n q^n$ be a cusp form of weight $2$ for $\Gamma_0(N)$ that is a
[normalized eigenform](../../normalized-hecke-eigenforms-of-weight-two-on-n/is-normalized-eigenform-iff-hecke-t.md): $a_1 = 1$, $T_p f = a_p f$ for the primes $p \nmid N$ and $U_p f = a_p f$ for the primes $p \mid N$.
Then $a_p$ is a real number for every prime $p \nmid N$.

For $p \nmid N$ the Hecke operator $T_p$ is self-adjoint for the [Petersson pairing](../../petersson-inner-product/petersson.md)
on cusp forms of weight $2$ for $\Gamma_0(N)$, and $f \ne 0$, so
$a_p \langle f, f \rangle = \langle T_p f, f \rangle = \langle f, T_p f \rangle = \overline{a_p} \langle f, f \rangle$ with $\langle f, f \rangle > 0$. This uses,
for the Petersson pairing, its conjugate symmetry and sesquilinearity, its positivity, its independence of the
fundamental set of $\Gamma_0(N)$ over which it is integrated, and the adjointness of $T_p$ for $p \nmid N$, from the double
coset $\Gamma_0(N) \alpha_p \Gamma_0(N) = \Gamma_0(N)\, p \alpha_p^{-1} \Gamma_0(N)$: the
[self-adjointness of the Hecke operators $T_p$, $p \nmid N$, for the Petersson product on $S_2(\Gamma_0(N))$](../../hecke-operators/hecke-operator-tp-self-adjoint.md).

For a newform the values of $a_p$ at the primes $p \mid N$, which are real too, come from the
[Atkin–Lehner theory](atkin-lehner-theory-of-weight-two-newforms.md) of newforms.

## Depends on

- [Is Normalized Eigenform iff hecke T](../../normalized-hecke-eigenforms-of-weight-two-on-n/is-normalized-eigenform-iff-hecke-t.md), for normalized eigenforms of weight $2$ on $\Gamma_0(N)$
- [Petersson pairing of cusp forms for Γ₀(N)](../../petersson-inner-product/petersson.md), for the self-adjointness of $T_p$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §2.1 (pp. 312–313), for the setting; it does not state this result, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
- W. Stein, *Newforms and Euler Products*, Math 252 lecture notes, 11/10/2003, §11.1, Proposition 11.1.4 (Petersson) (p. 95): "If $p \nmid N$, then $\langle f|T_p, g\rangle = \langle f, g|T_p\rangle$", the self-adjointness the proof rests on; Stein does not state the reality of the $a_p$, https://wstein.org/edu/Fall2003/252/lectures/11-10-03/11-10-03.pdf
