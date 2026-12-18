# Barrington–Beigel–Rudich: representing OR modulo composite numbers

Barrington, Beigel and Rudich found that composite moduli make OR much cheaper to represent by polynomials: with r distinct prime factors, symmetric degree n^{1/r} suffices and is necessary.

**Theorem (Barrington–Beigel–Rudich, 1994).** A polynomial $P \in \mathbb{Z}[x_1, \dots, x_n]$ represents $\mathrm{OR}_n$ modulo $m$ if for all $x \in \{0,1\}^n$, $P(x) \equiv 0 \pmod m$ exactly when $x = 0$. If $m$ has $r \ge 2$ distinct prime factors, then $\mathrm{OR}_n$ has a symmetric representation modulo $m$ of degree $O(n^{1/r})$, and every symmetric representation modulo $m$ has degree $\Omega(n^{1/r})$. If $m$ is a prime power, every representation modulo $m$ (symmetric or not) has degree $\Omega(n)$.

## Expansion

For symmetric polynomials the value depends only on the Hamming weight $w$, and by Lucas' theorem binomial coefficients $\binom{w}{p^j}$ modulo a prime $p$ read off the base-$p$ digits of $w$. The upper bound combines, via the Chinese remainder theorem, for each prime power $p_i^{e_i} \| m$ a polynomial of degree about $n^{1/r}$ that vanishes on weights divisible by a large power of $p_i$; the lower bound shows the zero sets of low-degree symmetric polynomials modulo prime powers are periodic and cannot jointly isolate $w = 0$.

Key unstated prerequisites needed before this node is ready for formalization:

- Lucas' theorem on binomial coefficients modulo a prime.
- Chinese remainder theorem for combining representations modulo coprime prime powers.

## Depends on

- [Smolensky's theorem: MOD_q is not in AC0[p]](smolensky-s-theorem-mod-q-is-not-in-ac0-p.md)

## Proof depends on

- [Smolensky's theorem: MOD_q is not in AC0[p]](smolensky-s-theorem-mod-q-is-not-in-ac0-p.md)

## Sources

- D. A. M. Barrington, R. Beigel and S. Rudich, "Representing Boolean functions as polynomials modulo composite numbers", Computational Complexity 4(4) (1994), 367–382, [doi:10.1007/BF01263424](https://doi.org/10.1007/BF01263424) (main theorem, stated in the abstract and Section 1).
