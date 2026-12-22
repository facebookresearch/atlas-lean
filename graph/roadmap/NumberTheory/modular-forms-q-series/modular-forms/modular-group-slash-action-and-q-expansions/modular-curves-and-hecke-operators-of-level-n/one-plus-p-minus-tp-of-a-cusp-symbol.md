# The symbol $(1 + p - T_p)\{\alpha, \infty\}$ is integral

Let $N \ge 1$, let $p$ be a prime not dividing $N$, and let $T_p$ be the
[Hecke operator on modular symbols](hecke-operators-on-modular-symbols.md) on $X_0(N)$. For every $\alpha \in \mathbb{Q}$,

$$(1 + p - T_p)\{\alpha, \infty\} = \{\alpha, p\alpha\} + \sum_{k = 0}^{p - 1} \Bigl\{\alpha, \frac{\alpha + k}{p}\Bigr\},$$

and this element of $H_1(X_0(N), \mathbb{Q})$ lies in $H_1(X_0(N), \mathbb{Z})$ in each of the following cases:

1. $\alpha = n/d$ in lowest terms with $\gcd(d, N) = 1$, in particular $\alpha = 0$;
2. $p \equiv 1 \pmod N$, for every $\alpha \in \mathbb{Q}$.

## Depends on

- [Modular symbols on $X_0(N)$](modular-symbols-on-x0-n.md), for $\{\alpha, \beta\}$, $H_1(X_0(N), \mathbb{Q})$ and $H_1(X_0(N), \mathbb{Z})$
- [Hecke operators $T_p$ on modular symbols](hecke-operators-on-modular-symbols.md), for $T_p$

## Proof depends on

- [Modular symbols on $X_0(N)$](modular-symbols-on-x0-n.md), for the integrality of a symbol between $\Gamma_0(N)$-equivalent cusps

The rest of its proof is that of the source below: in either case each cusp in the sum is $\Gamma_0(N)$-equivalent to
$\alpha$.

## Sources

- J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., Cambridge University Press, 1997; online
  edition (the second edition with its errata corrected),
  <https://johncremona.github.io/book/fulltext/chapter2.pdf>, cited by the page numbers printed in it:
  Chapter II, §2.9, (2.9.1), p. 31, the identity for $(1 + p - T_p)\{\alpha, \infty\}$; p. 32, the integrality when the
  denominator of $\alpha$ is prime to $N$ and $p \nmid N$, and, in the Remark there, for every rational $\alpha$ when
  $p \equiv 1 \pmod N$.
