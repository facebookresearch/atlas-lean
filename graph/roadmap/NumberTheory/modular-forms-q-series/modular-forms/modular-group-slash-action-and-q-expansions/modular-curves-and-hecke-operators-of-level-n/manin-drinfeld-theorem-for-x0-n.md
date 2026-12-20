# The Manin–Drinfeld theorem for $X_0(N)$

Let $N \ge 1$. For all cusps $\alpha, \beta \in \mathbb{P}^1(\mathbb{Q})$, the [modular symbol](modular-symbols-on-x0-n.md)
$\{\alpha, \beta\}$ lies in $H_1(X_0(N), \mathbb{Q})$. In particular $\{0, \infty\} \in H_1(X_0(N), \mathbb{Q})$: some positive
integer multiple of $\{0, \infty\}$ is the class of a closed path on $X_0(N)$.

## Depends on

- [Modular symbols on $X_0(N)$](modular-symbols-on-x0-n.md), for $\{\alpha, \beta\}$ and $H_1(X_0(N), \mathbb{Q})$

## Proof depends on

- [Hecke operators $T_p$ on modular symbols](hecke-operators-on-modular-symbols.md), for $T_p$ preserving $H_1(X_0(N), \mathbb{Q})$
- [Hecke operators are adjoint under the period pairing](hecke-operators-and-the-period-pairing.md), so that the eigenvalues of $T_p$ on $H_1(X_0(N), \mathbb{R})$ are those of $T_p$ on $S_2(\Gamma_0(N))$
- [The symbol $(1 + p - T_p)\{\alpha, \infty\}$ is integral](one-plus-p-minus-tp-of-a-cusp-symbol.md), for a prime $p \equiv 1 \pmod N$
- [Ramanujan bound for the Hecke eigenvalues of weight two](../../hecke-theory-eisenstein-series-newforms-congruences/hecke-eigenvalues-of-weight-two-normalized-eigen/ramanujan-bound-for-weight-two-hecke-eigenvalues.md), for $p + 1$ not an eigenvalue of $T_p$, so that $1 + p - T_p$ is invertible on $H_1(X_0(N), \mathbb{Q})$

The rest of its proof is that of the source below: for a prime $p \equiv 1 \pmod N$, the symbol
$(1 + p - T_p)\{\alpha, \infty\}$ is integral, so $\{\alpha, \infty\}$ is rational, and
$\{\alpha, \beta\} = \{\alpha, \infty\} - \{\beta, \infty\}$.

## Sources

- J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., Cambridge University Press, 1997; online
  edition (the second edition with its errata corrected),
  <https://johncremona.github.io/book/fulltext/chapter2.pdf>, cited by the page numbers printed in it:
  Chapter II, §2.1.5, Theorem 2.1.3, p. 13 (Manin, Drinfeld), the rationality of every symbol between cusps for a
  congruence subgroup, with the case of $\{0, \infty\}$; §2.9, p. 32, the Remark sketching the proof for $\Gamma_0(N)$
  from (2.9.1); p. 31, the nonvanishing of $1 + p - a_p$ from the bound $\lvert a_p \rvert < 2\sqrt{p}$.
- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101,
  American Mathematical Society, 2004; author's version,
  <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers
  printed in that version: §2.7, Theorem 2.20 and its proof, p. 24, which uses $T_p - (p + 1)$ for $p \equiv 1 \pmod N$ on
  the modular symbol of an elliptic curve in the same way, and attributes the result to Manin and Drinfeld.
- Yu. I. Manin, *Parabolic points and zeta functions of modular curves*, Izv. Akad. Nauk SSSR Ser. Mat. 36 (1972),
  19–66; not read here, cited as Darmon (p. 24) cites it.
