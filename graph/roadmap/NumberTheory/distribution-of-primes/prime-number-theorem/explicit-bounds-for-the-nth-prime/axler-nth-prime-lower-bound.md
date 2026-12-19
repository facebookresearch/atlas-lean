# Axler's lower bound for the $n$th prime

For every integer $n \ge 2$, the $n$th prime
$p_n$ (so that $p_1 = 2$) satisfies
$p_n > n \left(\log n + \log\log n - 1 + \frac{\log\log n - 2}{\log n} -
\frac{(\log\log n)^2 - 6 \log\log n + 11.321}{2 \log^2 n}\right)$.

## Informally uses

- [Axler's lower bound for the $n$th prime up to $\pi(10^{19})$](axler-nth-prime-bounds-proof/lower-bound-below-ten-to-the-nineteen.md)
  (Theorem `thm103`), for $2 \le n \le \pi(10^{19})$
- [Axler's parametric lower bound for the $n$th prime](axler-nth-prime-bounds-proof/parametric-lower-bound.md)
  (Proposition `prop401`), for $n \ge M_0 = \pi(10^{19}) + 1$, applied with $A_0 = 0.914$ and the
  constants $B_1, \ldots, B_{10}$ of the source's table (lines 908–913) in three steps, with
  $a_1(n) = 0.2\log n - (\log\log n)^2 + 6\log\log n$ and $K_2 = 33$, then $a_1(n) = 11.5$ and
  $K_2 = 47$, then $a_1(n) = 11.325$ and $K_2 = 47$, each with a computer check on finitely many
  subintervals (lines 901–1015)
- [Lower bound for $\log n$ in terms of the logarithm of the $n$-th prime](mul-log-nth-prime-le-log.md),
  for $N_0 = M_0$ with $A_0 = 0.914$
- [Nonnegativity of $H_1$](axler-nth-prime-bounds-proof/nonnegativity-of-the-h-functions/h1-nonnegative.md),
  [$H_2$](axler-nth-prime-bounds-proof/nonnegativity-of-the-h-functions/h2-nonnegative.md),
  [$H_3$](axler-nth-prime-bounds-proof/nonnegativity-of-the-h-functions/h3-nonnegative.md),
  [$H_4$](axler-nth-prime-bounds-proof/nonnegativity-of-the-h-functions/h4-nonnegative.md),
  [$H_5$](axler-nth-prime-bounds-proof/nonnegativity-of-the-h-functions/h5-nonnegative.md),
  [$H_6$](axler-nth-prime-bounds-proof/nonnegativity-of-the-h-functions/h6-nonnegative.md),
  [$H_7$](axler-nth-prime-bounds-proof/nonnegativity-of-the-h-functions/h7-nonnegative.md),
  [$H_8$](axler-nth-prime-bounds-proof/nonnegativity-of-the-h-functions/h8-nonnegative.md),
  [$H_9$](axler-nth-prime-bounds-proof/nonnegativity-of-the-h-functions/h9-nonnegative.md) and
  [$H_{10}$](axler-nth-prime-bounds-proof/nonnegativity-of-the-h-functions/h10-nonnegative.md)
  (Propositions `prop701` and `prop705`–`prop713`), for $K_1 = M_0$

The first step's choice $K_2 = 33$ rests on Dusart's lower bound for $p_n$, which the source cites
as its (1.11) (lines 153–155).

## Sources

- Christian Axler, "New Estimates for the nth Prime Number," Journal of Integer Sequences 22 (2019), Article 19.4.2, Theorem `thm104`, equation (1.14), lines 190--196 of https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex.
