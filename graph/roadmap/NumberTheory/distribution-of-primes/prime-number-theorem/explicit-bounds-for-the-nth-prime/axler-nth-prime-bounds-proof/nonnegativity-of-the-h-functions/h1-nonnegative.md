# Nonnegativity of $H_1$

Let $p_n$ denote the $n$th prime, so that $p_1 = 2$, let $M_0 = 234057667276344608$, which is
$\pi(10^{19}) + 1$, and for an integer $n \ge 3$ write $w = \log\log n$, $y = \log n$ and
$z = \log p_n$. Let
$P_5(x) = 3x^2 - 6x + 5.2$,
$P_6(x) = x^3 - 6x^2 + 11.4x - 4.2$,
$P_7(x) = 2x^3 - 7.2x^2 + 8.4x - 4.41$,
$P_9(x) = P_5(x) + 6.3(x^2 - x + 1)$,
$P_{10}(x) = (x^2 - x + 1)P_9(x) + (x^2 - x + 1)P_5(x) - 3.15P_6(x) - P_7(x) + 12.85P_5(x)$,
$P_{11}(x) = 3.15P_7(x) + 12.85P_6(x)$ and
$P_{12}(x) = 2(x^2 - x + 1)P_6(x) - P_5(x)P_9(x)$, and let

$$
H_1(n) = \frac{0.132\,w}{y^3 z} - \frac{P_{10}(w)}{2y^5 z} + \frac{P_{11}(w)}{2y^5 z^2}
+ \frac{P_{12}(w)}{4y^6 z} + \frac{12.85\,P_6(w)}{2y^4 z^3}.
$$

Then $H_1(n) \ge 0$ for every integer $n \ge M_0$.

## Depends on

All terminology is defined in the statement.

## Proof depends on

- [$\log n \ge 0.87 \log p_n$ for large $n$](../log-ge-eighty-seven-hundredths-log-nth-prime.md),
  to bound $H_1(n)$ below by a function of $w$ alone

## Remarks

Axler reduces the claim to the nonnegativity of an explicit function $f_1$ of $w$ for
$w \ge \log\log M_0$, through its fourth derivative. Two of the inequalities on that path, a
lower bound for an auxiliary function and the final conclusion $f_1 \ge 0$, he states without
details.

## Sources

- Christian Axler, "New Estimates for the nth Prime Number," Journal of Integer Sequences 22 (2019), Article 19.4.2, Proposition `prop701` with its proof, lines 1115–1128, with $H_1$ and $B_1$ from lines 733–746 and 908–913 of the published LaTeX source on the journal's site, https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex.
