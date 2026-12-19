# An upper bound for $1/\log p_n$

Let $p_n$ denote the $n$th prime, so that $p_1 = 2$, and let
$P_5(x) = 3x^2 - 6x + 5.2$,
$P_6(x) = x^3 - 6x^2 + 11.4x - 4.2$,
$P_7(x) = 2x^3 - 7.2x^2 + 8.4x - 4.41$ and
$P_8(x) = x^3 - 4.2x^2 + 4.41x$. For every integer $n \ge 2$,

$$
\frac{1}{\log p_n} \le \frac{1}{\log n} - \frac{\log\log n}{\log^2 n}
+ \frac{(\log\log n)^2 - \log\log n + 1}{\log^2 n \log p_n}
+ \frac{P_5(\log\log n)}{2\log^3 n \log p_n}
- \sum_{k=4}^{6} \frac{P_{k+2}(\log\log n)}{2\log^k n \log p_n}.
$$

## Depends on

All terminology is defined in the statement.

## Proof depends on

The proof is specified under Expansion.

## Expansion

This node is still to be broken down. For $n \ge 33$, Axler combines an explicit lower bound for
$p_n$ that he cites from Dusart, for every integer $n \ge 3$,
$p_n \ge n\left(\log n + \log\log n - 1 + \frac{\log\log n - 2.1}{\log n}\right)$
(Axler's (1.11), lines 153–155, citing Dusart, *Ramanujan J.* 45 (2018), Proposition 5.16),
with $\log(1 + t) \ge t - t^2/2$ for $t \ge 0$; a computer check covers the smaller $n$. A good
expansion states Dusart's bound.

## Sources

- Christian Axler, "New Estimates for the nth Prime Number," Journal of Integer Sequences 22 (2019), Article 19.4.2, Proposition `prop204` and its proof, with $P_5, \ldots, P_8$ from lines 290–296, lines 298–313 of the published LaTeX source on the journal's site, https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex.
