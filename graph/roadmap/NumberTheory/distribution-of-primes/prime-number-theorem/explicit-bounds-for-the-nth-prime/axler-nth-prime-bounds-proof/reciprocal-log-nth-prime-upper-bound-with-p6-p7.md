# An upper bound for $1/\log p_n$ with $P_6$ and $P_7$

Let $p_n$ denote the $n$th prime, so that $p_1 = 2$, and let
$P_5(x) = 3x^2 - 6x + 5.2$,
$P_6(x) = x^3 - 6x^2 + 11.4x - 4.2$ and
$P_7(x) = 2x^3 - 7.2x^2 + 8.4x - 4.41$. For every integer $n \ge 2$,

$$
\frac{1}{\log p_n} \le \frac{1}{\log n} - \frac{\log\log n}{\log^2 n}
+ \frac{(\log\log n)^2 - \log\log n + 1}{\log^2 n \log p_n}
+ \frac{P_5(\log\log n)}{2\log^3 n \log p_n}
- \sum_{k=4}^{5} \frac{P_{k+2}(\log\log n)}{2\log^k n \log p_n}.
$$

## Depends on

All terminology is defined in the statement.

## Proof depends on

The proof is specified under Expansion.

## Expansion

This node is still to be broken down. Axler says that this follows from the preceding upper bound
(Proposition `prop204`, lines 298–313) and gives no proof, referring to his thesis (C. Axler,
*Über die Primzahl-Zählfunktion, die $n$-te Primzahl und verallgemeinerte
Ramanujan-Primzahlen*, Ph.D. thesis, Düsseldorf, 2013, Korollar 2.20). A good expansion gives the
argument.

## Sources

- Christian Axler, "New Estimates for the nth Prime Number," Journal of Integer Sequences 22 (2019), Article 19.4.2, Corollary `kor205`, with $P_5, \ldots, P_7$ from lines 290–296, lines 315–327 of the published LaTeX source on the journal's site, https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex.
