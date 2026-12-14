# An upper bound for $1/\log p_n$ with $P_6$

Let $p_n$ denote the $n$th prime, so that $p_1 = 2$, and let $P_5(x) = 3x^2 - 6x + 5.2$ and
$P_6(x) = x^3 - 6x^2 + 11.4x - 4.2$. For every integer $n \ge 2$,

$$
\frac{1}{\log p_n} \le \frac{1}{\log n} - \frac{\log\log n}{\log^2 n}
+ \frac{(\log\log n)^2 - \log\log n + 1}{\log^2 n \log p_n}
+ \frac{P_5(\log\log n)}{2\log^3 n \log p_n} - \frac{P_6(\log\log n)}{2\log^4 n \log p_n}.
$$

## Depends on

All terminology is defined in the statement.

## Proof depends on

The proof is specified under Expansion.

## Expansion

This node is still to be broken down. Axler says that this follows from the preceding upper bound
(Proposition `prop204`, lines 298–313) and gives no proof, referring to his thesis (C. Axler,
*Über die Primzahl-Zählfunktion, die $n$-te Primzahl und verallgemeinerte
Ramanujan-Primzahlen*, Ph.D. thesis, Düsseldorf, 2013, Korollar 2.21). A good expansion gives the
argument.

## Sources

- Christian Axler, "New Estimates for the nth Prime Number," Journal of Integer Sequences 22 (2019), Article 19.4.2, Corollary `kor206`, with $P_5, P_6$ from lines 290–296, lines 315–339 of the published LaTeX source on the journal's site, https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex.
