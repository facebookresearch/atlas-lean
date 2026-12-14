# A lower bound for $1/\log p_n$ for $n \ge 456914$

Let $p_n$ denote the $n$th prime, so that $p_1 = 2$, and let $P_1(x) = 3x^2 - 6x + 5$ and
$P_2(x) = 5x^3 - 24x^2 + 39x - 14$. For every integer $n \ge 456914$,

$$
\frac{1}{\log p_n} \ge \frac{1}{\log n} - \frac{\log\log n}{\log^2 n}
+ \frac{(\log\log n)^2 - \log\log n + 1}{\log^2 n \log p_n}
+ \frac{P_1(\log\log n)}{2\log^3 n \log p_n} - \frac{P_2(\log\log n)}{6\log^4 n \log p_n}.
$$

## Depends on

All terminology is defined in the statement.

## Proof depends on

The proof is specified under Expansion.

## Expansion

This node is still to be broken down. Axler gives no proof and refers to his thesis
(C. Axler, *Über die Primzahl-Zählfunktion, die $n$-te Primzahl und verallgemeinerte
Ramanujan-Primzahlen*, Ph.D. thesis, Düsseldorf, 2013, Korollar 2.6). A good expansion gives the
argument.

## Sources

- Christian Axler, "New Estimates for the nth Prime Number," Journal of Integer Sequences 22 (2019), Article 19.4.2, Corollary `kor202`, lines 262–272 of the published LaTeX source on the journal's site, https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex.
