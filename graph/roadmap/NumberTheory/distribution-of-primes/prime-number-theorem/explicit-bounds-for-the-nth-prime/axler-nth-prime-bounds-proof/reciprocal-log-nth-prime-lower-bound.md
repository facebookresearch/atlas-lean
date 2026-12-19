# A lower bound for $1/\log p_n$

Let $p_n$ denote the $n$th prime, so that $p_1 = 2$, and let
$P_1(x) = 3x^2 - 6x + 5$,
$P_2(x) = 5x^3 - 24x^2 + 39x - 14$,
$P_3(x) = 7x^4 - 48x^3 + 120x^2 - 124x + 51$ and
$P_4(x) = 9x^5 - 80x^4 + 280x^3 - 480x^2 + 405x - 124$. For every integer $n \ge 688383$,

$$
\frac{1}{\log p_n} \ge \frac{1}{\log n} - \frac{\log\log n}{\log^2 n}
+ \frac{(\log\log n)^2 - \log\log n + 1}{\log^2 n \log p_n}
+ \frac{1}{\log p_n} \sum_{k=1}^{4} \frac{(-1)^{k+1} P_k(\log\log n)}{k(k+1)\log^{k+2} n}.
$$

## Depends on

All terminology is defined in the statement.

## Proof depends on

The proof is specified under Expansion.

## Expansion

This node is still to be broken down. Axler prints only a sketch and refers to his thesis
(C. Axler, *Über die Primzahl-Zählfunktion, die $n$-te Primzahl und verallgemeinerte
Ramanujan-Primzahlen*, Ph.D. thesis, Düsseldorf, 2013, Proposition 2.2) for the details. The
sketch combines an explicit upper bound for $p_n$ that he cites from Dusart, for every integer
$n \ge 688383$,
$p_n \le n\left(\log n + \log\log n - 1 + \frac{\log\log n - 2}{\log n}\right)$
(Axler's (1.10), lines 147–152, citing Dusart, *Ramanujan J.* 45 (2018), Proposition 5.15), with
the bound $\log(1 + x) \le \sum_{k=1}^{7} (-1)^{k+1} x^k / k$ for $x > -1$. A good expansion
gives the argument in full.

## Sources

- Christian Axler, "New Estimates for the nth Prime Number," Journal of Integer Sequences 22 (2019), Article 19.4.2, Proposition `prop201` and its proof sketch, with $P_1, \ldots, P_4$ from lines 236–242, lines 244–260 of the published LaTeX source on the journal's site, https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex.
