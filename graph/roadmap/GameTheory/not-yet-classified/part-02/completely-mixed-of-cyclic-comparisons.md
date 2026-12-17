# Cyclic comparisons certify complete mixing

In a two-player zero-sum game on a
nonempty square real payoff matrix $A$ with $N$ rows, all indices are taken modulo $N$.
Suppose four offsets $p,q,r,s$ have sum coprime to $N$. Moving from column $j$ to $j+p$
strictly increases the row payoff in every row $i$ except possibly when $j=i+q$; moving
from row $i$ to $i+r$ strictly decreases it in every column $j$ except possibly when
$i=j+s$. Then every maximin row lottery and every minimax column lottery gives positive
probability to every one of its actions. Optimality here means maximizing the guaranteed
payoff, or minimizing the opponent's attainable payoff, respectively.

## Sources

- A. J. Goldman, [*Recognition of Completely Mixed Games*](https://nvlpubs.nist.gov/nistpubs/jres/67B/jresv67Bn1p23_A1b.pdf), Journal of Research of the National Bureau of Standards 67B (1963), §3, Theorem 2.
