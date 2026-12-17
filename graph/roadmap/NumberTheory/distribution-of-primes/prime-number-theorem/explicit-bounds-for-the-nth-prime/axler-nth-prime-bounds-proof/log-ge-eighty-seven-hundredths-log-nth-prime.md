# $\log n \ge 0.87 \log p_n$ for large $n$

Let $p_n$ denote the $n$th prime, so that $p_1 = 2$. For every integer $n \ge 1338564587$,
$\log n \ge 0.87 \log p_n$.

## Depends on

All terminology is defined in the statement.

## Proof depends on

The proof is specified under Expansion.

## Expansion

This node is still to be broken down. Axler derives the inequality for $n \ge \exp(\exp(3.046))$
from an explicit upper bound for $p_n$ that he cites from Dusart: for every integer
$n \ge 688383$,
$p_n \le n\left(\log n + \log\log n - 1 + \frac{\log\log n - 2}{\log n}\right)$
(Axler's (1.10), lines 147–152, citing Dusart, *Ramanujan J.* 45 (2018), Proposition 5.15),
together with a monotonicity argument for an auxiliary function of $\log\log n$. He checks the
remaining $n$ with a computer. A good expansion states Dusart's bound.

## Sources

- Christian Axler, "New Estimates for the nth Prime Number," Journal of Integer Sequences 22 (2019), Article 19.4.2, Lemma `lem303` and its proof, lines 527–541 of the published LaTeX source on the journal's site, https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex.
