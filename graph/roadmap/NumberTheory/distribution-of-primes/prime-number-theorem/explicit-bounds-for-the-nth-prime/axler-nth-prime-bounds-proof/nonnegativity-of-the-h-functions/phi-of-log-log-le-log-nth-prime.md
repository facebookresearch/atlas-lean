# $\Phi(\log\log n)$ is at most $\log p_n$

For real $x \ge 1$ let
$\Phi(x) = e^x + x + \log\left(1 + \frac{x - 1}{e^x} + \frac{x - 2.1}{e^{2x}}\right)$, and let $p_n$
denote the $n$th prime, so that $p_1 = 2$. Then $\Phi(\log\log n) \le \log p_n$ for every integer
$n \ge 16$.

## Depends on

All terminology is defined in the statement.

## Proof depends on

The proof is specified under Expansion.

## Expansion

This node is still to be broken down. Axler says that the inequality follows directly from an
explicit lower bound for $p_n$ that he cites from Dusart: for every integer $n \ge 3$,
$p_n \ge n\left(\log n + \log\log n - 1 + \frac{\log\log n - 2.1}{\log n}\right)$
(Axler's (1.11), lines 153–155, citing Dusart, *Ramanujan J.* 45 (2018), Proposition 5.16).
A good expansion states Dusart's bound.

## Remarks

Axler states the lemma for $n \ge 3$. Since $\Phi$ is defined for $x \ge 1$, the statement above
takes the integers $n$ with $\log\log n \ge 1$, that is $n \ge 16$; the lemma is used only for
$n \ge \pi(10^{19}) + 1$.

## Sources

- Christian Axler, "New Estimates for the nth Prime Number," Journal of Integer Sequences 22 (2019), Article 19.4.2, Definition of $\Phi$ (lines 1132–1137) and Lemma `lem704` with its proof, lines 1160–1166 of https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex.
