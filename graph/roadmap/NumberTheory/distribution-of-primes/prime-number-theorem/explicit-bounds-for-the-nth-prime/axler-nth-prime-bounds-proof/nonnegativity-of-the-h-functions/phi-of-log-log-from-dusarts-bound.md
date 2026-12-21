# $\Phi(\log\log n)$ is at most $\log p_n$

For real $x \ge 1$ let
$\Phi(x) = e^x + x + \log\left(1 + \frac{x - 1}{e^x} + \frac{x - 2.1}{e^{2x}}\right)$, and let $p_n$
denote the $n$th prime, so that $p_1 = 2$. Then $\Phi(\log\log n) \le \log p_n$ for every integer
$n \ge 16$.

## Depends on

- [The $m$-th prime, counted from one](../../../../prime-gaps-short-intervals/bonse-s-inequality/prime-nth.md), for $p_n$
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md), for $\log$

## Proof depends on

- [Dusart's lower bound for the $n$th prime with constant $2.1$](../../dusart-nth-prime-lower-bound.md), used in the proof of Lemma 25.

## Remarks

The source's claims beyond the statement above. Axler states the inequality
$\Phi(\log\log n) \le \log p_n$ for every integer $n \ge 3$ (Lemma `lem704`, line 1161).

## Sources

- C. Axler, [*New Estimates for the $n$th Prime Number*](https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.pdf#page=26), Journal of Integer Sequences 22 (2019), Article 19.4.2, p. 26, Definition 22 for $\Phi$ and Lemma 25 with its proof for the comparison via (1.11) on p. 3. See lines 1132–1137 and 1160–1166 (`lem704`) of [the journal's LaTeX source](https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex).
