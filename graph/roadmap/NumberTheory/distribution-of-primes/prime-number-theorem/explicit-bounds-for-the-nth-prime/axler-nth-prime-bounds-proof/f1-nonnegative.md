# Nonnegativity of $F_1$

Let $p_n$ denote the $n$th prime, so that $p_1 = 2$, let $P_1(x) = 3x^2 - 6x + 5$ and
$P_2(x) = 5x^3 - 24x^2 + 39x - 14$, and for an integer $n \ge 3$ write $w = \log\log n$. Let

$$
\begin{aligned}
F_1(n) = {} & \frac{155.32}{\log^5 p_n} + \frac{(w^2 - 3.85w + 14.15)(w^2 - w + 1)}{\log^4 n \log p_n}
+ \frac{2.85\,P_1(w)}{2\log^3 n \log^2 p_n} + \frac{2.85\,P_1(w)}{2\log^4 n \log p_n} \\
& + \left(\frac{13.15(w^2 - w + 1)}{\log^2 n \log^2 p_n} - \frac{70.7\,w}{\log^2 n \log^2 p_n}\right)
\left(\frac{1}{\log n} + \frac{1}{\log p_n}\right) - \frac{P_2(w)}{6\log^4 n \log p_n}.
\end{aligned}
$$

Then $F_1(n) \ge 0$ for every integer $n \ge 100720878$.

## Depends on

All terminology is defined in the statement.

## Proof depends on

- [$\log n \ge 0.87 \log p_n$ for large $n$](log-ge-eighty-seven-hundredths-log-nth-prime.md)
- [Rosser's lower bound for the $n$th prime](../rosser-nth-prime-lower-bound-zero-based.md), the
  source's (1.3)

## Remarks

This is Axler's $F_1$ with $A_1 = 155.32$. His proof treats $n \ge \exp(\exp(3.05))$ with
polynomial and derivative bounds and finishes the remaining $n$ by direct computation.

## Sources

- Christian Axler, "New Estimates for the nth Prime Number," Journal of Integer Sequences 22 (2019), Article 19.4.2, Lemma `lem304` and its proof, with $F_1$ from lines 349–357, lines 543–567 of the published LaTeX source on the journal's site, https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex.
