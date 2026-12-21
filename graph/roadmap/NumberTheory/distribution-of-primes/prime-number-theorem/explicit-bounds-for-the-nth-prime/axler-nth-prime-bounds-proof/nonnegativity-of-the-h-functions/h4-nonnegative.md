# Nonnegativity of $H_4$

Let $p_n$ denote the $n$th prime, so that $p_1 = 2$, let $M_0 = 234057667276344608$, which is
$\pi(10^{19}) + 1$, and for an integer $n \ge 3$ write $w = \log\log n$, $y = \log n$ and
$z = \log p_n$. Let $P_5(x) = 3x^2 - 6x + 5.2$, $P_6(x) = x^3 - 6x^2 + 11.4x - 4.2$ and

$$
H_4(n) = \frac{0.023\,w}{y^3 z} + \frac{3.15\,P_6(w) - 12.85\,P_5(w)}{2y^4 z^2}.
$$

Then $H_4(n) \ge 0$ for every integer $n \ge M_0$.

## Depends on

All terminology is defined in the statement.

## Proof depends on

- [A lower bound for the derivative of $\Phi$](phi-derivative-lower-bound.md)
- [A lower bound for $\Phi$](phi-lower-bound.md)
- [$\Phi(\log\log n)$ is at most $\log p_n$](phi-of-log-log-from-dusarts-bound.md)

## Sources

- Christian Axler, "New Estimates for the nth Prime Number," Journal of Integer Sequences 22 (2019), Article 19.4.2, Proposition `prop707` with its proof, lines 1196–1204, with $H_4$ and $B_4$ from lines 744–749 and 908–913 of the published LaTeX source on the journal's site, https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex.
