# Nonnegativity of $H_3$

Let $p_n$ denote the $n$th prime, so that $p_1 = 2$, let $M_0 = 234057667276344608$, which is
$\pi(10^{19}) + 1$, and for an integer $n \ge 3$ write $w = \log\log n$, $y = \log n$ and
$z = \log p_n$. Let $P_5(x) = 3x^2 - 6x + 5.2$ and

$$
H_3(n) = \frac{1.11\,w}{y^3 z} - \frac{3.15\,P_5(w)}{2y^3 z^2} - \frac{12.85(w^2 - w + 1)}{y^3 z^2}.
$$

Then $H_3(n) \ge 0$ for every integer $n \ge M_0$.

## Depends on

All terminology is defined in the statement.

## Proof depends on

- [A lower bound for the derivative of $\Phi$](phi-derivative-lower-bound.md)
- [A lower bound for $\Phi$](phi-lower-bound.md)
- [$\Phi(\log\log n)$ is at most $\log p_n$](phi-of-log-log-from-dusarts-bound.md)

## Sources

- Christian Axler, "New Estimates for the nth Prime Number," Journal of Integer Sequences 22 (2019), Article 19.4.2, Proposition `prop706` with its proof, lines 1186–1194, with $H_3$ and $B_3$ from lines 744–748 and 908–913 of the published LaTeX source on the journal's site, https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex.
