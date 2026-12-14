# Nonnegativity of $H_2$

Let $p_n$ denote the $n$th prime, so that $p_1 = 2$, let $M_0 = 234057667276344608$, which is
$\pi(10^{19}) + 1$, and for an integer $n \ge 3$ write $w = \log\log n$, $y = \log n$ and
$z = \log p_n$. Let

$$
H_2(n) = \frac{3.021\,w}{y^3 z} + \frac{12.85\,w}{y^2 z^2} - \frac{71.3}{z^4}.
$$

Then $H_2(n) \ge 0$ for every integer $n \ge M_0$.

## Depends on

All terminology is defined in the statement.

## Proof depends on

- [A lower bound for the derivative of $\Phi$](phi-derivative-lower-bound.md)
- [A lower bound for $\Phi$](phi-lower-bound.md)
- [$\Phi(\log\log n)$ is at most $\log p_n$](phi-of-log-log-le-log-nth-prime.md)

## Remarks

Axler shows that an auxiliary function of $w$, built from $\Phi$, is increasing for
$w \ge \log\log M_0$ through a lower bound for its derivative. One step on that path, the
nonnegativity of that lower bound, he states without details.

## Sources

- Christian Axler, "New Estimates for the nth Prime Number," Journal of Integer Sequences 22 (2019), Article 19.4.2, Proposition `prop705` with its proof, lines 1170–1184, with $H_2$ and $B_2$ from lines 744–747 and 908–913 of the published LaTeX source on the journal's site, https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex.
