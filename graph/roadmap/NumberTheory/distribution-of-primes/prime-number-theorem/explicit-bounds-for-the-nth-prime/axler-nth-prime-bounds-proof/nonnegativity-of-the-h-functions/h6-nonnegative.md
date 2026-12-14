# Nonnegativity of $H_6$

Let $p_n$ denote the $n$th prime, so that $p_1 = 2$, let $M_0 = 234057667276344608$, which is
$\pi(10^{19}) + 1$, and for an integer $n \ge 3$ write $w = \log\log n$, $y = \log n$ and
$z = \log p_n$. Let

$$
H_6(n) = \frac{0.055\,w}{y^2 z} + \frac{6.571\,w}{y^3 z} - \frac{3.15(w^2 - w + 1)}{y^2 z^2}.
$$

Then $H_6(n) \ge 0$ for every integer $n \ge M_0$.

## Depends on

All terminology is defined in the statement.

## Proof depends on

- [A lower bound for the derivative of $\Phi$](phi-derivative-lower-bound.md)
- [A lower bound for $\Phi$](phi-lower-bound.md)
- [$\Phi(\log\log n)$ is at most $\log p_n$](phi-of-log-log-le-log-nth-prime.md)

## Remarks

The coefficient $6.571$ is Axler's $12.85 - B_1 - B_2 - B_3 - B_4 - B_5$ for the constants
$B_1, \ldots, B_5$ of the preceding steps. His proof checks an auxiliary function of $w$ on the
range $3.6 \le w \le 4.2$ with a computer, on 600 subintervals, and uses a derivative bound for
$w \ge 4.2$.

## Sources

- Christian Axler, "New Estimates for the nth Prime Number," Journal of Integer Sequences 22 (2019), Article 19.4.2, Proposition `prop709` with its proof, lines 1216–1235, with $H_6$ and $B_6$ from lines 744–751 and 908–913 of the published LaTeX source on the journal's site, https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex.
