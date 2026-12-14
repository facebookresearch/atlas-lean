# Nonnegativity of $H_5$

Let $p_n$ denote the $n$th prime, so that $p_1 = 2$, let $M_0 = 234057667276344608$, which is
$\pi(10^{19}) + 1$, and for an integer $n \ge 3$ write $w = \log\log n$, $y = \log n$ and
$z = \log p_n$. Let $P_5(x) = 3x^2 - 6x + 5.2$, $P_6(x) = x^3 - 6x^2 + 11.4x - 4.2$ and

$$
H_5(n) = \frac{1.993\,w}{y^3 z} + \frac{P_6(w) - 3.15\,P_5(w)}{2y^4 z}
- \frac{12.85(w^2 - w + 1)}{y^4 z} - \frac{(w^2 - w + 1)^2}{y^4 z}.
$$

Then $H_5(n) \ge 0$ for every integer $n \ge M_0$.

## Depends on

All terminology is defined in the statement.

## Remarks

Every term of $H_5(n)$ carries the factor $1/z$, so Axler's proof reduces the claim to the
nonnegativity of an explicit function of $w$ for $w \ge \log\log M_0$, which he shows from the
signs of its derivatives.

## Sources

- Christian Axler, "New Estimates for the nth Prime Number," Journal of Integer Sequences 22 (2019), Article 19.4.2, Proposition `prop708` with its proof, lines 1206–1214, with $H_5$ and $B_5$ from lines 744–750 and 908–913 of the published LaTeX source on the journal's site, https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex.
