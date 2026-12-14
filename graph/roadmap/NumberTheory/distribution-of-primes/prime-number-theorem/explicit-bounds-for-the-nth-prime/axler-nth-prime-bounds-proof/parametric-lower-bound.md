# Axler's parametric lower bound for the $n$th prime

Let $p_n$ denote the $n$th prime, so that $p_1 = 2$, and for an integer $n \ge 3$ write
$w = \log\log n$, $y = \log n$ and $z = \log p_n$. Let
$P_5(x) = 3x^2 - 6x + 5.2$,
$P_6(x) = x^3 - 6x^2 + 11.4x - 4.2$,
$P_7(x) = 2x^3 - 7.2x^2 + 8.4x - 4.41$,
$P_9(x) = P_5(x) + 6.3(x^2 - x + 1)$,
$P_{10}(x) = (x^2 - x + 1)P_9(x) + (x^2 - x + 1)P_5(x) - 3.15P_6(x) - P_7(x) + 12.85P_5(x)$,
$P_{11}(x) = 3.15P_7(x) + 12.85P_6(x)$ and
$P_{12}(x) = 2(x^2 - x + 1)P_6(x) - P_5(x)P_9(x)$. Fix the following data.

Let $A_0$ be a real number with $0.75 \le A_0 < 1$, and $N_0$ a positive integer such that
$\log n - A_0 \log p_n \ge 0$ for every $n \ge N_0$.

Let $B_1, \ldots, B_{10}$ be positive real numbers with $B_6 + B_7 + B_8 + B_9 + B_{10} \le 3.15$,
and let

$$
\begin{aligned}
H_1(n) &= \frac{B_1 w}{y^3 z} - \frac{P_{10}(w)}{2y^5 z} + \frac{P_{11}(w)}{2y^5 z^2}
+ \frac{P_{12}(w)}{4y^6 z} + \frac{12.85\,P_6(w)}{2y^4 z^3}, \\
H_2(n) &= \frac{B_2 w}{y^3 z} + \frac{12.85\,w}{y^2 z^2} - \frac{71.3}{z^4}, \\
H_3(n) &= \frac{B_3 w}{y^3 z} - \frac{3.15\,P_5(w)}{2y^3 z^2} - \frac{12.85(w^2 - w + 1)}{y^3 z^2}, \\
H_4(n) &= \frac{B_4 w}{y^3 z} + \frac{3.15\,P_6(w) - 12.85\,P_5(w)}{2y^4 z^2}, \\
H_5(n) &= \frac{B_5 w}{y^3 z} + \frac{P_6(w) - 3.15\,P_5(w)}{2y^4 z}
- \frac{12.85(w^2 - w + 1)}{y^4 z} - \frac{(w^2 - w + 1)^2}{y^4 z}, \\
H_6(n) &= \frac{B_6 w}{y^2 z} + \frac{(12.85 - B_1 - B_2 - B_3 - B_4 - B_5)w}{y^3 z}
- \frac{3.15(w^2 - w + 1)}{y^2 z^2}, \\
H_7(n) &= \frac{B_7 w}{y^2 z} - \frac{12.85\,P_5(w)}{2y^3 z^3}, \qquad
H_8(n) = \frac{B_8 w}{y^2 z} - \frac{12.85(w^2 - w + 1)}{y^2 z^3}, \\
H_9(n) &= \frac{B_9 w}{y^2 z} - \frac{463.2275}{z^5}, \qquad
H_{10}(n) = \frac{B_{10} w}{y^2 z} - \frac{4585}{z^6}.
\end{aligned}
$$

Let $K_1$ be a positive integer such that $H_i(n) \ge 0$ for $1 \le i \le 10$ and every
$n \ge K_1$.

Let $a_1$ be a function on the integers $n \ge 2$, and $K_2$ a positive integer such that for every
$n \ge K_2$ we have $a_1(n) > -w^2 + 6w$,
$0 \le \frac{w - 1}{y} + \frac{w - 2}{y^2} - \frac{w^2 - 6w + a_1(n)}{2y^3} \le 1$ and
$p_n > n\left(y + w - 1 + \frac{w - 2}{y} - \frac{w^2 - 6w + a_1(n)}{2y^2}\right)$.

Let

$$
\begin{aligned}
G_1(x) = {} & \frac{3.15x}{e^{3x}} - \frac{12.85}{e^{3x}} + \frac{12.85x}{e^{4x}}
- \frac{x^2 - x + 1}{e^{3x}} + \frac{(x^2 - x + 1)x}{e^{4x}} - \frac{P_9(x)}{2e^{4x}}
+ \frac{P_9(x)\,x}{2e^{5x}} \\
& + \frac{(x - 1)^2}{2e^{2x}} - \frac{x^2 - 6x}{2e^{3x}}
- \sum_{k=2}^{4} \frac{(-1)^k}{k}\left(\frac{x - 1}{e^x} + \frac{x - 2}{e^{2x}}\right)^k
+ \frac{(x - 2)^4}{4e^{8x}}
\end{aligned}
$$

and

$$
b_1(n) = 11.3 - 2\,G_1(w)\,y^2 + \frac{a_1(n)}{y}
- \frac{2A_0\bigl(3.15 - (B_6 + B_7 + B_8 + B_9 + B_{10})\bigr)w}{y}.
$$

Then for every integer $n \ge \max\{N_0, K_1, K_2, 3520\}$,

$$
p_n > n\left(y + w - 1 + \frac{w - 2}{y} - \frac{w^2 - 6w + b_1(n)}{2y^2}\right).
$$

## Depends on

All terminology is defined in the statement.

## Proof depends on

- [An upper bound for $1/\log p_n$](reciprocal-log-nth-prime-upper-bound.md)
- [An upper bound for $1/\log p_n$ with $P_6$ and $P_7$](reciprocal-log-nth-prime-upper-bound-with-p6-p7.md)
- [An upper bound for $1/\log p_n$ with $P_6$](reciprocal-log-nth-prime-upper-bound-with-p6.md)
- [Auxiliary inequalities for Axler's lower bound](auxiliary-inequalities-for-the-lower-bound.md)

The other inputs are specified under Expansion.

## Expansion

This node is still to be broken down. Axler's proof starts from a lower bound for $p_n$ that he
derives from an estimate for the prime-counting function in his earlier paper (C. Axler, "New
estimates for some functions defined over primes", *Integers* 18 (2018), Paper A52, Theorem 2):
for the $n$ of the statement,

$$
p_n > n\left(z - 1 - \frac{1}{z} - \frac{3.15}{z^2} - \frac{12.85}{z^3} - \frac{71.3}{z^4}
- \frac{463.2275}{z^5} - \frac{4585}{z^6}\right)
$$

(Axler's (5.6), lines 808–812), a cited input. Main's page for Axler's later bounds for
Chebyshev's function, "Axler's four bounds for Chebyshev's theta function"
(`explicit-bounds-for-the-prime-counting-function/abs-theta-sub-lt-axler-four-bounds.md`),
records that those bounds "are re-established after the correction of Faber and Kadiri's
bounds"; whether the 2018 Theorem 2 is affected is not settled here. The proof also uses that
$P_8(\log\log x) \ge 0$ for every $x \ge 3$ and $P_7(\log\log x) \ge 0$ for every $x \ge 3520$,
where $P_8(x) = x^3 - 4.2x^2 + 4.41x$, which Axler states without argument (line 826). A good
expansion states the 2018 estimate and proves the two sign conditions.

## Sources

- Christian Axler, "New Estimates for the nth Prime Number," Journal of Integer Sequences 22 (2019), Article 19.4.2, Proposition `prop401` and its proof, with $P_9, \ldots, P_{12}$, $B_1, \ldots, B_{10}$, $H_1, \ldots, H_{10}$, $K_1$, $a_1$, $K_2$, $G_1$ and $b_1$ from lines 733–781, $A_0$ and $N_0$ from lines 343–348, lines 784–897 of the published LaTeX source on the journal's site, https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex.
