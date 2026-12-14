# Axler's parametric upper bound for the $n$th prime

Let $p_n$ denote the $n$th prime, so that $p_1 = 2$, and for an integer $n \ge 3$ write
$w = \log\log n$, $y = \log n$ and $z = \log p_n$. Let $P_1(x) = 3x^2 - 6x + 5$ and
$P_2(x) = 5x^3 - 24x^2 + 39x - 14$. Fix the following data.

- A real number $A_0$ with $0.75 \le A_0 < 1$, and a positive integer $N_0$ such that
  $\log n - A_0 \log p_n \ge 0$ for every $n \ge N_0$.
- A real number $A_1$ with $0 < A_1 \le 458.7275$, and a positive integer $N_1$ such that
  $F_1(n) \ge 0$ for every $n \ge N_1$, where

  $$
  \begin{aligned}
  F_1(n) = {} & \frac{A_1}{z^5} + \frac{(w^2 - 3.85w + 14.15)(w^2 - w + 1)}{y^4 z}
  + \frac{2.85\,P_1(w)}{2y^3 z^2} + \frac{2.85\,P_1(w)}{2y^4 z} \\
  & + \left(\frac{13.15(w^2 - w + 1)}{y^2 z^2} - \frac{70.7\,w}{y^2 z^2}\right)
  \left(\frac{1}{y} + \frac{1}{z}\right) - \frac{P_2(w)}{6y^4 z}.
  \end{aligned}
  $$

- A function $a_0$ on the integers $n \ge 2$ with $a_0(n) \ge -w^2 + 6w$, and a positive integer
  $N_2$ such that for every $n \ge N_2$
  $-1 < \frac{w - 1}{y} + \frac{w - 2}{y^2} - \frac{w^2 - 6w + a_0(n)}{2y^3} \le 1$,
  $\frac{w - 2}{y^2} - \frac{w^2 - 6w + a_0(n)}{2y^3} \ge 0$ and
  $p_n < n\left(y + w - 1 + \frac{w - 2}{y} - \frac{w^2 - 6w + a_0(n)}{2y^2}\right)$.

Put $A_2 = (458.7275 - A_1)A_0^5$ and $A_3 = 3428.7225\,A_0^6$, let

$$
\begin{aligned}
G_0(x) = {} & \frac{2x^3 - 21x^2 + 82.2x - 98.9}{6e^{3x}} - \frac{x^4 - 14x^3 + 53.4x^2 - 100.6x + 17}{4e^{4x}} \\
& + \frac{2x^5 - 10x^4 + 35x^3 - 110x^2 + 150x - 42}{10e^{5x}} - \frac{3x^4 - 44x^3 + 156x^2 - 96x + 64}{24e^{6x}},
\end{aligned}
$$

and let

$$
\begin{aligned}
b_0(n) = {} & 10.7 + \frac{2A_2}{y^3} + \frac{2A_3}{y^4}
+ \frac{a_0(n)}{y}\left(1 - \frac{w - 1}{y} - \frac{w - 2}{y^2} + \frac{2w^2 - 12w + a_0(n)}{4y^3}\right)
- 2\,G_0(w)\,y^2 \\
& + \frac{A_0\bigl((5.7A_0 + 8.7)w^2 - (32A_0 + 38)w + 147.1A_0 + 10.7\bigr)}{y^2}
+ \frac{2 \cdot 70.7\,A_0^3(w^2 - w + 1)}{y^4} + \frac{2 \cdot 70.7\,A_0^4(w^2 - w + 1)}{y^4}.
\end{aligned}
$$

Then for every integer $n \ge \max\{N_0, N_1, N_2, 841424976\}$,

$$
p_n < n\left(y + w - 1 + \frac{w - 2}{y} - \frac{w^2 - 6w + b_0(n)}{2y^2}\right).
$$

## Depends on

All terminology is defined in the statement.

## Proof depends on

- [A lower bound for $1/\log p_n$](reciprocal-log-nth-prime-lower-bound.md)
- [A lower bound for $1/\log p_n$ for $n \ge 456914$](reciprocal-log-nth-prime-lower-bound-from-456914.md)
- [An auxiliary inequality for Axler's upper bound](auxiliary-inequality-for-the-upper-bound.md)

The other inputs are specified under Expansion.

## Expansion

This node is still to be broken down. Axler's proof starts from an upper bound for $p_n$ that he
derives from an estimate for the prime-counting function in his earlier paper (C. Axler, "New
estimates for some functions defined over primes", *Integers* 18 (2018), Paper A52, Theorem 3),
applied at $x = p_n$: for the $n$ of the statement,

$$
p_n < n\left(z - 1 - \frac{1}{z} - \frac{2.85}{z^2} - \frac{13.15}{z^3} - \frac{70.7}{z^4}
- \frac{458.7275}{z^5} - \frac{3428.7225}{z^6}\right)
$$

(Axler's (3.7), lines 413–417), a cited input. Main's page for Axler's later bounds for
Chebyshev's function, "Axler's four bounds for Chebyshev's theta function"
(`explicit-bounds-for-the-prime-counting-function/abs-theta-sub-lt-axler-four-bounds.md`),
records that those bounds "are re-established after the correction of Faber and Kadiri's
bounds"; whether the 2018 Theorem 3 is affected is not settled here. The proof also uses the
inequality $\frac{P_1(w)}{2y} - \frac{P_2(w)}{6y^2} \ge 0$ for every $n \ge 3$, which Axler
states without argument (his (2.2), lines 283–286). A good expansion states the 2018 estimate and
proves (2.2).

## Sources

- Christian Axler, "New Estimates for the nth Prime Number," Journal of Integer Sequences 22 (2019), Article 19.4.2, Proposition `prop301` and its proof, with the data $A_0, \ldots, A_3$, $F_1$, $a_0$, $N_0, N_1, N_2$, $G_0$ and $b_0$ from lines 343–390, lines 393–522 of the published LaTeX source on the journal's site, https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex.
