# Axler's lower bound for the $n$th prime up to $\pi(10^{19})$

Let $p_n$ denote the $n$th prime, so that $p_1 = 2$. For every integer $n$ with
$2 \le n \le \pi(10^{19}) = 234057667276344607$,

$$
p_n > n\left(\log n + \log\log n - 1 + \frac{\log\log n - 2}{\log n}
- \frac{(\log\log n)^2 - 6\log\log n + 11.25}{2\log^2 n}\right).
$$

## Depends on

All terminology is defined in the statement.

## Proof depends on

The proof is specified under Expansion.

## Expansion

This node is still to be broken down. For $3273361096 \le n \le \pi(10^{19})$, Axler shows that
$x\bigl(\log x + \log\log x - 1 + \frac{\log\log x - 2}{\log x}
- \frac{(\log\log x)^2 - 6\log\log x + 11.25}{2\log^2 x}\bigr) < \operatorname{li}^{-1}(x)$
for $x \ge 3273361096$, by a monotonicity argument with a computer check on a short interval, and
then applies a lemma of Pomerance and Spicer (C. Pomerance and C. Spicer, "Proof of the Sheldon
conjecture", *Amer. Math. Monthly*, Lemma 7, cited by the source as to appear), a cited input.
He checks $2 \le n < 3273361096$ with a computer. A good expansion states the lemma of Pomerance
and Spicer.

## Sources

- Christian Axler, "New Estimates for the nth Prime Number," Journal of Integer Sequences 22 (2019), Article 19.4.2, Theorem `thm103` (lines 181–186) and its proof in Section 4, lines 667–728 of the published LaTeX source on the journal's site, https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.tex.
