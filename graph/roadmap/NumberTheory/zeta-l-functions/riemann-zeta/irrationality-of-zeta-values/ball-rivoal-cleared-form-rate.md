# Exact exponential rate after Ball–Rivoal denominator clearing

Fix an odd integer $a\ge 3$ and an integer $r$ with $1\le r<a/2$. For every positive integer $m$, let $d_m=\operatorname{lcm}(1,\ldots,m)$, the least common multiple of the positive integers at most $m$. In Rivoal’s normalization, set

$$
S_m(1)=(m!)^{a-2r}\sum_{k=0}^{\infty}\frac{(k-rm+1)_{rm}(k+m+2)_{rm}}{((k+1)_{m+1})^a}.
$$

Here $(x)_j=\prod_{h=0}^{j-1}(x+h)$ for integers $j\ge 0$, with the empty product equal to $1$, and $\log$ denotes the natural logarithm. The limit $s_{r,a}=\lim_{m\to\infty}|S_m(1)|^{1/m}$ exists and belongs to $(0,\infty)$. For each positive integer $n$, the value $\ell_n=d_{2n}^aS_{2n}(1)$ is positive, and

$$
\lim_{n\to\infty}\frac{\log|\ell_n|}{n}=2(a+\log s_{r,a}).
$$

In particular, if $e^a s_{r,a}<1$, then $\lim_{n\to\infty}|\ell_n|^{1/n}=(e^a s_{r,a})^2\in(0,1)$.

## Depends on

- [Ball–Rivoal very-well-poised hypergeometric series](hypergeometric-linear-forms/ball-rivoal-well-poised-series.md)

## Proof depends on

- [Asymptotic decay of the Ball–Rivoal hypergeometric series](hypergeometric-linear-forms/ball-rivoal-saddle-point-asymptotics.md)
- [Prime-number-theorem asymptotic for $\operatorname{lcm}(1, \dots, n)$](../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/log-lcm-upto-asymptotic.md)

## Sources

- T. Rivoal, “La fonction zêta de Riemann prend une infinité de valeurs irrationnelles aux entiers impairs,” C. R. Acad. Sci. Paris Sér. I Math. 331 (2000), 267–270, arXiv:math/0008051v1, §1 (series definition), §2, Lemma 3 (p. 3), and §3 (p. 4, the cleared forms and the choice of α).
