# Convolution of the $m$-step Fibonacci numbers with consecutive sums of the $(m+2)$-step ones

Write $F^{(m)}_n$ for the Fibonacci $m$-step numbers ($F^{(m)}_0 = 0$,
$F^{(m)}_1 = 1$, and each later term is the sum of the $m$ terms before it, terms at negative
indices being $0$). For all natural numbers $m$ and $n$ with $n \ge m$ (at $m = 0$, $F^{(0)}_0 = 0$, $F^{(0)}_1 = 1$, and $F^{(0)}_j = 0$ for $j \ge 2$),

$$\sum_{j=0}^{n-m-1} F^{(m)}_j \bigl(F^{(m+2)}_{n-m-j} + F^{(m+2)}_{n-m-j-1}\bigr) =
F^{(m+2)}_n - F^{(m)}_n.$$

## Sources

- Robert Frontczak and Karol Gryszka, "General Convolution Sums Involving Fibonacci $m$-Step Numbers", Journal of Integer Sequences 27 (2024), Article 24.8.8, Corollary 4.

The source assumes $m \ge 1$; the case $m = 0$ is derived here.
