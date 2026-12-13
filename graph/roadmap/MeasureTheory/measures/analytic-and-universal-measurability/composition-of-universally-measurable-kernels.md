# Composition of universally measurable stochastic kernels

Let $n \ge 2$, let $X_1, \dots, X_n$ be Polish spaces and $Y_k = X_1 \times \cdots \times X_k$, let $p$ be a Borel probability measure on $X_1$, and for $1 \le k \le n - 1$ let $q_k(dx_{k+1} \mid y_k)$ be a [universally measurable stochastic kernel](universally-measurable-stochastic-kernels.md) on $X_{k+1}$ given $Y_k$. A universally measurable function is integrated against a Borel probability measure through the completion of that measure; for $f \ge 0$ the integral lies in $[0, \infty]$, and in general $\int f = \int f^+ - \int f^-$ with the convention $\infty - \infty = \infty$.

Then there is a unique Borel probability measure $r_n$ on $Y_n$ such that, for all Borel sets $A_k \subseteq X_k$,

$$r_n(A_1 \times \cdots \times A_n) = \int_{A_1} \int_{A_2} \cdots \int_{A_{n-1}} q_{n-1}(A_n \mid x_1, \dots, x_{n-1}) \, q_{n-2}(dx_{n-1} \mid x_1, \dots, x_{n-2}) \cdots q_1(dx_2 \mid x_1) \, p(dx_1),$$

each inner integral being a universally measurable function of the remaining variables. Moreover, for every universally measurable $f : Y_n \to [-\infty, \infty]$ with $\int f^+ \, dr_n < \infty$ or $\int f^- \, dr_n < \infty$,

$$\int f \, dr_n = \int_{X_1} \int_{X_2} \cdots \int_{X_n} f(x_1, \dots, x_n) \, q_{n-1}(dx_n \mid x_1, \dots, x_{n-1}) \cdots q_1(dx_2 \mid x_1) \, p(dx_1).$$

## Depends on

- [Universally measurable stochastic kernels](universally-measurable-stochastic-kernels.md)
- [Universal σ-algebra and universally measurable maps](universal-sigma-algebra.md)

## Proof depends on

- [Borel modifications of universally measurable functions](borel-modifications-of-universally-measurable-functions.md)
- [Dynkin's π–λ theorem](../../measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Proof route

The proof treats the case $n = 2$ and then proceeds by induction on $n$. For $n = 2$:

1. It replaces $q_1$ by a Borel-measurable kernel $\bar q_1$ with $\bar q_1(\cdot \mid x_1) = q_1(\cdot \mid x_1)$ for $p$-almost every $x_1$.
2. It defines $r_2$ on rectangles through $\bar q_1$, using the result for Borel kernels.
3. It shows that a universally measurable $f \ge 0$ agrees with a Borel function off an $r_2$-null Borel set $N$, and that $\bar q_1(N_{x_1} \mid x_1) = 0$ for $p$-almost every $x_1$. This lets the integral formula pass from Borel to universally measurable functions.
4. Uniqueness on rectangles follows from the π–λ theorem.

The proof also uses:

- the Borel modification of a universally measurable kernel, $q(dy \mid x) = q_p(dy \mid x)$ for $p$-almost every $x$ with $q_p$ Borel-measurable, together with the equivalence of universal measurability of $x \mapsto q(\cdot \mid x)$ with that of $x \mapsto q(B \mid x)$ for every Borel $B$ (B-S Lemma 7.28, which uses [Borel modifications of universally measurable functions](borel-modifications-of-universally-measurable-functions.md) and Propositions 7.24–7.26);
- the product of a Borel probability measure and a Borel-measurable kernel, with its iterated-integral formula (B-S Proposition 7.28; Mathlib's `MeasureTheory.Measure.compProd` and `MeasureTheory.Measure.lintegral_compProd` state it for measurable kernels, which requires identifying Borel-measurable kernels into $\mathcal P(Y)$ with measurable kernels, B-S Proposition 7.25);
- the universal measurability of sections of universally measurable functions and of $x \mapsto \int f(x, y) \, q(dy \mid x)$ for universally measurable $f$ and $q$ (B-S Lemma 7.29 and Proposition 7.46).

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.7, Proposition 7.45 and its proof (book pp. 175–176), finite products only. The source proves the universal measurability of the inner integrals in the course of the proof, through Lemma 7.29 and Proposition 7.46. The convention $\infty - \infty = \infty$ and $\int f = \int f^+ - \int f^-$ are the source's (Section 7.4.4, (42)–(43), book p. 139), and the integral of a universally measurable function through the completion of the measure is its definition in Section 7.7 (book p. 173, before Lemma 7.27). The source states the result for Borel spaces; this page states it for Polish spaces. The source also constructs a probability measure on the infinite product, which this page does not state.
