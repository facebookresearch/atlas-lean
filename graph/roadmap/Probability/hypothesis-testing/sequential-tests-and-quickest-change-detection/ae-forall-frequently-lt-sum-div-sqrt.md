# Normalized sums of i.i.d. variables exceed every level infinitely often

Let
$X_0, X_1, \dots$ be independent, identically distributed, measurable real random variables on a
probability space with $\mathbb{E}[X_0^2] < \infty$, $\mathbb{E}[X_0] = 0$ and
$\operatorname{Var}(X_0) > 0$, and let $S_n = X_0 + \dots + X_{n-1}$. Then almost surely, for
every real $z$, the inequality $z < S_n / \sqrt{n}$ holds for infinitely many $n$.

## Sources

- R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019, <https://doi.org/10.1017/9781108591034>; read in the author's version 5 of January 11, 2019, <https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf>, Exercise 3.4.2(a), p. 147 (states $\limsup_{n \to \infty} S_n / \sqrt{n} = \infty$ almost surely for i.i.d. $X_1, X_2, \dots$ with $\mathbb{E} X_i = 0$ and $0 < \operatorname{var}(X_i) < \infty$, where $S_n = X_1 + \dots + X_n$).
- H. Robbins, Some aspects of the sequential design of experiments, Bull. Amer. Math. Soc. 58(5) (1952), 527–535; read in the Project Euclid copy <https://projecteuclid.org/journals/bulletin-of-the-american-mathematical-society/volume-58/issue-5/Some-aspects-of-the-sequential-design-of-experiments/bams/1183517370.pdf>, Section 4, p. 534 (states, as a consequence of the law of the iterated logarithm, for independent normal observations with mean $0$ and variance $1$, that with probability $1$ the inequality $S_n > a n^{1/2}$ holds for infinitely many $n$, however large the constant $a$).
