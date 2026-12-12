# A repeated one-sided significance test rejects with probability one

Let $X_0, X_1, \dots$
be independent, identically distributed, measurable real random variables on a probability space
with $\mathbb{E}[X_0^2] < \infty$, $\mathbb{E}[X_0] = 0$ and $\operatorname{Var}(X_0) > 0$, and
let $S_n = X_0 + \dots + X_{n-1}$. Then for every real $z$, the event that $z < S_n / \sqrt{n}$
for some $n \ge 1$ has probability $1$.

## Sources

- H. Robbins, Some aspects of the sequential design of experiments, Bull. Amer. Math. Soc. 58(5) (1952), 527–535; read in the Project Euclid copy <https://projecteuclid.org/journals/bulletin-of-the-american-mathematical-society/volume-58/issue-5/Some-aspects-of-the-sequential-design-of-experiments/bams/1183517370.pdf>, Section 4, p. 534 (states, as a consequence of the law of the iterated logarithm, for independent normal observations with mean $0$ and variance $1$, that an experimenter who samples until $S_n > a n^{1/2}$ is sure to reach such an $n$, with probability $1$, however large the constant $a$); the source does not state the case of other laws or variances.
