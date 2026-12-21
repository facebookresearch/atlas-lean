# The inductive error estimate for sums of small-bias samples

Let $f$ be a sign table on $n$ bits. Suppose a first finite nonempty uniform seed produces
a word $Z$ whose expectation on each test $x\mapsto f(xu)f(xv)$ differs from uniform by
at most $\eta\ge0$, for every pair of shifts $u,v$. Products of words multiply their signs
coordinatewise. A second, independent finite nonempty uniform seed produces $Y$ with all
nonempty parity biases at most $\varepsilon\ge0$. If $\varepsilon^2\le\eta$, then the mean
of $f(ZY)$ differs from its uniform mean by at most $3\sqrt\eta$. This is the induction
step that passes from fooling translated derivatives to fooling the next degree.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, The proof of Viola’s theorem, pp. 161–163, passes from fooled translated differences to the next binary degree using convolution powers of a small-bias density. The one-step inequality under the separately supplied translated-product and parity error hypotheses is proved here.
