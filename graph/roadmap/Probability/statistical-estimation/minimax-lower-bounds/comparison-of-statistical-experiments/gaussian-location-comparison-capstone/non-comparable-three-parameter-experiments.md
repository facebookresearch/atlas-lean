# Non-comparable binomial experiments

Blackwell's informativeness preorder is not total: in a $2 \times 2$ table problem, two of the natural binomial experiments are, in general, not comparable.

Let $H$ and $S$ be two characteristics whose proportions $h, s \in (0, 1)$ in a population are known, and suppose that the proportion of individuals with both characteristics is either $hs$ or a definite alternative $c$, so that the parameter takes two values. A binomial experiment on these two parameter values is a vector $a = (a_1, a_2)$ with $0 \le a_i \le 1$, where $a_i$ is the probability of the outcome $1$ under the $i$-th value. Selecting an individual at random from $S$ and observing whether it has $H$ is the binomial experiment $a_S = (h, c/s)$; selecting an individual at random from non-$S$ is $a_{CS} = (h, (h - c)/(1 - s))$. Suppose that $h$ is the smallest of the four numbers $h$, $s$, $1 - h$, $1 - s$. Then $a_S$ and $a_{CS}$ are not comparable in Blackwell's order unless $h = s$ or $h = 1 - s$.

## Proof sketch

For a binomial experiment $a = (a_1, a_2)$ put $d = (a_1 + a_2)/2$, $p_1(a) = a_1 / 2d$ and $p_2(a) = (1 - a_1)/2(1 - d)$. For two binomial experiments $a$ and $b$, $a$ is more informative than $b$ if and only if $\min[p_1(a), p_2(a)] \le \min[p_1(b), p_2(b)]$ and $\max[p_1(a), p_2(a)] \ge \max[p_1(b), p_2(b)]$. Computing $p_1$ and $p_2$ for both experiments and applying this criterion gives the conclusion. For instance, $a_S$ is more informative than $a_{CS}$ exactly when $s \le h$ and $s + h \le 1$, which together with $h \le s$ forces $h = s$.

## Depends on

- [Blackwell informativeness preorder](../blackwell-sherman-stein-randomization/blackwell-informativeness-preorder.md)

## Proof depends on

- [Blackwell–Sherman–Stein randomization theorem](../blackwell-sherman-stein-randomization/blackwell-sherman-stein-theorem.md)

## Sources

- D. Blackwell, "Comparison of experiments", *Proceedings of the Second Berkeley Symposium on Mathematical Statistics and Probability*, University of California Press, 1951, 93–102, Section 8, [Project Euclid](https://projecteuclid.org/ebooks/berkeley-symposium-on-mathematical-statistics-and-probability/Proceedings-of-the-Second-Berkeley-Symposium-on-Mathematical-Statistics-and-Probability/chapter/Comparison-of-Experiments/bsmsp/1200500222).
