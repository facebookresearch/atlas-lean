# Bound for a weighted sum of the fluctuation

Let $q \ge 2$ be an integer, let $s_q(n)$
denote the sum of the base-$q$ digits of $n$, let $F$ be the Trollope–Delange fluctuation in base
$q$, and let $F_M = \sup_{t \in \mathbb{R}} |F(t)|$ (taken to be $0$ if $|F|$ is unbounded). For all real numbers $x$ and $y$ (the source assumes $x > 0$; under Mathlib's total real logarithm, the case $x \le 0$ is derived here),

$$
\sum_{n=1}^{\lfloor y \rfloor} \frac{s_q(n)}{n} \, F\left(\frac{\log(x/n)}{\log q}\right) \le
F_M \sum_{n=1}^{\lfloor y \rfloor} \frac{s_q(n)}{n}.
$$

## Sources

- Ka Lun Wong and Erdenebileg Erdenebat, *Asymptotics of Partial Sums of Dirichlet Convolutions of Digital Sum Functions in Arbitrary Bases*, INTEGERS 26 (2026), Article A43, Lemma 4.
