# Empirical Bernstein confidence sequence for the running conditional mean

On a filtered probability space let $X_i$ be observed at time $i+1$, with forecast $P_i$
known at time $i$, for $i=0,1,\ldots$. Both take values almost surely in $[a,b]$, with $a\lt b$.
Let $m_i$ be the conditional mean of $X_i$ given the information at time $i$, and set
$V_t=\sum_{i\lt t}(X_i-P_i)^2$. For a measurable sub-exponential uniform upper boundary $u$
of scale $b-a$ and crossing probability at most $\alpha$, with probability at least $1-2\alpha$,
$|\sum_{i\lt t}(X_i-m_i)/t|\lt u(V_t)/t$ simultaneously for every integer $t\geq1$.
This is the positive-width, measurable-boundary form on a fixed filtered probability space;
the target is the running average conditional mean, which need not be constant.

## Sources

- S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric, nonasymptotic confidence sequences*, Ann. Statist. 49(2), 1055–1080 (2021), DOI 10.1214/20-AOS1991, [publisher PDF](https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf), §4.1, Theorem 4, (4.1), p. 1069.
