# Amicable pairs and their members

For a positive integer $n$, let $\sigma(n)=\sum_{d\mid n}d$, where $d$ runs over positive divisors, let $s(n)=\sigma(n)-n$, and let $h(n)=\sigma(n)/n$. Thus $s(1)=0$.

An **amicable pair** is an unordered pair of distinct positive integers $\{a,b\}$ with $s(a)=b$ and $s(b)=a$. Equivalently, $\sigma(a)=\sigma(b)=a+b$. Write $\mathcal P$ for the set of all such pairs and $\mathcal A$ for the union of their members. A member $n$ of $\mathcal A$ determines its partner $n'=s(n)$ uniquely. In particular, $1$ has no partner, and a perfect number, for which $s(n)=n$, is not amicable.

For a pair $U=\{a,b\}$ in $\mathcal P$, write $w(U)=1/a+1/b$. For any family $\mathcal F\subseteq\mathcal P$, its reciprocal weight is the nonnegative sum $\sum_{U\in\mathcal F}w(U)$, interpreted before convergence is proved as the supremum of finite subsums. The same convention applies to sums indexed by individual amicable numbers.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of Computation 88 (2019), 1503–1526, §1 (p. 1503) for the definitions, §§3.2 and 3.4 (pp. 1511 and 1514) for the ratios and pair weights: <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
