# Bourbaki–Witt theorem

Let $P$ be a nonempty partially ordered type with a least upper bound for each nonempty chain. If a function $f:P\to P$ satisfies $x\le f(x)$ for every $x$, then some $y$ satisfies $f(y)=y$.

## Idea

Start at any point. The smallest set containing it and closed under $f$ and under suprema of nonempty chains is itself a chain. Its supremum $s$ belongs to this set, so $f(s)$ belongs too and is at most $s$. Inflationarity gives the reverse inequality, hence $f(s)=s$.

## Statements

- [Bourbaki–Witt theorem (`ChainCompletePartialOrder.nonempty_fixedPoints_of_inflationary`)](bourbaki-witt-theorem.md).
