# $\Sigma^1_n$-hardness under injective reductions

Let $n\in\mathbb N$ and $P\subseteq\mathbb N$. The set $P$ is **$\Sigma^1_n$-hard** if every set $Q$ in
[$\Sigma^1_n$](is-analytical-sigma.md) is $1$-reducible to $P$: for each such $Q$ there is a total computable injection
$f:\mathbb N\to\mathbb N$ such that $x\in Q$ if and only if $f(x)\in P$ for every $x\in\mathbb N$.
There is no membership requirement on $P$.
