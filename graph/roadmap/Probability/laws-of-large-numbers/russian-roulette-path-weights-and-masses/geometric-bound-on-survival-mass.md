# Geometric bound on survival mass

Let $S$ be a finite set with decidable equality and $i\in S$. Let
$Q:S\times S\to\mathbb{R}$ be nonnegative and let $c$ be a real number such that
$\sum_{y\in S}Q(x,y)\le c$ for every $x\in S$. For each integer $n\ge 0$, the
survival mass from $i$ satisfies

$$
\sum_{x_0=i,\,x_1,\ldots,x_n\in S}\prod_{k=0}^{n-1}Q(x_k,x_{k+1}) \le c^n.
$$

The bound does not require $c<1$. At $n=0$ the only path is $(i)$, with empty
product $1$, and $c^0=1$ even when $c=0$.
