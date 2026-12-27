# Tail mass of the completed-path law

Let $S$ be a finite set with decidable equality, $i \in S$, $q : S \to \mathbb{R}$
and $Q : S \times S \to \mathbb{R}$ with $Q(x,y) \ge 0$. Suppose that for some
real $c < 1$ and every $x \in S$,

$$
q(x)+\sum_{y\in S}Q(x,y)=1, \qquad \sum_{y\in S}Q(x,y)\le c.
$$

Write $p_i(\ell)$ for the path weight from $i$ of a finite list
$\ell$ of states: zero unless the list starts at $i$, and otherwise the product of its
transition weights from $Q$ times $q$ at its last state. For any integer $n\ge 0$,
the total mass of lists with more than $n$ states equals the survival mass at level $n$:

$$
\sum_{\ell:\,|\ell|>n}p_i(\ell)
=\sum_{x_0=i,\,x_1,\ldots,x_n\in S}\prod_{k=0}^{n-1}Q(x_k,x_{k+1}).
$$

The equality is in the extended nonnegative reals, with the real sum on the right
converted by taking its nonnegative part. The list length $|\ell|$ counts the start,
so the event includes paths with exactly $n$ transitions. For $n=0$ the product is $1$.
