# The interval of values for a one-step additive extension

Let $(S,+,0)$ be a commutative monoid, $e\in S$ and $B$ the submonoid of elements bounded by positive integer multiples of $e$. Use the algebraic preorder of $S$: $x\le y$ means $x+z=y$ for some $z\in S$.

Suppose $T\subseteq B$ is a submonoid containing $e$ and $f:T\to[0,\infty)$ is additive with $f(e)=1$. Require $f(x)\le f(y)$ whenever $x,y\in T$ and $x\le y$ in $S$, even when the witness $z$ lies outside $T$.

For $a\in B$, form the following bounds in $\mathbb R$, with ordinary real subtraction:

$$
\begin{aligned}
L &= \sup\left\{\frac{f(u)-f(v)}{m}: u,v\in T,\ m\in\mathbb Z_{>0},\ u\le v+ma\right\},\\
U &= \inf\left\{\frac{f(u)-f(v)}{m}: u,v\in T,\ m\in\mathbb Z_{>0},\ v+ma\le u\right\}.
\end{aligned}
$$

Both bounds are finite and $0\le L\le U$. If $a\in T$, then $L=U=f(a)$. The values $g(a)$ attained by additive extensions $g:T+\mathbb N a\to[0,\infty)$ of $f$ that are monotone for the preorder of $S$ form exactly the closed interval $[L,U]$. Here $T+\mathbb N a=\{t+na:t\in T,\ n\in\mathbb N\}$, with $0\in\mathbb N$.

## Depends on

- [The cancellation quotient of the bounded submonoid](bounded-submonoid-cancellation.md)
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)
- [Greatest lower bound of a subset](../../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md)

## Proof depends on

- [Supremum and infimum of separated real sets](../../../../SetTheory/number-systems/order-completeness-of-the-real-line/separated-extrema.md)

## Sources

- Alfred Tarski, *Algebraische Fassung des Maßproblems*, Fund. Math. 31 (1938), [DOI 10.4064/fm-31-1-207-223](https://doi.org/10.4064/fm-31-1-207-223), §1, Definition 1.11, Theorems 1.17–1.18, 1.26 and 1.29–1.30, Corollary 1.43 and Theorem 1.56 (ICM scan, printed pp. 50–53 and 55, read 24 December 2026), with the larger system in Theorem 1.56 taken to be $T+\mathbb N a$.
