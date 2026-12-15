# No partial recursive function selects an element outside a recursively enumerable set

Let $\varphi_n$ be the $n$th partial recursive function and $W_n$ its domain, for $n\in\mathbb{N}$. Fix $k\in\mathbb{N}$ with $k>0$. No partial recursive function $g:\mathbb{N}^{k+2}\to\mathbb{N}$ has the following property: for every $n,x_0,\ldots,x_k\in\mathbb{N}$ with

$$
|\{x_0,\ldots,x_k\}\cap W_n|\leq1,
$$

the computation $g(n,x_0,\ldots,x_k)$ halts and returns an element of $\{x_0,\ldots,x_k\}$ outside $W_n$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Define the enumeration of partial recursive functions $\varphi_n$ and their domains $W_n$ by Turing machines (Chiodo, arXiv:1002.2786v3, §2).
- Prove that every partial recursive $f:\mathbb{N}^{2}\to\mathbb{N}$ admits a recursive $s:\mathbb{N}\to\mathbb{N}$ with $f(n,m)=\varphi_{s(n)}(m)$ for all $n,m\in\mathbb{N}$ (used without proof in Chiodo, arXiv:1002.2786v3, §3, proof of Lemma 3.4).
- Prove that for every recursive $s:\mathbb{N}\to\mathbb{N}$ there exists $t\in\mathbb{N}$ with $\varphi_t=\varphi_{s(t)}$ (used without proof in Chiodo, arXiv:1002.2786v3, §3, proof of Lemma 3.4).

## Sources

- M. Chiodo, "Finding non-trivial elements and splittings in groups", Journal of Algebra 331 (2011), no. 1, 271–284, https://doi.org/10.1016/j.jalgebra.2010.12.013; arXiv:1002.2786v3 (Lemma 3.4 and its proof).
