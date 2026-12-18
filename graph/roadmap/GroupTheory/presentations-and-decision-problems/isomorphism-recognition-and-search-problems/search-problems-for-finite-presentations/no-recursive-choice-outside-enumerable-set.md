# No partial recursive function selects an element outside a recursively enumerable set

Let $\varphi_n$ be the $n$th partial recursive function, given by $\varphi_n(k)=T_n(s_1^{\,k+1})$, where $T_n$ is the $n$th Turing machine with alphabet $\{s_0,s_1\}$ and $s_1^{\,k+1}$ is the tape carrying $k+1$ successive copies of $s_1$, and let $W_n$ be its domain, for $n\in\mathbb{N}$. Fix $k\in\mathbb{N}$ with $k>0$. No partial recursive function $g:\mathbb{N}^{k+2}\to\mathbb{N}$ has the following property: for every $n,x_0,\ldots,x_k\in\mathbb{N}$ with

$$
|\{x_0,\ldots,x_k\}\cap W_n|\leq1,
$$

the computation $g(n,x_0,\ldots,x_k)$ halts and returns an element of $\{x_0,\ldots,x_k\}$ outside $W_n$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Prove that every partial recursive $f:\mathbb{N}^{2}\to\mathbb{N}$ admits a recursive $s:\mathbb{N}\to\mathbb{N}$ with $f(n,m)=\varphi_{s(n)}(m)$ for all $n,m\in\mathbb{N}$ (used without proof in Chiodo, 2010, arXiv:1002.2786v3, §3, Theorem 3.1, citing H. Rogers Jr, *Theory of recursive functions and effective computability*, MIT Press, 1987, §1.8, Theorem V).
- Prove that for every recursive $s:\mathbb{N}\to\mathbb{N}$ there exists $t\in\mathbb{N}$ with $\varphi_t=\varphi_{s(t)}$ (used without proof in Chiodo, 2010, arXiv:1002.2786v3, §3, Theorem 3.2, citing H. Rogers Jr, *Theory of recursive functions and effective computability*, MIT Press, 1987, §11.2, Theorem I).

## Sources

- M. Chiodo, "Finding non-trivial elements and splittings in groups", Journal of Algebra 331 (2011), no. 1, 271–284, https://doi.org/10.1016/j.jalgebra.2010.12.013; arXiv:1002.2786v3 (Lemma 3.4 and its proof).
