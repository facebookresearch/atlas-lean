# No partial recursive selector preserves non-containment in a recursively enumerable set

Fix an integer $k > 0$. For each $n \in \mathbb{N}$, let $W_n$ be the domain of the $n$-th partial recursive function $\varphi_n$, given by $\varphi_n(m)=T_n(s_1^{\,m+1})$, where $T_n$ is the $n$-th Turing machine with alphabet $\{s_0,s_1\}$ and $s_1^{\,m+1}$ is the tape carrying $m+1$ successive copies of $s_1$. There is no partial recursive function $g : \mathbb{N}^{k+2} \to \mathbb{N}$ such that, for every $n,x_0,\ldots,x_k \in \mathbb{N}$ satisfying

$$
\{x_0,\ldots,x_k\} \nsubseteq W_n,
$$

the computation $g(n,x_0,\ldots,x_k)$ halts with output $x_i$ for some $i \in \{0,\ldots,k\}$ satisfying

$$
\{x_j \mid 0 \leq j \leq k,\ j \neq i\} \nsubseteq W_n.
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

- Prove that every partial recursive function $f : \mathbb{N}\times\mathbb{N} \to \mathbb{N}$ admits a recursive function $s : \mathbb{N} \to \mathbb{N}$ such that $f(n,m)=\varphi_{s(n)}(m)$ for all $n,m \in \mathbb{N}$ (used without proof in Chiodo, 2010, arXiv:1002.2786v3, §3, Theorem 3.1, citing H. Rogers Jr, *Theory of recursive functions and effective computability*, MIT Press, 1987, §1.8, Theorem V).
- Prove that every recursive function $s : \mathbb{N} \to \mathbb{N}$ admits an $n \in \mathbb{N}$ satisfying $\varphi_n=\varphi_{s(n)}$ (used without proof in Chiodo, 2010, arXiv:1002.2786v3, §3, Theorem 3.2, citing H. Rogers Jr, *Theory of recursive functions and effective computability*, MIT Press, 1987, §11.2, Theorem I).

## Sources

- M. Chiodo, "Finding non-trivial elements and splittings in groups", Journal of Algebra 331 (2011), no. 1, 271–284, https://doi.org/10.1016/j.jalgebra.2010.12.013; arXiv:1002.2786v3 (Lemma 3.3 and its proof).
