# No partial recursive selector preserves non-containment in a recursively enumerable set

Fix an integer $k > 0$. For each $n \in \mathbb{N}$, let $W_n$ be the domain of the $n$-th partial recursive function $\varphi_n$. There is no partial recursive function $g : \mathbb{N}^{k+2} \to \mathbb{N}$ such that, for every $n,x_0,\ldots,x_k \in \mathbb{N}$ satisfying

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

- Define the enumeration of partial recursive functions $\varphi_n$ by Turing machines (Chiodo, arXiv:1002.2786v3, §2).
- Define the recursively enumerable set $W_n$ as the domain of $\varphi_n$ (Chiodo, arXiv:1002.2786v3, §2).
- Prove that every partial recursive function $f : \mathbb{N}\times\mathbb{N} \to \mathbb{N}$ admits a recursive function $s : \mathbb{N} \to \mathbb{N}$ such that $f(n,m)=\varphi_{s(n)}(m)$ for all $n,m \in \mathbb{N}$ (used without proof in Chiodo, arXiv:1002.2786v3, §3, proof of Lemma 3.3).
- Prove that every recursive function $s : \mathbb{N} \to \mathbb{N}$ admits an $n \in \mathbb{N}$ satisfying $\varphi_n=\varphi_{s(n)}$ (used without proof in Chiodo, arXiv:1002.2786v3, §3, proof of Lemma 3.3).

## Sources

- M. Chiodo, "Finding non-trivial elements and splittings in groups", Journal of Algebra 331 (2011), no. 1, 271–284, https://doi.org/10.1016/j.jalgebra.2010.12.013; arXiv:1002.2786v3 (Lemma 3.3 and its proof).
