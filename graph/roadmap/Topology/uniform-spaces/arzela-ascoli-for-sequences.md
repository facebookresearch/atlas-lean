# Arzelà–Ascoli for sequences

Let $(X,d)$ be a compact pseudometric space, so distinct points may have distance zero. Let $E$ be a normed abelian group in which closed balls are compact. Consider functions $u_n:X\to E$ indexed by $n\in\mathbb N$. Suppose that:

- For each $x\in X$ there is a real number $M_x$ such that $\|u_n(x)\|\le M_x$ for every $n$.
- For each $\varepsilon>0$ there is a $\delta>0$ such that whenever $x,y\in X$ satisfy $d(x,y)<\delta$, one has $\|u_n(x)-u_n(y)\|<\varepsilon$ for every $n$.

Then a single real bound $M$ suffices for all $n$ and all $x$: $\|u_n(x)\|\le M$. Moreover, there are a strictly increasing $k:\mathbb N\to\mathbb N$ and a function $u:X\to E$ such that for every $\varepsilon>0$ there is an $N\in\mathbb N$ with

$$
\|u(x)-u_{k(j)}(x)\|<\varepsilon\qquad(j\ge N,\ x\in X).
$$

The bounds and the convergence condition are vacuous for $X=\varnothing$.

## Sources

- ATLAS, [*Sequence forms of the Arzelà–Ascoli theorem*](https://github.com/facebookresearch/atlas-lean/blob/e2061ba82419952b3c0edb7bdc15ae79f798d64a/library/MathlibExt/Topology/ContinuousMap/ArzelaAscoliSequences.lean#L181-L211), `MathlibExt.ArzelaAscoliSequences.arzela_ascoli_seq`, for the stated pseudometric and normed-group version.
- J. Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=151), v1.10 (2026), §6.1, Theorem 6.1.6 and proof, pp. 151–152, for compact metric spaces and complex-valued functions, with equicontinuity made uniform by compactness.
