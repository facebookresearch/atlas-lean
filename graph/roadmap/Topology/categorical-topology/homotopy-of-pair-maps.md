# Homotopies between maps of topological pairs

Represent two topological pairs by embeddings $i:A\to X$ and $j:B\to Y$ as in [Pairs of spaces as embeddings](category-of-topological-pairs/pairs-of-spaces-as-embeddings.md). For $k=0,1$, let $(f_k,u_k)$ be a map of pairs from $i$ to $j$: the continuous maps $f_k:X\to Y$ and $u_k:A\to B$ satisfy $f_k\circ i=j\circ u_k$.

A **homotopy of maps of pairs** from $(f_0,u_0)$ to $(f_1,u_1)$ consists of two continuous maps

$$
F:X\times[0,1]\to Y,\qquad U:A\times[0,1]\to B
$$

with $F(x,k)=f_k(x)$ for every $x\in X$ and $U(a,k)=u_k(a)$ for every $a\in A$ at both endpoints $k=0,1$. They must satisfy

$$
F(i(a),t)=j(U(a,t))
$$

for all $a\in A$ and $t\in[0,1]$. The homotopy includes the two maps themselves, not just the assertion that they exist. It need not keep the map on $A$ fixed.

## Sources

- Mathlib, [`TopPair.Homotopy`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/TopPair.lean#L133-L139) in `Mathlib.Topology.Category.TopPair`, with the [pointwise compatibility condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/TopPair.lean#L150-L153).
