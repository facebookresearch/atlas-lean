# Independent tuples on disjoint index sets

Let $\mu$ be a measure on a measurable space $\Omega$. For each $i$ in an index set $I$, let $X_i:\Omega\to E_i$ be a measurable map into a measurable space $E_i$. Assume the family is [independent](independence/i-indep-fun.md): for every finite $D\subseteq I$ and measurable sets $A_i\subseteq E_i$ for $i\in D$,

$$
\mu\left(\bigcap_{i\in D}X_i^{-1}(A_i)\right)
=\prod_{i\in D}\mu(X_i^{-1}(A_i)).
$$

For $D=\varnothing$ this condition reads $\mu(\Omega)=1$.

Let $S,T\subseteq I$ be disjoint. The maps $X_S:\omega\mapsto(X_i(\omega))_{i\in S}$ and $X_T:\omega\mapsto(X_i(\omega))_{i\in T}$ are independent. More precisely, for all measurable sets $U\subseteq\prod_{i\in S}E_i$ and $V\subseteq\prod_{i\in T}E_i$ in the respective product $\sigma$-algebras,

$$
\mu(X_S^{-1}(U)\cap X_T^{-1}(V))
=\mu(X_S^{-1}(U))\,\mu(X_T^{-1}(V)).
$$

Neither index set needs to be finite. An empty index set gives the constant empty tuple.

## Sources

- [Mathlib, `ProbabilityTheory.iIndepFun.indepFun_set`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Independence/Basic.lean#L794-L797).
