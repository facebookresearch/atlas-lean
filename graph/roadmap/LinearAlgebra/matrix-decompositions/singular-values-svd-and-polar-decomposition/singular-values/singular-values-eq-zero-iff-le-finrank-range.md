# When a singular value vanishes

Let $T:E \to F$ be a linear map between finite-dimensional inner product spaces over $\mathbb R$ or $\mathbb C$.
List the [singular values](singular-values.md) $\sigma_i(T)$ from index $0$: take the square roots of the eigenvalues
of $T^*T$ in nonincreasing order with multiplicity, then pad the sequence with zeros. Here $T^*$ is the adjoint of
$T$. For every $i \in \mathbb N$,

$$\sigma_i(T)=0 \quad\Longleftrightarrow\quad \dim(\operatorname{range} T) \le i.$$

This includes maps of rank zero, for which the entire sequence vanishes.

## Sources

- The Mathlib Community, *Mathlib*, [`LinearMap.singularValues_eq_zero_iff_le_finrank_range`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/SingularValues.lean#L206).
