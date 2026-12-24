# Underlying set of a directed supremum of submodules

Let $R$ be a semiring with identity and $M$ a left $R$-semimodule whose addition makes it a commutative monoid. Let $(S_i)_{i\in A}$ be a nonempty family of subsemimodules directed by inclusion: for every $i,j\in A$ some $k\in A$ satisfies $S_i\subseteq S_k$ and $S_j\subseteq S_k$.

The underlying set of the least subsemimodule containing every $S_i$ is their union:

$$
\left|\bigvee_{i\in A}S_i\right|=\bigcup_{i\in A}|S_i|,
$$

where $|S|$ denotes the underlying set, not its cardinality.

## Sources

- Mathlib, [`Submodule.coe_iSup_of_directed`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Span/Defs.lean#L346-L354), with [`Submodule`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Submodule/Defs.lean#L38-L39), [`Directed`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Directed.lean#L45-L46) and [`iSup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SetNotation.lean#L42-L43). The membership form is [`Submodule.mem_iSup_of_directed`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Span/Defs.lean#L357-L360).
