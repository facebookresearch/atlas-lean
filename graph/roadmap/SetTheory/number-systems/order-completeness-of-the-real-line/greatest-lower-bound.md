# Greatest lower bound of a subset

Fix a set $S$ with a binary relation $\leq$, without requiring order axioms. For $A\subseteq S$, an element $u\in S$ is a greatest lower bound of $A$ if $u\leq x$ for every $x\in A$ and $v\leq u$ for every $v\in S$ satisfying $v\leq x$ for all $x\in A$.

## Sources

- Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §1.1, Definition 1.1.2(ii),(iv), pp. 23–24 (totally ordered sets). The relational formulation is that of the declaration below.
- [Mathlib, `IsGLB`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Bounds/Defs.lean#L51-L55).
