# Topological fibre bundle

A bundle atlas supplies local product charts and a chosen chart at every base point.

Let $B$ and $F$ be topological spaces. Let $(Y_b)_{b\in B}$ be a family of topological spaces and give the total space $Y=\{(b,y):b\in B,\ y\in Y_b\}$ a topology, with projection $p(b,y)=b$. A fibre bundle structure with typical fibre $F$ consists of:

- the requirement that for every $b\in B$ the given topology on $Y_b$ is induced by $y\mapsto(b,y)$ from $Y$;
- a set of trivializations of $p$ with fibre $F$;
- for every $b\in B$, a chosen trivialization in this set whose base open set contains $b$.

A trivialization over an open set $U\subseteq B$ is an open partial homeomorphism from $Y$ to $B\times F$ with source $p^{-1}(U)$ and target $U\times F$ whose first coordinate on the source is $p$. Values of the forward and inverse maps outside these sets do not enter the homeomorphism conditions.

## Sources

- Mathlib, [`FiberBundle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/FiberBundle/Basic.lean#L180-L192), with [`Bundle.Trivialization`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/FiberBundle/Trivialization.lean#L371-L383).
