# Recognizing a path lift

Let $p:E\to X$ be a covering map of topological spaces. This means that every $x\in X$ has an open neighbourhood $U$ for which $p^{-1}(U)$ is open and homeomorphic over $U$ to $U\times p^{-1}(\{x\})$, with the fibre discrete and possibly empty.

Let $\gamma:[0,1]\to X$ be continuous and choose $e\in E$ with $p(e)=\gamma(0)$. Write $L_e(\gamma)$ for the chosen continuous lift of $\gamma$ starting at $e$. For every continuous $C:[0,1]\to E$,

$$
C=L_e(\gamma)\quad\Longleftrightarrow\quad
p\circ C=\gamma\ \text{ and }\ C(0)=e.
$$

There is no condition on $C(1)$ beyond those imposed by this test.

## Sources

- Mathlib, [`IsCoveringMap.eq_liftPath_iff'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/Lifting.lean#L272 "IsCoveringMap.eq_liftPath_iff'").
- Covering convention: [`IsCoveringMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Covering/Basic.lean#L287 "IsCoveringMap") and [`IsEvenlyCovered`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Covering/Basic.lean#L39 "IsEvenlyCovered").
