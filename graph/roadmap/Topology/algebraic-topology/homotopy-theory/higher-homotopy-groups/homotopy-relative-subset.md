# Homotopy relative to a subset

Let $X$ and $Y$ be topological spaces, $A \subseteq X$ and $f_0,f_1\colon X \to Y$ continuous maps. A *homotopy relative to $A$* from $f_0$ to $f_1$ is a continuous map $H\colon [0,1]\times X \to Y$ such that

$$H(0,x)=f_0(x),\qquad H(1,x)=f_1(x) \qquad (x\in X)$$

and $H(t,a)=f_0(a)$ for every $a\in A$ and $t\in[0,1]$. Thus the two maps must agree on $A$. If $A$ is empty, the last condition imposes no restriction on the [homotopy](../homotopy.md).

## Sources

- Mathlib, [`ContinuousMap.HomotopyRel` and `ContinuousMap.HomotopyRel.fst_eq_snd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/Basic.lean#L541-L557), with the [endpoint conditions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/Basic.lean#L76-L80).
