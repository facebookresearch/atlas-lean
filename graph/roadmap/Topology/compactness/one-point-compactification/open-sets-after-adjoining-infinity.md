# Open sets in the one-point compactification

Let $X$ be any topological space and write $X^+=X\cup\{\infty\}$ for its one-point compactification, with $\infty$ a new point. A subset $U$ of $X^+$ is open if and only if $U\cap X$ is open in $X$ and, whenever $\infty\in U$, the complement $X\setminus U$ is compact. No separation or local compactness assumption is needed for this description. In particular, the singleton $\{\infty\}$ is open exactly when $X$ is compact, so $X$ need not be dense in $X^+$; and when $X$ is empty, $X^+$ is a single point and both of its subsets are open.

## Sources

Source: Mathlib, [`OnePoint.isOpen_def`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactification/OnePoint/Basic.lean#L221 "OnePoint.isOpen_def").
