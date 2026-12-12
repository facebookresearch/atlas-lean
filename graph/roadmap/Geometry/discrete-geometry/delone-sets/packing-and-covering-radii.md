# Packing and covering radii of a Delone set

Let $(X,d)$ be a metric space. A Delone set in $X$ consists of a subset $D\subseteq X$ and two positive real numbers $p$ and $R$ with the following properties:

- **Uniform discreteness:** if $x,y\in D$ and $x\ne y$, then $p<d(x,y)$.
- **Relative density:** for every $x\in X$, some $y\in D$ satisfies $d(x,y)\le R$.

The packing radius $p$ and the covering radius $R$ are part of the data, not optimal values to be found. There is no assumption that $X$ is nonempty.

Source: Mathlib, [`Delone.DeloneSet`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/AperiodicOrder/Delone/Basic.lean#L66 "Delone.DeloneSet").
