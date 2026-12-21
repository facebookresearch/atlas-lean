# Concatenating continuous maps on adjacent intervals

Let $\alpha$ be a linear order with its order topology and $a\le b\le c$ in $\alpha$. For continuous maps $f$ on $[a,b]$ and $g$ on $[b,c]$ into a space $E$, their concatenation is a continuous map on $[a,c]$: when $f(b)=g(b)$ it equals $f$ on $[a,b]$ and $g$ on $[b,c]$, and when $f(b)\ne g(b)$ it is the constant map with value $f(a)$.

## Sources

Source: Mathlib, [`ContinuousMap.concat`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/Interval.lean#L58 "ContinuousMap.concat").
