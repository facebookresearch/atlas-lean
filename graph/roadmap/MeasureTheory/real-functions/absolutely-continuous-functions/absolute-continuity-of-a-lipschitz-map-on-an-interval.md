# Absolute continuity of a Lipschitz map on an interval

Let $X$ be a pseudometric space with distance $d$, let $a,b\in\mathbb R$ and $I=[\min(a,b),\max(a,b)]$. Suppose $f:\mathbb R\to X$ satisfies $d(f(x),f(y))\le K|x-y|$ for some real $K\ge0$ and all $x,y\in I$. Then $f$ is absolutely continuous on $I$: for every $\varepsilon>0$ there is $\delta>0$ such that for every finite family of disjoint intervals $(u_i,v_i]$ with $u_i\le v_i$ in $I$,

$$\sum_i(v_i-u_i)<\delta\quad\Longrightarrow\quad \sum_i d(f(u_i),f(v_i))<\varepsilon.$$

This includes $a=b$.

Source: [Mathlib, `LipschitzOnWith.absolutelyContinuousOnInterval`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean#L310 "LipschitzOnWith.absolutelyContinuousOnInterval").
