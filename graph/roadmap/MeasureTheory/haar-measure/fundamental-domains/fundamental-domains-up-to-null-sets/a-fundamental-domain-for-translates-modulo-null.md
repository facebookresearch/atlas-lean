# A fundamental domain for translates modulo null sets

Let $X$ be a measurable space with measure $\mu$, and let a type $G$ with a distinguished element $1$ act by a specified operation $(g,x)\mapsto gx$. A set $S\subseteq X$ is a fundamental domain for this operation and measure if it differs from a measurable set by a null set, almost every $x$ has $gx\in S$ for some $g\in G$, and $\mu(gS\cap hS)=0$ whenever $g\ne h$. The definition itself requires neither a group law nor measure preservation. For $\mu=0$ every set satisfies it; an empty fundamental domain is possible only for the zero measure.

Source: Mathlib, [`MeasureTheory.IsFundamentalDomain`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/FundamentalDomain.lean#L69 "MeasureTheory.IsFundamentalDomain").
