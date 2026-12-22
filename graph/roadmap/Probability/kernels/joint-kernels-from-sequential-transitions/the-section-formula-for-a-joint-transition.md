# The section formula for a joint transition

Let $P:X\to Y$ and $Q:X\times Y\to Z$ be s-finite kernels. For a measurable set $E$ in $Y\times Z$ and input $x$, their composition-product gives $E$ mass $\int_Y Q((x,y),E_y)\,P(x,dy)$, where $E_y$ consists of the $z$ with $(y,z)\in E$. Here an s-finite kernel is a countable sum of finite kernels.

Source: Mathlib, [`ProbabilityTheory.Kernel.compProd_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/CompProd.lean#L88 "ProbabilityTheory.Kernel.compProd_apply").
