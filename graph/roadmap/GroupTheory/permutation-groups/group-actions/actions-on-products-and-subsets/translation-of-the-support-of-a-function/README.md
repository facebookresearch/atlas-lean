# Translation of the support of a function

Let a group $G$ act on $X$, let $Y$ be a set with a distinguished zero, and let $f:X\to Y$. For $g\in G$, the set of $x$ satisfying $f(g^{-1}\cdot x)\ne 0$ is $g\cdot\operatorname{supp}(f)$, where $\operatorname{supp}(f)=\{z\in X:f(z)\ne 0\}$ and $g$ acts on this subset by taking its image.

## Idea

A point where the function was nonzero moves forward with the group action. To read the translated function at its new point, one must first move backwards, which explains the inverse in the argument.

Source: Mathlib, [`support_comp_inv_smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Pointwise/Support.lean#L34 "support_comp_inv_smul").

## Statements

- [Support after precomposition by an inverse translation](translated-support.md)
