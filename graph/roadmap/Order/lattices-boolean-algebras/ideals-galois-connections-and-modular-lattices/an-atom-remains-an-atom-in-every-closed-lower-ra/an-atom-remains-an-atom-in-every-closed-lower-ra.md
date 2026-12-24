# An atom remains an atom in every closed lower ray containing it

Let $P$ be a preorder with bottom element $0$. An atom is an element $a\ne0$ such that every $b<a$ equals $0$. If $a$ is an atom and $x\in P$ satisfies $a\le x$, then $a$, viewed in the closed lower ray $\{y\in P:y\le x\}$ with the induced order, is an atom there. This includes $x=a$.

## Sources

- Mathlib, [`IsAtom.Iic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Atoms.lean#L76 "IsAtom.Iic").
