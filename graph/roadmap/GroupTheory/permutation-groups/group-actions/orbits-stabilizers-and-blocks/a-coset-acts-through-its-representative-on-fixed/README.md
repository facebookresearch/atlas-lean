# A coset acts through its representative on fixed points

Let $G$ act on $X$ as a group and let $H$ be a normal subgroup of $G$. On $X^H=\{x\in X:h\cdot x=x\text{ for all }h\in H\}$, the action of the coset $gH$ in the quotient group $G/H$ sends each $x$ to the same point of $X^H$ as the action of $g$, for every $g\in G$.

## Idea

Two representatives of a coset differ by multiplication by an element of $H$. Such an element cannot change a point fixed by all of $H$, which is why its image depends only on the coset.

Source: Mathlib, [`MulAction.coe_quotient_smul_fixedPoints`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/OfQuotient.lean#L33 "MulAction.coe_quotient_smul_fixedPoints").

## Statements

- [A coset and its representative act alike on fixed points](coset-action.md)
