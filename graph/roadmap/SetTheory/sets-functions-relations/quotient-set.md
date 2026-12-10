# Quotient set: the set of equivalence classes

Let $R$ be an equivalence relation on a set $A$. The *quotient set* of $A$ by $R$ is the set $A/R = \{[y]_R : y \in A\}$ whose elements are the equivalence classes $[y]_R = \{x \in A : x \mathrel{R} y\}$ of the elements of $A$. Mathlib forms it, for an equivalence relation $r$ on a type $\alpha$, as a set of subsets of $\alpha$, the sets $\{x : x \mathrel{r} y\}$ for $y \in \alpha$. This set of classes is not Mathlib's quotient type `Quotient r`, whose elements are not sets; sending the element of the quotient type represented by $y$ to the class $\{x : x \mathrel{r} y\}$ is a bijection from the quotient type onto the set of classes.

## Sources

- Herbert B. Enderton, Elements of Set Theory, Academic Press, 1977.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the set of equivalence classes of an equivalence relation on a type: `Setoid.classes`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Setoid/Partition.lean#L60-L62.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the bijection between the quotient type and the set of classes, and the class it gives to each element: `Setoid.quotientEquivClasses` and `Setoid.quotientEquivClasses_mk_eq`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Setoid/Partition.lean#L163-L188.
