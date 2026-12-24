# Tableaux for guarded modal μ-calculus formulas

Let $\gamma$ be a guarded, well-named formula written with covers $a\to A$ in place of diamonds and boxes, where $a$ ranges over actions and $A$ is a finite set of formulas. A tableau for $\gamma$ is a rooted tree, possibly infinite, whose nodes carry finite sets of formulas and whose root carries $\{\gamma\}$. At a node with label $C$, if a nonmodal rule applies, choose one principal formula in $C$ and use its rule. Each replacement below removes the principal formula and leaves the other members of $C$ unchanged. A conjunction $\alpha\wedge\beta$ gives one child with both conjuncts inserted; a disjunction $\alpha\vee\beta$ gives two children, one with $\alpha$ inserted and one with $\beta$ inserted. A binder $\sigma X.\varphi$ gives one child with its body $\varphi$ inserted. A bound variable $X$ of $\gamma$ gives one child with the body of $D_\gamma(X)$ inserted. In both cases the body is used without substitution.

If no nonmodal rule applies and $C$ contains covers, apply the modal rule. For each cover $a\to A$ in $C$ and each $\alpha\in A$, create one $a$-child with label $\{\alpha\}\cup\{\bigvee B: a\to B\in C,\ B\ne A\}$, where $\bigvee\varnothing=\bot$. The children are indexed by the cover and the chosen member of its argument set, even if their labels coincide. If neither kind of rule applies, the node is a leaf. A node where the modal rule is used is called modal, even if all its covers have empty argument sets and it has no children; every leaf is also called modal.

## Depends on

- [Well-named formulas and their binding function](well-named-mu-calculus-binding.md)
- [Guardedness in the modal μ-calculus](guarded-mu-calculus-formula.md)
- [The cover construction and disjunctive formulas of the modal μ-calculus](cover-modality-and-disjunctive-mu-formulas.md)

## Proof depends on

None.

## Sources

- D. Janin and I. Walukiewicz, "Automata for the modal μ-calculus and related results", MFCS 1995, LNCS 969, pp. 552–562; extended version BRICS RS-95-27, doi:10.7146/brics.v2i27.19929, Section 3, Definitions 3.1 and 3.4 and Remarks 3.2 and 3.5.
