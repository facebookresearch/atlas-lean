# Propositional semantic tableau

Consider propositional formulas over any set of atoms built from $\top$, $\bot$, $\neg$, $\wedge$, $\vee$ and $\to$, with no biconditional, evaluated by Boolean truth tables, $\top$ true and $\bot$ false. The *propositional semantic tableau* is the [tableau calculus](../tableau-syntax-and-trees/calculus.md) with the expansion rules

| Premise | Rule | Conclusions in order |
| --- | --- | --- |
| $\neg\neg F$ | unary | $F$ |
| $\neg\top$ | unary | $\bot$ |
| $\neg\bot$ | unary | $\top$ |
| $F \wedge G$ | $\alpha$ | $F$, $G$ |
| $\neg(F \vee G)$ | $\alpha$ | $\neg F$, $\neg G$ |
| $\neg(F \to G)$ | $\alpha$ | $F$, $\neg G$ |
| $\neg(F \wedge G)$ | $\beta$ | $\neg F$, $\neg G$ |
| $F \vee G$ | $\beta$ | $F$, $G$ |
| $F \to G$ | $\beta$ | $\neg F$, $G$ |

and no rule applies to a literal, to $\top$ or to $\bot$.

## Remarks

For this rule table: a [step](../tableau-syntax-and-trees/step.md) selects a leaf and a premise on its root-to-leaf path, the leaf itself included; it appends a unary conclusion as one child, $\alpha$ conclusions as a chain, or $\beta$ conclusions as siblings, and records the premise at the old leaf. A [*tableau*](../tableau-syntax-and-trees/is-tableau.md) for a finite set starts with a chain listing the members of the set in any order without repetition (for the empty set, the unlabelled root alone) and takes finitely many, possibly zero, steps; a [*limit*](../tableau-syntax-and-trees/is-limit.md) is the union of the labels and records of an infinite sequence that starts at a finite tableau and takes one step at each successor. A *branch* is the path to a leaf or the set of finite prefixes of an infinite path from the root; it is *closed* if it contains $\bot$ or both $F$ and $\neg F$ for some formula $F$, and *open* otherwise, and a tableau is closed if all its branches are. A [*tableau proof*](../tableau-syntax-and-trees/is-proof.md) of $F$ is a closed finite tableau for $\{\neg F\}$. A branch is [*maximal*](../tableau-syntax-and-trees/branch-maximal.md) if each expandable formula on it has an expansion record on it; a tableau is [*maximal*](../tableau-syntax-and-trees/maximal.md) if each branch is closed or maximal, and [*strict*](../tableau-syntax-and-trees/strict.md) if no branch has two expansion sites for the same formula.

Waldmann (Section 3.18, pp. 95–96) takes formulas over a set $\Pi$ of propositional variables, with $\leftrightarrow$ eliminated beforehand, evaluated under valuations $\mathcal A : \Pi \to \{0, 1\}$, and classifies them as *conjunctive* ($\alpha$, with components $\alpha_1, \alpha_2$) or *disjunctive* ($\beta$, with components $\beta_1, \beta_2$), the rules being *negation elimination*, *$\alpha$-expansion* (append $\alpha_1$ and then $\alpha_2$ below a leaf) and *$\beta$-expansion* (branch the leaf into $\beta_1$ and $\beta_2$).

## Sources

- U. Waldmann, *Automated Reasoning*, lecture notes, Max Planck Institute for Informatics, winter semester 2019/20, <https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf>, Section 3.18, propositional expansion rules and the classification of formulas, p. 95, and tableaux, paths, closedness, maximality and strictness, p. 96.
