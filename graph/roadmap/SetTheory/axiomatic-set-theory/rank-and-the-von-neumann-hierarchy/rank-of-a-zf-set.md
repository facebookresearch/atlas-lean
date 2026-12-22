# Ordinal rank of a ZF set

Let `ZFSet` be the type-theoretic model of Zermelo-Fraenkel sets given by the quotient of well-founded trees by extensional equivalence at a fixed universe level. The *ordinal rank* $\operatorname{rank}(x)$ of a set $x \in \mathrm{ZFSet}$ is the ordinal (at the same universe level) defined by well-founded recursion on membership as the least ordinal strictly above the ranks of all members of $x$:

$$\operatorname{rank}(x) = \sup_{y \in x}\,(\operatorname{rank}(y) + 1),$$

with $\operatorname{rank}(\emptyset) = 0$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: `ZFSet.rank`, <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/Rank.lean#L138-L139>, lifting `PSet.rank` (<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/Rank.lean#L35-L36>); see also `ZFSet.rank_le_iff` (<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/Rank.lean#L148-L151>) and `ZFSet.rank_empty` (<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/Rank.lean#L160>).
- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §11.6, Definition 11.15 and Proposition 11.20, pp. 159–160 (least ordinal $\alpha$ with $A \subseteq V_\alpha$, equal to the least strict upper bound of $\{\operatorname{rank}(x) : x \in A\}$), <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>.
- J. Donald Monk, *Notes on Set Theory*, July 22, 2024, Chapter 12, p. 175 and Theorem 12.7(iv), pp. 175–176 (smallest ordinal $\alpha$ with $x \in V_{\alpha + 1}$, equal to $\sup_{y \in x}(\operatorname{rank}(y) + 1)$), <https://euclid.colorado.edu/~monkd/full.pdf>.
- Peter Koepke, *Set Theory*, lecture notes, University of Bonn, winter semester 2018/19, §6, Definition 68 and Lemma 69, p. 27 ($\operatorname{rk}(x) = \bigcup_{y \in x}(\operatorname{rk}(y) + 1)$), <https://www.math.uni-bonn.de/ag/logik/teaching/2018WS/set_theory/current_scriptum.pdf>.
