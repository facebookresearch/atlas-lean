# Membership in a von Neumann stage is characterized by ordinal rank

Let $(V_\alpha)_{\alpha \in \mathrm{On}}$ be the von Neumann cumulative hierarchy inside `ZFSet` at a fixed universe level, defined by transfinite recursion on type-theoretic ordinals at that level as $V_\alpha = \bigcup_{\beta < \alpha} \mathcal{P}(V_\beta)$ (so $V_0 = \emptyset$, $V_{\alpha + 1} = \mathcal{P}(V_\alpha)$ for every ordinal $\alpha$, and $V_\lambda = \bigcup_{\beta < \lambda} V_\beta$ for every limit ordinal $\lambda$). For every ordinal $\alpha$ and every set $x \in \mathrm{ZFSet}$,

$$x \in V_\alpha \iff \operatorname{rank}(x) < \alpha,$$

where $\operatorname{rank}(x) = \sup_{y \in x}(\operatorname{rank}(y) + 1)$ is the ordinal rank of $x$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: `ZFSet.mem_vonNeumann`, <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/VonNeumann.lean#L76-L78>, with `ZFSet.vonNeumann` (<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/VonNeumann.lean#L38-L41>), `ZFSet.vonNeumann_zero` (<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/VonNeumann.lean#L116-L117>), `ZFSet.vonNeumann_add_one` (<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/VonNeumann.lean#L120-L121>) and `ZFSet.vonNeumann_of_isSuccPrelimit` (<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/VonNeumann.lean#L127-L129>).
- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §11.6, Proposition 11.17, p. 159 ($V_\alpha = \{x : \operatorname{rank}(x) \in \alpha\}$), <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>.
- J. Donald Monk, *Notes on Set Theory*, July 22, 2024, Chapter 12, Theorem 12.7(i), pp. 175–176 ($V_\alpha = \{y : \operatorname{rank}(y) < \alpha\}$), <https://euclid.colorado.edu/~monkd/full.pdf>.
