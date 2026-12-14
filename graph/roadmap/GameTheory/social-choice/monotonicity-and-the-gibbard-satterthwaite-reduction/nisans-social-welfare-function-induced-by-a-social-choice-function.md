# Nisan's social welfare function induced by a social choice function

Given a strategy-proof [social choice function](../gibbard-satterthwaite-theorem/social-choice-function.md) $f$ [onto](../gibbard-satterthwaite-theorem/is-onto.md) the alternatives, on strict rankings and with finitely many voters, define the social ranking at a profile $P$ by declaring $a$ socially at least as good as $b$ when $f(P^{\{a,b\}}) = a$, where $P^{\{a,b\}}$ is obtained from $P$ by moving $a$ and $b$ to the top of every voter's ranking while preserving their relative order and the order of all other alternatives; the comparison is strict when $a \ne b$ as well. This is a [social welfare function](../arrow-s-impossibility-theorem/social-welfare-function.md): the strict relation is irreflexive, transitive and [total](../gibbard-satterthwaite-theorem/total.md) on distinct alternatives.

## Sources

- Noam Nisan, "Introduction to Mechanism Design (for Computer Scientists)", Algorithmic Game Theory, Cambridge University Press, 2007.
- A. R. Karlin and Y. Peres, *Game Theory, Alive*, §13.8, Definition 13.8.3 and the proof of Theorem 13.4.2, p. 228, for the pair-lift construction.
