# Determined game

For a fixed type of moves $A$ and payoff $S\subseteq A^{\mathbb N}$, the alternating game on $S$ is determined if player I has a strategy forcing the play into $S$ or player II has a strategy forcing the play outside $S$. In both cases strategies are functions from finite histories to moves.

## Sources

- Y. N. Moschovakis, [*Descriptive Set Theory*](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf), 2nd ed., AMS, 2009, §6A, pp. 217–219 (plays and strategies).
- [`MathlibExt.SetTheory.Determinacy.Determined`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/SetTheory/Determinacy/GaleStewart.lean#L88).
