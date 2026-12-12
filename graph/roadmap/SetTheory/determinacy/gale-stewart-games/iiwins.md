# Player II wins a game

Fix a type of moves $A$ and a payoff $S\subseteq A^{\mathbb N}$ for player I. Player II has a winning strategy if some function $\tau\colon A^{<\omega}\to A$ has the property that every play following $\tau$ at all odd turns lies outside $S$.

## Sources

- Y. N. Moschovakis, [*Descriptive Set Theory*](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf), 2nd ed., AMS, 2009, §6A, pp. 217–219 (plays and strategies).
- [`MathlibExt.SetTheory.Determinacy.IIWins`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/SetTheory/Determinacy/GaleStewart.lean#L82).
