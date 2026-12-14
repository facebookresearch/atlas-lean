# Value of a fair random-turn selection game

At a position with first-player holdings $H$
and remaining items $U$, an independent fair coin chooses which player claims one item of $U$.
The first player maximizes and the second minimizes the first player's final payoff $f(H)$.
The value at a nonterminal position is half the sum of the greatest first-player successor value
and the least second-player successor value; at a terminal position it is $f(H)$.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft of 13 December 2016, §9.2, pp. 172–173, gives the terminal payoff and equation (9.1) for legal positions under fair turns. This recursion records just first-player holdings and remaining items; its definition on all pairs of finite sets, even overlapping ones, is used here.
