# The always-confess plan fails weak dominance from two rounds onward

For every natural $n$, repeat the sentence game for $n+2$ rounds, with joint moves public
and payoffs summed. Mutual silence pays $-1$, mutual confession $-8$, and a lone confessor
earns zero while the silent opponent earns $-10$. The opponent is silent in round two exactly
if player zero was silent in round one, and confesses in every other round. Against this plan,
always confessing returns $-16-8n$ to player zero. Staying silent only in the first round
instead returns $-10-8n$. Hence the always-confess plan is not
weakly dominant among full pure plans at any such horizon, despite strict stage dominance.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, Exercise 4.4, p. 95, asks to establish finite-repetition dominance for the payoffs of Example 4.1.1, pp. 74–75. The counterexample for public history-dependent plans, its two payoff totals and the distinction from stage dominance are proved here.
