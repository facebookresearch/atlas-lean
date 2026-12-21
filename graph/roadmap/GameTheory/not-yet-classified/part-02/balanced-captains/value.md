# Value of selection with a shuffled deck

From finite first-team holdings $A$ and finite available roster $R$ of a common item type,
draw from $r$ red and $b$ blue cards without replacement. The counts are natural numbers.
The captain whose color is drawn chooses one available item after seeing the color; red maximizes
and blue minimizes the real terminal payoff $f$ of red's holdings. The chosen item and the
drawn card are both removed. If $r+b>0$, the
probabilities of the two colors are $r/(r+b)$ and $b/(r+b)$; an absent color gives no turn.
A red pick is added to $A$. Play stops if either the deck or roster is exhausted. The captains
know the past draws and choices but not the unexposed cards' order. In the team game
$A$ and $R$ are disjoint; the recursion also permits overlaps and never removes items from $A$.

## Sources

- Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors’ version of 13 December 2016, Exercise 9.1(b), pp. 176–177, asks for the proof of Theorem 9.2.1 to be extended to a balanced roster, with one card per player and equal initial color counts. The recursive game for arbitrary holdings and card counts, including the convention for exhaustion, is defined here; the value results are proved here.
