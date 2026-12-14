# Log utility of a harvest and a remaining stock

For real numbers $d$, $y$ and $R$,
`utility d y R` is $\log y + d\log R$: an agent who harvests $y$ from a common stock and leaves
the stock $R$, with continuation weight $d$, values its own use at $\log y$ and the remaining
stock at $d\log R$. No condition is placed on $d$, $y$ or $R$; at $y\le 0$ or $R\le 0$ the value
follows Mathlib's convention for `Real.log` ($\log 0=0$ and $\log x=\log|x|$).

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016 edition, Example 4.3.2, p. 82, models a common environmental effect. The log-stock extraction payoff is defined here.
