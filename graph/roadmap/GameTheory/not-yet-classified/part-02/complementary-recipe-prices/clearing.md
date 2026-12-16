# A clearing price with two free-good thresholds

Let $0\lt a<1$ and $0\lt b<1$ be the recipe
parameters and $0\lt k<1$ the income share of the buyer who consumes bundles $(x,ax)$ (the other
buyer has $1-k$), as in `Clears`, and put $X=(1-b)/(1-ab)$ and $Y=(1-a)/(1-ab)$. Then
`Clears a b k p` holds for exactly one real $p$: the number $(k/X-a)/(1-a)$ clipped to $[0,1]$.
This clearing price is zero exactly for $k≤aX$ and one exactly for $k≥X$. When it lies strictly
between $0$ and $1$, the two buyers purchase exactly $X$ and $Y$ bundles respectively:
redistributing income inside that region moves the price but changes neither consumption
quantity. Equality at a threshold is included in the corresponding free-good region. At the
clearing price both buyers purchase a positive number of bundles.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016 edition, Definition 17.2.1, p. 301, relates prices to demand. The clearing formula and the constant-consumption region are proved here.
