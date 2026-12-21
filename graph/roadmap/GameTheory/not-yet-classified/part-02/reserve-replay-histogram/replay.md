# Sale count and receipts at an integer reserve

In each recorded sale, $h$ is the
largest bid and $b$ the second largest, with $0≤b≤h$. At reserve $r$ the item sells when
$h≥r$, even at equality. Its price on sale is $\max(r,b)$, including ties for the highest
bid. The two replay readings sum sale indicators and actual receipts over a finite table.
Bidder identities and the tie priority among winning bidders play no role in the readings.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016 edition, Definition 14.5.1, p. 242, describes a Vickrey auction with a reserve price. The aggregate replay readings are defined here.
