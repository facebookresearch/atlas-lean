# Priority winner in the top price bucket

Bidders run in priority order from index
zero to $n-1$. Write $g_i$ for the nonnegative distance of bid $i$ below the largest bid.
Use a tick width $w>0$ and translate its common grid uniformly. Equivalently the top bucket
contains the bids with gap strictly less than a uniform depth $d$ in $(0,w]$. This fixes
which bucket contains a bid exactly on its lower boundary. Among bids in the top bucket,
the first one wins. Only the marginal bidder lottery is considered, not payments.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016 edition, Definition 14.2.2, p. 237, assigns a single item to a highest bid. The shifted-bucket priority allocation is defined here.
