# Reserve replays recover exactly the two bid tails

Subtract the reserve times the
sale count from receipts to obtain the premium $E(r)$. The number of auctions with runner-up
at least $r+1$ is exactly $E(r)-E(r+1)$. At zero both bid tails equal the total sale count.
For bids on a bounded integer grid, two auction tables have identical count and receipt
readings at every reserve exactly when their highest-bid and runner-up tails agree separately
at every threshold. Thus the matching of those two bids across auctions is not needed for
any replay and is not claimed to be identified.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016 edition, Definition 14.5.1, p. 242, gives the reserve rule. The finite-difference inverse and replay equivalence are proved here.
