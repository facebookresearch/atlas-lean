# Exact winning probabilities and loss from price rounding

Before bidder $i$ let
$L_i$ be the smallest earlier gap, starting with the tick width $L_0=w$. The winning
probability is $(L_i-L_{i+1})/w$: only bidders that strictly lower the running level can
win. These probabilities sum to one whenever some bid has gap zero. The expected shortfall
from the unrounded highest bid is the sum of each gap times its probability. It is strictly
less than one tick, and is positive exactly when a bidder with a positive gap strictly lowers
the running level. Equal gaps confer no probability on the later tied bidder.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016 edition, Definition 14.2.2, p. 237, gives the highest-bid allocation. The randomly translated tick lottery and its bid shortfall are proved here.
