# Briest–Krysta–Vöcking: monotone approximation schemes give truthful mechanisms for single-minded agents

For single-minded multi-unit auctions with publicly known demands, Briest, Krysta and Vöcking gave a monotone fully polynomial-time approximation scheme, so critical-value payments make it a truthful mechanism with welfare within $1-\varepsilon$ of optimal.

**Theorem (Briest, Krysta and Vöcking, 2011).** In a *multi-unit auction with known single-minded bidders* there are $m \ge 1$ identical units and $n \ge 1$ bidders; bidder $j$ wants exactly $d_j \in \{1, \dots, m\}$ units, a number known to the mechanism, and has a private value $v_j^* \ge 0$ for receiving at least $d_j$ units (and $0$ otherwise); only a rational bid $v_j$ is reported. An allocation is a set $W$ of winners with $\sum_{j \in W} d_j \le m$, and its welfare is $\sum_{j \in W} v_j$; the winner determination problem is the knapsack problem with capacity $m$, sizes $d_j$ and values $v_j$. An allocation algorithm is *monotone* if, for every $j$ and every fixed choice of the other bids, a winning bid $v_j$ remains winning when it is raised. Then for every rational $\varepsilon \in (0, 1)$ there is a monotone allocation algorithm $A_\varepsilon$ that runs in time polynomial in the input size and $1/\varepsilon$ and always outputs an allocation of welfare at least $(1 - \varepsilon)$ times the maximum. Consequently, charging each winner its critical value, the infimum of its winning bids given the others' bids, and charging losers $0$, gives a mechanism in which truthful bidding is a dominant strategy and every truthful bidder has nonnegative utility; for integer bids the critical values, rounded up to integers, are computed by binary search with polynomially many calls to $A_\varepsilon$. This improves the earlier truthful $2$-approximation of Mu'alem and Nisan for this model.

The source proves more: its general transformation of pseudopolynomial algorithms into monotone FPTASs also covers private demands and other problems (such as constrained shortest paths and scheduling with deadlines), and it gives a monotone PTAS for the generalized assignment problem and monotone primal-dual greedy algorithms for packing integer programs. Those results need hypotheses and approximation ratios not restated here and are not part of this statement; in particular, nothing is claimed here about truthfulness when bidders also report their demands.

## Expansion

The standard knapsack FPTAS rounds each value down to a multiple of $\varepsilon v_{\max}/n$ and solves the rounded problem exactly by dynamic programming; it is not monotone, because raising the largest bid coarsens the rounding of every bid and can change the winners against the raised bidder. The source's transformation removes this dependence of the rounding on the bids while keeping a polynomial number of exactly solved rounded problems and a $(1 - \varepsilon)$ guarantee, and checks monotonicity directly. Once the allocation rule is monotone and each bidder's outcome is binary (served or not), the characterization of truthful mechanisms for known single-minded bidders applies: a normalized mechanism is truthful exactly when it is monotone and charges winners their critical values, a single threshold rather than an integral over several quantity levels.

Key unstated prerequisites needed before this node is ready for formalization:

- Known single-minded bidders in multi-unit auctions, and the knapsack problem as their winner determination problem.
- Critical-value payments for monotone binary allocation rules and their computation by binary search on integer bids.
- The source's monotone FPTAS for knapsack, obtained from the pseudopolynomial dynamic program by bid-independent rounding.

## Depends on

- [Single-minded bidders and combinatorial auction mechanisms](../combinatorial-auctions/single-minded-bidders-and-combinatorial-auction-mechanisms.md)

## Proof depends on

- [Single-minded bidders and combinatorial auction mechanisms](../combinatorial-auctions/single-minded-bidders-and-combinatorial-auction-mechanisms.md)
- [Characterization of truthful mechanisms for single-minded bidders](../combinatorial-auctions/characterization-of-truthful-mechanisms-for-single-minded-bidders.md)
- [Mu'alem–Nisan: monotone building blocks and combinators for truthful auctions with known single-minded bidders](mualem-nisan-restricted-combinatorial-auctions.md)

## Sources

- Patrick Briest, Piotr Krysta and Berthold Vöcking, "Approximation Techniques for Utilitarian Mechanism Design", *SIAM Journal on Computing* 40(6), 2011, 1587–1622, [https://doi.org/10.1137/090772988](https://doi.org/10.1137/090772988) (the monotone FPTAS for knapsack and its application to single-minded multi-unit auctions, as stated in the abstract and introduction).
- Patrick Briest, Piotr Krysta and Berthold Vöcking, "Approximation techniques for utilitarian mechanism design", *Proceedings of the 37th Annual ACM Symposium on Theory of Computing (STOC 2005)*, 2005, 39–48, [https://doi.org/10.1145/1060590.1060597](https://doi.org/10.1145/1060590.1060597) (conference version).
