# Welfare-maximizing knapsack auctions are truthful

Let $I$ be a finite set of bidders with public weights $w_i\ge0$ and public capacity $C\ge0$. Bids and true service values are nonnegative reals. A set $S\subseteq I$ is feasible when $\sum_{j\in S}w_j\le C$. For each bid profile $b$, choose one feasible $S(b)$ maximizing $\sum_{j\in S} b_j$. This maximum is attained: the feasible family is finite and contains the empty set.

Every such choice rule is monotone in each bidder’s own bid. With other bids fixed, a winner at $z$ remains a winner at every $z'>z$, even if a different optimal set is chosen. Charge each winner its critical bid and each loser zero. The resulting auction is DSIC, individually rational and normalized; on this real bid domain the charges agree with normalized Myerson payments.

## Proof sketch

Fix $i$ and $b_{-i}$. Let $A$ be the maximum total bid over feasible sets omitting $i$. If $w_i>C$, no feasible set contains $i$, so no bid serves it and its payment is zero. Otherwise let $B$ be the maximum total **other** bid over feasible sets containing $i$. Both maxima exist. Removing $i$ preserves feasibility, so $0\le B\le A$.

The best welfare with $i$ is $z+B$; without $i$ it is $A$. Below $A-B$ every maximizer excludes $i$, above $A-B$ every maximizer includes it, and at equality either choice can be optimal. This compares the winning allocation to **all** feasible allocations without $i$, not just to the previously selected one. Apply the binary critical-payment theorem on each slice.

The cutoff is a real infimum, not necessarily a least winning integer. For capacity one and two unit-weight bidders, if a rival bids $8$ and wins the tie, the other bidder wins at real bids strictly greater than $8$. Its real cutoff is $8$; on a nonnegative integer grid its first winning bid is $9$.

## Depends on

- [Critical bid of a binary monotone allocation rule](critical-bid-of-a-binary-monotone-allocation-rule.md)
- [Dominant-strategy incentive compatibility of a single-parameter auction](../myerson-s-lemma-and-revenue-equivalence/dsic.md)
- [Myerson payment of an allocation rule](../myerson-s-lemma-and-revenue-equivalence/myerson-payment.md)

## Proof depends on

- [Critical-bid mechanisms are truthful and coincide with Myerson payments](critical-bid-mechanisms-are-truthful-and-coincide-with-myerson-payments.md)

## Sources

- T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford, Fall 2013, [Lecture 4](https://timroughgarden.org/f13/l/l4.pdf), §§1.1–1.4 (feasible sets, exact optimization and critical bids); Lecture 3, Theorem 4.3.
