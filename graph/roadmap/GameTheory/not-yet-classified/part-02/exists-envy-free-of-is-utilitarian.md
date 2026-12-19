# Envy-free prices for a utilitarian assignment

Consider a fair-division problem with money:
players $1, \dots, n$ with $n \ge 1$, a finite set $K$ of objects, a nonempty set of admissible
assignments $(B_1, \dots, B_n)$ of pairwise disjoint bundles covering $K$, closed under permuting
the bundles among the players, bids $b_i(S)$ of each player $i$ for each bundle $S$, and a total
cost $C$. Let $(B_1, \dots, B_n)$ be a utilitarian assignment: it is admissible and maximizes
$\sum_i b_i(B_i)$ over the admissible assignments. Then:

1. there are contributions $c_1, \dots, c_n$ with $\sum_i c_i = C$ that are envy-free for
   $(B_1, \dots, B_n)$, that is, $b_i(B_j) - c_j \le b_i(B_i) - c_i$ for all players $i$ and $j$;
2. if moreover $(B_1, \dots, B_n)$ satisfies the qualification condition,
   $C \le \sum_j b_i(B_j)$ for every player $i$, there are contributions $c_1, \dots, c_n$ with
   $\sum_i c_i = C$ that are envy-free for $(B_1, \dots, B_n)$ and satisfy $c_i \le b_i(B_i)$
   for every player $i$.

## Sources

- derived here, for the outcome of the compensation procedure of C.-J. Haake, M. G. Raith and F. E. Su, "Bidding for envy-freeness: A procedural approach to n-player fair-division problems", *Social Choice and Welfare* 19 (2002), 723–749 (read in the published version hosted by Harvey Mudd College), Section 3 (pp. 728–729), Section 4, Lemmas 1 and 2 and Theorems 1, 2 and 4 (pp. 731–737), and Section 5 (p. 737), which is stated there for the contributions the procedure produces from the bids for a utilitarian assignment, with the second part under the qualification condition (its Assumption 3).
