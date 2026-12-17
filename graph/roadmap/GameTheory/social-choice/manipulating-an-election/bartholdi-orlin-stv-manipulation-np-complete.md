# Bartholdi–Orlin: manipulating single-winner single transferable vote is NP-complete

Under single-seat single transferable vote (successive elimination of the candidate with the fewest votes), deciding whether one voter, knowing the sincere complete rankings of all other voters, can cast a ranking that elects a given candidate is NP-complete, by a reduction from exact cover by 3-sets.

**Theorem (Bartholdi and Orlin, 1991).** An election consists of a finite set $C$ of candidates and a finite multiset $V$ of voters, each a strict, transitive and complete ranking of $C$. Single transferable vote for $k$ seats gives each ballot weight $1$ and credits it to its first viable candidate, sets the quota $\lceil |V|/(k+1) + 1 \rceil$, and repeatedly either elects a candidate whose score reaches the quota (transferring its excess) or, if none does, defeats a candidate of lowest score and transfers each ballot credited to it to the next viable candidate on that ballot, until the elected and still viable candidates number $k$. For $k = 1$ this is *successive elimination*: a candidate with a majority of the ballots is never of lowest score, so the winner is the last candidate left after eliminating, one at a time, a candidate with the fewest ballots currently credited to it. To make the winner well defined, ties for the lowest score are broken by a linear order $\succ$ of $C$ given as part of the input: among the candidates of lowest current score, the one lowest in $\succ$ is eliminated. The problem EFFECTIVE PREFERENCE asks: given $C$, $\succ$, a distinguished candidate $c \in C$, and the sincere rankings $V$ of the other voters, is there one ranking of $C$ which, tallied together with $V$ under successive elimination with this tie rule, makes $c$ the winner? This problem is NP-complete, and its hardness holds for every choice of $\succ$. The source describes the procedure as eliminating a candidate of lowest score without fixing a tie rule; its reduction is insensitive to that choice, as explained below.

The manipulator casts a single complete strict ranking; the question is whether $c$ itself is elected, not merely whether some outcome is improved.

## Expansion

Membership in NP holds because a candidate ranking can be tallied in polynomial time with the given tie rule, which makes the winner a polynomial-time computable function of the ballots. For hardness, an instance of exact cover by 3-sets, a set $S$ with $|S| = n$ and subsets $S_1, \dots, S_m$ of size $3$, is turned into an election with $5m + n + 3$ candidates: two possible winners $c$ and $w$; *first losers* $a_i, \bar a_i$; a *second line* $b_i, \bar b_i$; a *$w$-bloc* $d_0, d_1, \dots, d_n$; and *garbage collectors* $g_i$, with blocks of voters of prescribed sizes such as $12m$ voters ranking $c$ first, $12m - 1$ ranking $w$ first and $10m + 2n/3$ ranking $d_0$ first. The construction ensures that the first $3m$ eliminations consist of all $a_i, \bar a_i$ and exactly one of $b_i, \bar b_i$ for each $i$, that the manipulator's ballot, by placing $a_i$ or $\bar a_i$ in position $i$, chooses which of $b_i, \bar b_i$ is eliminated, and that $c$ wins if and only if the indices $j$ with $b_j$ eliminated among the first $3m$ candidates form an exact cover. The proof follows the elimination order by comparing scores, for instance $6m + 4i + 1$, $6m + 4i + 2$ and $6m + 4i + 3$ in the inductive step of Lemma 2. Its correctness argument (Lemma 1) uses only comparisons that hold whatever the tie rule: the first $3m$ eliminated candidates come from the $a_i, \bar a_i, b_i, \bar b_i$, all of score below $12m - 1$, while every $w$-bloc candidate must reach $12m$ to stay ahead of $w$ at $12m - 1$; and after $w$ is eliminated, $c$ has at least $24m - 1$ votes, the $w$-bloc candidates with $12m$ votes each are eliminated before $c$ in some order, after which $c$ has at least $(12n + 36)m - 1$ votes, more than the at most $32m$ of any remaining candidate, and every later elimination transfers votes to $c$. So $c$ wins under one tie rule exactly when the indices $J$ form an exact cover, and the same holds under every other tie rule.

Key unstated prerequisites needed before this node is ready for formalization:

- Single transferable vote as an algorithm with quota, transfers and elimination, its single-seat specialization, and a convention for breaking ties for lowest score.
- NP-completeness of exact cover by 3-sets.
- The voter blocks of the construction and the two lemmas that control the first $3m$ eliminations and relate $c$'s victory to an exact cover.

## Depends on

None.

## Proof depends on

- [EXACT COVER BY 3-SETS is NP-complete](../../../TheoryOfComputation/np-completeness/set-systems-and-location/exact-cover-by-3-sets/exact-cover-by3-sets-np-complete.md)

## Sources

- John J. Bartholdi III and James B. Orlin, "Single transferable vote resists strategic voting", Social Choice and Welfare 8(4) (1991), 341–354, [https://doi.org/10.1007/BF00183045](https://doi.org/10.1007/BF00183045) (EFFECTIVE PREFERENCE in Section 1; STV procedure in Section 2, Figures 1–4; Theorem 1 and Lemmas 1–2 in Section 3).
