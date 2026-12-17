# Conitzer–Sandholm–Lang: the number of candidates at which coalitional weighted manipulation becomes hard

For constructive and destructive coalitional manipulation by weighted voters with complete information, Conitzer, Sandholm and Lang determine for each common voting protocol the exact number of candidates at which the problem becomes NP-complete: three, four, seven, or never.

**Theorem (Conitzer, Sandholm and Lang, 2007).** Voters have strict rankings of a finite candidate set $X$ with $|X| = m$ and nonnegative integer weights, encoded in binary (rational weights reduce to integers); a voter of weight $k$ counts as $k$ voters. The protocols are positional scoring rules $\langle \alpha_1 \ge \dots \ge \alpha_m \rangle$ (plurality $\langle 1, 0, \dots, 0 \rangle$, veto $\langle 1, \dots, 1, 0 \rangle$, Borda $\langle m-1, \dots, 0 \rangle$), maximin, Copeland (score $\sum_{j \ne i} C(i, j)$ with $C(i, j) = 1, 0, -1$ for a pairwise win, tie or loss), single transferable vote (STV, eliminating in each of $m - 1$ rounds a candidate with the lowest plurality score), plurality with run-off, the *cup* (a balanced binary tree with a schedule assigning candidates to leaves, known to the voters before they vote) and the *randomized cup* (schedule drawn uniformly at random after voting). In *constructive coalitional weighted manipulation* the input is the nonmanipulators' weighted votes, the manipulators' weights and a candidate $p$, and the question is whether the manipulators can vote so that $p$ wins; in the *destructive* version, so that a given candidate $h$ does not win. For deterministic protocols a manipulation counts as successful only if $p$ is the unique winner, respectively $h$ is not even tied for the win. For the randomized cup the input also contains $r \in [0, 1]$ and the question is whether $p$ wins with probability greater than $r$ (destructive: whether $h$ wins with probability less than $r$). Then, with the number of candidates as stated and arbitrarily many weighted voters:

1. Constructive manipulation is solvable in polynomial time for plurality and for the cup with a known schedule, for every number of candidates; it is NP-complete with $3$ candidates for every positional scoring rule $\langle \alpha_1, \alpha_2, \alpha_3 \rangle$ with $\alpha_2 \gt \alpha_3$ (in particular Borda and veto), the condition that excludes the plurality-equivalent vectors $\alpha_1 \gt \alpha_2 = \alpha_3$, which are positive affine images of plurality and give the same winners, and the constant vectors $\alpha_1 = \alpha_2 = \alpha_3$, under which all candidates always tie and no unique winner exists, for STV and for plurality with run-off; it is in P with $3$ candidates and NP-complete with $4$ candidates for Copeland and for maximin; and it is in P with $6$ candidates and NP-complete with $7$ candidates for the randomized cup.
2. Destructive manipulation is solvable in polynomial time for plurality and the cup and, by a monotonicity argument for score-based protocols, for veto, Borda, Copeland and maximin, for every number of candidates; it is NP-complete with $3$ candidates for STV and for plurality with run-off.

With a constant number of candidates, manipulation by a single voter, or by any coalition of unweighted voters, is in P, since only polynomially many effectively different vote combinations exist; this is why the hardness results require weights. The source states that its results do not depend on how the protocols break ties, and that its proofs do not depend on the unique-winner convention except for the Copeland hardness result.

## Expansion

The hardness proofs reduce from PARTITION, given integers $k_1, \dots, k_t$ summing to $2K$ in binary: the manipulators' weights are the $k_i$, and the nonmanipulators' votes are chosen so that $p$ wins, or $h$ is avoided, only if the manipulators' weight splits exactly in half between two rankings. Membership in NP holds because a vote vector can be guessed and evaluated, for the randomized cup over all constantly many schedules. The positive results for few candidates show that if any successful manipulation exists then one where all manipulators vote identically exists, so the manipulators need only try the constantly many rankings. Polynomiality for the cup with a known schedule follows by computing, bottom-up in the tree, the set of candidates that can win each subelection. For destructive manipulation of score-based protocols whose scores are monotone in each voter's ranking, it suffices for each $a \ne h$ to let all manipulators rank $a$ first and $h$ last and check whether $h$ loses.

Key unstated prerequisites needed before this node is ready for formalization:

- The protocols as defined above with weighted voters, and the unique-winner success condition for deterministic protocols.
- NP-completeness of PARTITION with binary-encoded integers.
- The identical-vote lemmas for Copeland and maximin with three candidates and for the randomized cup with six candidates, and the monotonicity criterion for destructive manipulation.

## Depends on

- [Greedy manipulation for score-based voting rules](../computational-social-choice/greedy-manipulation-for-score-based-voting-rules.md)

## Proof depends on

- [Greedy manipulation for score-based voting rules](../computational-social-choice/greedy-manipulation-for-score-based-voting-rules.md)
- [PARTITION reduces to CONSTRUCTIVE COALITIONAL WEIGHTED MANIPULATION for veto with three candidates](../../../TheoryOfComputation/np-completeness/set-systems-and-location/veto-weighted-coalitional-manipulation-with-thre/partition-dec-poly-many-one-red-coalitio.md)
- [PARTITION reduces to CONSTRUCTIVE COALITIONAL WEIGHTED MANIPULATION for Borda with three candidates](../../../TheoryOfComputation/np-completeness/set-systems-and-location/borda-weighted-coalitional-manipulation-with-thr/partition-dec-poly-many-one-red-coalitio.md)

## Sources

- Vincent Conitzer, Tuomas Sandholm and Jérôme Lang, "When are elections with few candidates hard to manipulate?", Journal of the ACM 54(3) (2007), Article 14, [https://doi.org/10.1145/1236457.1236461](https://doi.org/10.1145/1236457.1236461) (main results; numbered locators on the next bullet).
- Vincent Conitzer, Tuomas Sandholm and Jérôme Lang, "When are elections with few candidates hard to manipulate?", author-hosted manuscript of the journal version, [http://www.lamsade.dauphine.fr/%7Elang/papers/csl08.pdf](http://www.lamsade.dauphine.fr/%7Elang/papers/csl08.pdf) (protocols in Section 2; Definitions 1–2, the unique-winner convention and its footnote in Section 3; Proposition 1; Theorems 1–11 in Section 4.1; Theorem 12, Corollary 2 and Theorems 13–14 in Section 4.2).
