# Control by partition of voters

Fix a [voting system](voting-systems-and-unique-winners.md) $\mathcal E$; winners and unique winners below are those of $\mathcal E$. Fix also a [tie-handling rule](ties-eliminate-and-ties-promote.md), Ties-Eliminate or Ties-Promote. An instance consists of a set $C$ of candidates, a distinguished candidate $c \in C$ and a list $V$ of ballots over $C$. A partition of $V$ into $V_1$ and $V_2$, a split of the list $V$ into two sublists, either of which may be empty, gives a hierarchical two-stage election: the survivors of the subelections $(C, V_1)$ and $(C, V_2)$, the nominees of the two subcommittees, run against each other in the final election, with voter set $V$.

- *Constructive control:* is there a partition of $V$ into $V_1$ and $V_2$ such that $c$ is the unique winner of the final election?
- *Destructive control:* is there a partition of $V$ into $V_1$ and $V_2$ such that $c$ is not the unique winner of the final election?

The set of instances whose answer is yes is a decision problem, with ballots coded as a list. Each tie-handling rule gives
its own problem, for instance constructive control by partition of voters in model TE.

## Depends on

- [Voting systems and unique winners](voting-systems-and-unique-winners.md)
- [Ties-Eliminate and Ties-Promote](ties-eliminate-and-ties-promote.md)

## Sources

- E. Hemaspaandra, L. A. Hemaspaandra and J. Rothe, *Anyone but him: the complexity of precluding an alternative*, Artificial Intelligence 171 (2007); read as arXiv:cs/0507027v5, <https://arxiv.org/abs/cs/0507027v5>, which its listing states is identical to Version 4 apart from an appendix correcting a later proof: Section 3, "Control by Partition of Voters" and the paragraph after it; Section 4, the proofs of Theorems 4.18 to 4.20, which output the partition $(V, \emptyset)$ (empty parts). The constructive problems and the notions of control follow J. J. Bartholdi III, C. A. Tovey and M. A. Trick, "How hard is it to control an election?", *Mathematical and Computer Modelling* 16 (1992), 27–40, not read here.
