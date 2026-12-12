# Control by partition of candidates

Fix a [voting system](voting-systems-and-unique-winners.md) $\mathcal E$; winners and unique winners below are those of $\mathcal E$. Fix also a [tie-handling rule](ties-eliminate-and-ties-promote.md), Ties-Eliminate or Ties-Promote. An instance consists of a set $C$ of candidates, a distinguished candidate $c \in C$ and a list $V$ of ballots over $C$. A partition of $C$ into $C_1$ and $C_2$, an ordered pair of disjoint sets with union $C$, either of which may be empty, gives a sequential two-stage election: the survivors of the subelection $(C_1, V)$ move forward to face the candidates of $C_2$ in the final election, with voter set $V$.

- *Constructive control:* is there a partition of $C$ into $C_1$ and $C_2$ such that $c$ is the unique winner of the final election?
- *Destructive control:* is there a partition of $C$ into $C_1$ and $C_2$ such that $c$ is not the unique winner of the final election?

The set of instances whose answer is yes is a decision problem, with ballots coded as a list. Each tie-handling rule gives
its own problem, for instance constructive control by partition of candidates in model TE.

## Depends on

- [Voting systems and unique winners](voting-systems-and-unique-winners.md)
- [Ties-Eliminate and Ties-Promote](ties-eliminate-and-ties-promote.md)

## Sources

- E. Hemaspaandra, L. A. Hemaspaandra and J. Rothe, *Anyone but him: the complexity of precluding an alternative*, Artificial Intelligence 171 (2007); read as arXiv:cs/0507027v5, <https://arxiv.org/abs/cs/0507027v5>, which its listing states is identical to Version 4 apart from an appendix correcting a later proof: Section 3, "Control by Partition of Candidates"; Section 4, the proof of Theorem 4.26, which outputs the partition $(\emptyset, C)$ (empty parts). The constructive problems and the notions of control follow J. J. Bartholdi III, C. A. Tovey and M. A. Trick, "How hard is it to control an election?", *Mathematical and Computer Modelling* 16 (1992), 27–40, not read here.
