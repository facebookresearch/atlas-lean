# Control by adding candidates

Fix a [voting system](voting-systems-and-unique-winners.md) $\mathcal E$; winners and unique winners below are those of $\mathcal E$. An instance consists of a set $C$ of qualified candidates, a distinguished candidate $c \in C$, a set $D$ of possible spoiler candidates and a list $V$ of ballots over $C \cup D$.

- *Constructive control:* is there a set $D' \subseteq D$ of spoilers whose entry, giving the election $(C \cup D', V)$, makes $c$ the unique winner?
- *Destructive control:* is there a set $D' \subseteq D$ whose entry makes $c$ not the unique winner of $(C \cup D', V)$?

The set of instances whose answer is yes is a decision problem, with ballots coded as a list. The number of spoilers that enter is not bounded.

## Depends on

- [Voting systems and unique winners](voting-systems-and-unique-winners.md)

## Related topics

- [Constructive Control By Adding Candidates](../election-control/constructive-control-by-adding-candidate.md) and [Destructive Control By Adding Candidates](../election-control/destructive-control-by-adding-candidates.md): the variants that add at most $k$ spoilers and whose destructive goal is that $c$ is not a winner at all.

## Sources

- E. Hemaspaandra, L. A. Hemaspaandra and J. Rothe, *Anyone but him: the complexity of precluding an alternative*, Artificial Intelligence 171 (2007); read as arXiv:cs/0507027v5, <https://arxiv.org/abs/cs/0507027v5>, which its listing states is identical to Version 4 apart from an appendix correcting a later proof: Section 3, "Control by Adding Candidates". The constructive problems and the notions of control follow J. J. Bartholdi III, C. A. Tovey and M. A. Trick, "How hard is it to control an election?", *Mathematical and Computer Modelling* 16 (1992), 27–40, not read here.
