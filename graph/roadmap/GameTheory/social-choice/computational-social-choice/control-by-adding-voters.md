# Control by adding voters

Fix a [voting system](voting-systems-and-unique-winners.md) $\mathcal E$; winners and unique winners below are those of $\mathcal E$. An instance consists of a set $C$ of candidates, a distinguished candidate $c \in C$, a list $V$ of registered voters' ballots and a list $W$ of unregistered voters' ballots, both over $C$, and a positive integer $k \le |W|$.

- *Constructive control:* is there a sublist $W'$ of $W$ with at most $k$ ballots whose registration makes $c$ the unique winner of the election with candidates $C$ and the ballots of $V$ and $W'$?
- *Destructive control:* is there a sublist $W'$ of $W$ with at most $k$ ballots whose registration makes $c$ not the unique winner of that election?

The set of instances whose answer is yes is a decision problem, with ballots coded as a list.

## Depends on

- [Voting systems and unique winners](voting-systems-and-unique-winners.md)

## Related topics

- [Constructive Control By Adding Voters](../election-control/constructive-control-by-adding-voters.md) and [Destructive Control By Adding Voters](../election-control/destructive-control-by-adding-voters.md): the variants with any budget $k \ge 0$ whose destructive goal is that $c$ is not a winner at all.

## Sources

- E. Hemaspaandra, L. A. Hemaspaandra and J. Rothe, *Anyone but him: the complexity of precluding an alternative*, Artificial Intelligence 171 (2007); read as arXiv:cs/0507027v5, <https://arxiv.org/abs/cs/0507027v5>, which its listing states is identical to Version 4 apart from an appendix correcting a later proof: Section 3, "Control by Adding Voters". The constructive problems and the notions of control follow J. J. Bartholdi III, C. A. Tovey and M. A. Trick, "How hard is it to control an election?", *Mathematical and Computer Modelling* 16 (1992), 27–40, not read here.
