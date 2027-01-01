# Control by deleting candidates

Fix a [voting system](voting-systems-and-unique-winners.md) $\mathcal E$; winners and unique winners below are those of $\mathcal E$. An instance consists of a set $C$ of candidates, a distinguished candidate $c \in C$, a list $V$ of ballots over $C$, and a positive integer $k < |C|$.

- *Constructive control:* is there a set $A \subseteq C$ with $|A| \le k$ whose deletion, giving the election $(C \setminus A, V)$, makes $c$ the unique winner?
- *Destructive control:* is there a set $A \subseteq C \setminus \{c\}$ with $|A| \le k$ whose deletion makes $c$ not the unique winner of $(C \setminus A, V)$?

The set of instances whose answer is yes is a decision problem, with ballots coded as a list. The source requires explicitly that the destructive question never deletes $c$.

## Depends on

- [Voting systems and unique winners](voting-systems-and-unique-winners.md)

## Related topics

- [Constructive Control By Deleting Candidates](../election-control/constructive-control-by-deleting-candida.md) and [Destructive Control By Deleting Candidates](../election-control/destructive-control-by-deleting-candidat.md): the variants with any budget $k \ge 0$, in which $c$ is never deleted and the destructive goal is that $c$ is not a winner at all.

## Sources

- E. Hemaspaandra, L. A. Hemaspaandra and J. Rothe, *Anyone but him: the complexity of precluding an alternative*, Artificial Intelligence 171 (2007); read as arXiv:cs/0507027v5, <https://arxiv.org/abs/cs/0507027v5>, which its listing states is identical to Version 4 apart from an appendix correcting a later proof: Section 3, "Control by Deleting Candidates" and the paragraph after it. The constructive problems and the notions of control follow J. J. Bartholdi III, C. A. Tovey and M. A. Trick, "How hard is it to control an election?", *Mathematical and Computer Modelling* 16 (1992), 27–40, not read here.
