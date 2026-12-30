# Destructive control by adding a limited number of candidates

Fix a [voting system](voting-systems-and-unique-winners.md) $\mathcal E$; winners and unique winners below are those of $\mathcal E$. An instance consists of a set $C$ of qualified candidates, a distinguished candidate $c \in C$, a set $D$ of spoiler candidates with $C \cap D = \emptyset$, a list $V$ of ballots over $C \cup D$, and a bound $k \in \mathbb N$.

- *Question:* is there a set $D' \subseteq D$ with $|D'| \le k$ such that $c$ is not the unique winner of the election
  $(C \cup D', V)$?

The set of instances whose answer is yes is a decision problem. It is the destructive variant of the bounded problem of
adding candidates: the constructive bounded problem asks instead that $c$ be the unique winner, and the
[unbounded problem](control-by-adding-candidates.md) does not bound the number of spoilers.

## Depends on

- [Voting systems and unique winners](voting-systems-and-unique-winners.md)

## Related topics

- [Control by adding candidates](control-by-adding-candidates.md): the unbounded constructive and destructive problems.
- [Constructive Control By Adding Candidates](../election-control/constructive-control-by-adding-candidate.md): the
  constructive bounded problem, in Lean.
- [Destructive Control By Adding Candidates](../election-control/destructive-control-by-adding-candidates.md): the
  bounded variant in Lean whose goal is that $c$ is not a winner at all.

## Sources

- F. Brandt, V. Conitzer, U. Endriss, J. Lang and A. D. Procaccia (eds.), *Handbook of Computational Social Choice*, Cambridge University Press, 2016, Chapter 7: P. Faliszewski and J. Rothe, "Control and bribery in voting", read in the authors' free online version of the book, <https://www.cse.unsw.edu.au/~haziz/comsoc.pdf>: Section 7.3.1, Definition 7.1 (p. 150; the bounded problem f-CCAC, with spoilers disjoint from the qualified
  candidates and a bound $k \in \mathbb N$), and Section 7.3.2 (p. 156; for each constructive problem the destructive
  variant, whose goal is "to preclude a given candidate from being the unique winner").
