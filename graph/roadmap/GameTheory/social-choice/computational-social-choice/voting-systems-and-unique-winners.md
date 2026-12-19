# Voting systems and unique winners

An *election* is a pair $(C, V)$ of a finite set $C$ of candidates and a finite list $V$ of voters' ballots over $C$. For
plurality and Condorcet voting a ballot is a strict preference order on $C$: irreflexive, antisymmetric, complete and
transitive. For approval voting it is a 0-1 vector over $C$, saying yes or no to each candidate. $V$ is formally a
multiset: two voters may cast the same ballot. A *voting system* is a function that maps every election to the set of
candidates who win it, which may be empty or have several members. A candidate is the *unique winner* of an election
when it is the only member of that set.

When an election $(C', V)$ is formed from ballots over a larger set $C \supseteq C'$, as in adding or deleting candidates and
in subelections, each ballot is replaced by its restriction to $C'$: the induced preference order or the restricted
0-1 vector.

In decision problems about elections, the ballots are given as a list, one voter at a time; repeated ballots are not
compressed into binary counts.

## Related topics

- [Plurality Rule](../election-control/plurality-rule.md): each candidate with the maximum number of first places wins.
- [Condorcet Rule](../election-control/condorcet-rule.md): a candidate wins when it defeats every other candidate by a
  strict majority in their pairwise election.
- [Approval voting](approval-voting.md)
- [Election Rule](../election-control/election-rule.md): the Lean form of a voting system on the active candidates and voters.

## Sources

- E. Hemaspaandra, L. A. Hemaspaandra and J. Rothe, *Anyone but him: the complexity of precluding an alternative*, Artificial Intelligence 171 (2007); read as arXiv:cs/0507027v5, <https://arxiv.org/abs/cs/0507027v5>, which its listing states is identical to Version 4 apart from an appendix correcting a later proof: Section 2 (elections, preference profiles and voting systems), footnote 5 (restricted ballots) and the
  paragraph after the first problem of Section 3 (ballots coded as a list).
