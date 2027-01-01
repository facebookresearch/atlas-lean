# Moulin's Condorcet no-show paradox

With at least four alternatives, every single-valued voting rule that elects the Condorcet winner whenever one exists can punish some voter for participating: abstaining yields an outcome that voter strictly prefers.

**Setting.** Let $A$ be finite and nonempty with $m=|A|$. Electorates are finite nonempty sets of voters with strict linear orders on $A$; a resolute voting rule $F$ assigns one alternative to each such profile. $F$ is Condorcet-consistent if, whenever some $a$ beats every other alternative by strict majority, $F$ selects $a$. $F$ satisfies participation if for every profile $P$ and every voter $i$ in it, with $P_{-i}$ the profile without $i$ (nonempty),

$$
F(P)\ \succeq_i\ F(P_{-i}).
$$

**Theorem (Moulin 1988).** If $m\ge 4$, no resolute Condorcet-consistent voting rule satisfies participation; a violation already occurs on electorates of at most $25$ voters. If $1\le m\le 3$, there are resolute Condorcet-consistent rules satisfying participation, for example maximin with a fixed tie-breaking order.

**Conventions.** Participation compares the outcome with and without one voter, holding all other ballots fixed; a strict preference for the outcome without $i$ is the no-show paradox. The voter bound refers to the construction in the original proof.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Fix four alternatives and build a base profile with a majority cycle so that Condorcet consistency is silent there.
- Add groups of voters with carefully chosen rankings, using Condorcet consistency to determine outcomes after each addition.
- Use participation along a chain of additions to derive contradictory requirements on the outcome of the base profile.
- For three alternatives, verify participation of maximin with tie-breaking directly.

## Sources

- Moulin, H. (1988). Condorcet's principle implies the no show paradox. Journal of Economic Theory 45, 53-64 (original source; no verified link available).
- Related record on Condorcet-consistent aggregation: [A Consistent Extension of Condorcet's Election Principle (Young and Levenglick, SIAM J. Appl. Math. 1978)](https://doi.org/10.1137/0135023).
