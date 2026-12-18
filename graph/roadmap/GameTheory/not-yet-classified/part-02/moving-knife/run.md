# Earliest-stop runs on the unit cake

Fix a player type with decidable equality. A call rule gives a real stopping point for each
player, given the past winners and right endpoints (latest first), the finite remaining player
set and the current left endpoint. A run starts with those data and records its awards as a
chronological list of triples (winner, left endpoint, right endpoint). With one player left,
that player takes the interval up to $1$. With at least two players, each call must be between
the current left endpoint and $1$. Any player attaining the earliest call can take that prefix;
play resumes at that cut without its winner. There is no run from an empty player set.
The record specifies endpoints and recipients, not anyone's valuation.

## Sources

- A. R. Karlin and Y. Peres, *Game Theory, Alive*, [author-hosted draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, §11.1, p. 194. The book describes successive left-to-right sweeps: the first caller receives the prefix. The history-indexed rules, finite lists of awards and nondeterministic resolution of ties are defined here.
