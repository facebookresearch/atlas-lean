# One player's safe moving-knife call

Let a distinguished player $i$ have an atomless probability valuation $V$ supported on the
unit interval, and let the player type have decidable equality. A rule for the other players
may depend on the previous winners and cuts, the active set $S$, the left endpoint $x$, and
the caller. For $x\in[0,1]$ and $k=|S|>0$, the safe rule tells $i$ to call at the first
$y\in[x,1]$ for which $V((x,y])=V((x,1])/k$. Every other call is left unchanged. Only
rounds with at least two active players use calls. As a total function the cut query defaults
to $x$ outside its admissible range; real division at zero returns zero.

## Sources

- A. R. Karlin and Y. Peres, *Game Theory, Alive*, [author-hosted draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, §11.1, Definition 11.1.3, p. 194. For continuous cumulative valuations of total mass one, the book prescribes the earliest proportional cut of the remaining cake. The total cut function and its combination with arbitrary history-dependent calls are defined here; the book needs no rule for inadmissible inputs.
