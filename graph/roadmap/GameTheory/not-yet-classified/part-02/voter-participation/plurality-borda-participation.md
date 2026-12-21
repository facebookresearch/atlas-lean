# One voter cannot lose by joining under plurality or Borda

In a finite multiset of strict ballots on $m+1$ candidates, $m$ natural, plurality gives one
point only to the first choice. Borda gives $m+1$ to the first and one fewer at each lower
position, ending at one: at zero-based rank $i$ the weight is $\max(m+1-i,0)$. For either
rule, with fixed least-label tie priority, adding one truthful ballot cannot elect a candidate
its voter ranks below the previous winner.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of 13 December 2016, pp. 216 and 222, describe the rules. Exercise 13.6, p. 231, asks for the participation conclusions; the fixed-priority proof is given here.
