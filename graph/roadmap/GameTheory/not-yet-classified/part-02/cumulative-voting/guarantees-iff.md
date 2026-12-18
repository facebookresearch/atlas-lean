# Sharp threshold for a prescribed set of seats

Fix a finite candidate set with more than $k$ candidates, two groups of $m$ and $n$ voters,
and $L$ indivisible votes per voter, with all counts natural. Let a specified set of $t$
candidates satisfy $1\le t\le k$. The group can guarantee every member of that set in every
valid top-$k$ committee exactly when $nL<(k+1-t)\lfloor mL/t\rfloor$. Here the difference
is $\max(k+1-t,0)$ in natural arithmetic. Equality does not suffice under arbitrary
tie-breaking. Every token must be cast, and multiple tokens per candidate are allowed.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of 13 December 2016, notes on p. 230 and Exercise 13.8 on p. 231, state and ask to prove the proportional floor. This sharp integer criterion and converse are proved here.
