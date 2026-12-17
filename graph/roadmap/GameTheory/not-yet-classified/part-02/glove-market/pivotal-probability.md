# Pivotal probability for a right-glove supplier

Choose a uniformly random ordering of all $n$ players of a finite type with decidable
equality. For a supplier $i$ distinct from the holder $h$ of $c$ left gloves, let $d$ be
$\min(c,n-1)$. The probability that $h$ occurs before $i$ and the zero-based rank of $i$ is
at most $c$ equals $d(d+1)/(2n(n-1))$. This is exactly the event that $i$ adds a pair.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft of 13 December 2016, §12.3.2, p. 208, gives the uniform-order interpretation; Exercise 12.1, p. 215, specifies two gloves. This event and its capacity-dependent probability are derived here.
