# Exact robustness margin of a divisor seat vector

Let $s_i$ be the seats held by
party $i$ and $v_i$ its integer vote count. Among positive seat counts, the weakest accepted
quotient at $i$ is $v_i/s_i$; the next available quotient at $j$ is $v_j/(s_j+1)$. Keep the
allocation when these tie. Assume all seated parties have a vote, the original allocation
is valid, and some seated party has a distinct rival. The fewest transfers making it invalid
is the minimum, over such ordered pairs, of one plus the integer quotient of
$v_i(s_j+1)-v_js_i$ by $s_i+s_j+1$. Here the numerator is nonnegative by validity.
The total number of seats is fixed; this criterion changes the allocation only on a strict
quotient crossing, not on a discretionary cutoff tie.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016 edition, Exercise 13.8, p. 231, asks about representation under cumulative voting. The transfer margin for the distinct divisor rule is proved here.
