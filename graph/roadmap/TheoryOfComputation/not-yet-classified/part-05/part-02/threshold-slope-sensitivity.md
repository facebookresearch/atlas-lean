# The slope signs bound the sensitivity of a threshold decision

Let a real score $p$ on $n$ uniform signs strictly represent a sign-valued decision $f$:
$f(x)p(x)>0$ everywhere. For each position $i$ take a sign-valued table $d_i$ independent
of bit $i$, agreeing with the sign of the slope of $p$ along that bit whenever the slope
is nonzero. Then the square of the total influence of $f$ is at most $n$ plus the sum of
the total influences of the $d_i$. Here influence counts expected changes under single
bit flips, and the slope is half the positive-end minus negative-end score.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 5.45(a–d), p. 139, asks for slope-sign influence estimates in a degree induction for polynomial threshold functions. Theorem 5.37, p. 134, gives an asymptotic sensitivity result. The finite recurrence for a supplied score with arbitrary admissible signs at zero slope is proved here.
