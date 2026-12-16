# Unique Nash and total-utility harvests

Let $I$ be a nonempty finite set of $n$ users,
let $S>0$ be the initial stock and let $d_i>0$ be user $i$'s log-continuation weight. A harvest
profile $x$ is admissible when every $x_i>0$ and the remaining stock $S-\sum_i x_i$ is positive.
It is a Nash allocation when it is admissible and no user $i$ gains, in
$\log x_i + d_i\log(S-\sum_j x_j)$, by changing only its own harvest to some $y>0$ that keeps
the remaining stock positive. There is exactly one Nash allocation: user $i$ harvests $R/d_i$,
where $R=S/(1+\sum_i1/d_i)$ is the remaining stock. Over admissible profiles, total utility
$\sum_i\bigl(\log x_i + d_i\log(S-\sum_j x_j)\bigr)$ is maximised exactly at the profile giving
every user $g=S/(n+\sum_i d_i)$, which leaves $G=g\sum_i d_i$. With two or more users $R\lt G$:
the coordinated allocation leaves strictly more stock, even if the continuation weights differ.
These are one-season choices with a specified log continuation, not a claim about arbitrary
future policies.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016 edition, Example 4.3.2, p. 82, concerns a shared resource externality. The decentralized and coordinated log-harvest formulas are proved here.
