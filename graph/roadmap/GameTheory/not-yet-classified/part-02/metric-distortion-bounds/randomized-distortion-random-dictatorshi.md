# With at least two candidates, random dictatorship has metric distortion 3 - 2/n

Let $V$
be a finite nonempty set of
$n$ voters and $C$ a finite set of at least two candidates. A pseudometric $d$ on the disjoint
union $V \sqcup C$ places the voters and candidates, and a ranking profile $\sigma$, in which each
voter $v$ ranks the candidates by a strict total order $\succ_v$, is consistent with $d$ if
$d(v, a) < d(v, b)$ implies $a \succ_v b$. The social cost of a candidate $c$ is
$\mathrm{SC}(c, d) = \sum_{v \in V} d(v, c)$. A randomized voting rule $f$ assigns to each profile
$\sigma$ a probability distribution $f(\sigma)$ on $C$, and its distortion is the supremum, over
the profiles $\sigma$ and the pseudometrics $d$ consistent with them, of
$\sum_c f(\sigma)(c)\, \mathrm{SC}(c, d) / \min_c \mathrm{SC}(c, d)$, in $[0, \infty]$, with
$0/0 = 1$ and $x/0 = \infty$ for $x > 0$. Random dictatorship picks a voter uniformly at random and
outputs the candidate that this voter ranks first. Then:

1. random dictatorship has distortion exactly $3 - \tfrac{2}{n}$;
2. if $n$ is even and there are exactly two candidates, every randomized voting rule has
   distortion at least $2$.

## Sources

- derived here, for Theorems 1 and 5, both with $\alpha = 1$, and the example in the proof of Theorem 5 of E. Anshelevich and J. Postl, *Randomized social choice functions under metric preferences*, Journal of Artificial Intelligence Research 58 (2017) 797–827 (the published article, read on the journal's site), Section 3 (pp. 806 and 809), which are stated there for $\alpha$-decisive metric spaces, in which every agent's distance to her first choice is at most $\alpha$ times her distance to her second choice, general metrics being the case $\alpha = 1$: Theorem 5 bounds the distortion of random dictatorship by $2 + \alpha - 2|W^*|/n$, for the least positive number $|W^*|$ of agents who rank an alternative first, the example attains this bound on two alternatives, and Theorem 1 bounds the distortion of every randomized rule below by $1 + \alpha$, on two alternatives and an even number of agents.
