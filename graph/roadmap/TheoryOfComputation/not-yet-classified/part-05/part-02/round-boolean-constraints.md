# Conditional-expectation rounding of a Boolean CSP

Suppose each constraint is given
by a Boolean payoff on its list of distinct variables. Start with one sign mean in $[-1,1]$
per variable and evaluate each constraint by its multilinear expansion. Some deterministic
assignment has average payoff at least the initial multilinear value, as successively fixing
variables to the sign giving the larger current score shows; the theorem states only existence.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercises 7.20(c) and 7.21, pp. 198–199, ask for the multilinear interpretation of a Boolean randomized assignment and its derandomization without loss of value. The finite existence guarantee is proved here, not a representation-level runtime bound.
