# First-step equation for the killing probability

For nonnegative birth and death rates
`b`, `d` and a positive killing rate `κ`, the probability `P = killingProb b d κ 1` that the linear
birth–death process with killing started from one individual is ever killed solves the first-step
equation `(b + d + κ) P = d · 0 + b (1 - (1 - P)²) + κ · 1`, and it is the only number in
`[0, 1]` that solves it. The equation is the first-step analysis of Weissman, Desai, Fisher and
Feldman (2009, Appendix C, Eq. (50)): its terms are the first event, at total rate `b + d + κ`, a
death (after which the process is never killed), a birth (after which each of the two individuals
is killed with probability `P`, independently) or a killing.
