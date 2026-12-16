# Properties of the killed-walk power of a constraint graph

Let `G` be a constraint graph on a
finite vertex set with `d` ports per vertex, and let `t ≥ 1`. There are coordinates `c` that inject
each radius-`t` neighbourhood into `Fin ((d + 1) ^ t)` such that:
* the opinion of an alphabet symbol `A` at `a` about `w` is `some (A (c a w))` when `w` lies within
  distance `t` of `a`, and `none` otherwise, and every assignment to a neighbourhood is the opinion
  of some symbol;
* powered edges `(a, τ)`, with `τ` a string of `5t` pairs of a port and a value in `Fin t`, are
  equal exactly when their starts and strings are;
* the walk from `a` follows the ports of `τ`; the killed run is `none` exactly when no value of `τ`
  is `0`, and then the powered edge is an always-accepting loop at `a`; if step `k` is the first
  with value `0`, the powered edge ends at the walk's vertex after `k + 1` steps, and its constraint
  holds exactly when the local test passes at every traversed port up to step `k`, between the
  opinions of the two endpoints;
* every vertex has `(dt)^(5t)` outgoing powered edges, and there are `|V| (dt)^(5t)` in all;
* when `d > 0`, under a uniformly random string the ports and values of any sets `J` and `S` of
  steps take given values with probability `d^(-|J|) t^(-|S|)`, each port is uniform and each value
  is `0` with probability `1/t`, the first `0` is at step `k` with probability
  `(1 - 1/t)^k / t`, and no value is `0` with probability `(1 - 1/t)^(5t)`.

## Sources

- J. Radhakrishnan and M. Sudan, "On Dinur's Proof of the PCP Theorem", Bulletin of the AMS 44(1), 2007. They give the construction with its opinions, test and edge counts (Section 5.6 and Definition 5.13), the walk's steps, each along a uniformly chosen port and stopping with probability `1/t` (Section 5.6), and the upper bound `(1 - 1/t)^(5t)` on the probability that the walk survives `5t` steps (Section 5.8). The product formula over `J` and `S`, the law of the first `0` and the exact survival probability follow from the uniform string by counting. They take a finite alphabet and a self-loop as its own reverse edge, while here the alphabet is any type and a loop may pair two ports. See also J. Radhakrishnan, "Gap Amplification in PCPs Using Lazy Random Walks", ICALP 2006, LNCS 4051, and I. Dinur, "The PCP Theorem by Gap Amplification", Journal of the ACM 54(3), 2007.
