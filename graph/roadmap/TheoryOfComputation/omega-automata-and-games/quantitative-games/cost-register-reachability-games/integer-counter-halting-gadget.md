# The halting gadget for an integer two-counter machine

For an integer two-counter machine $M$, its halting gadget $G_M$ is the
following reachability game on an integer additive cost register automaton.
Its states are the program locations and four distinct challenge states
$q_{i,-},q_{i,+}$, one for each counter $i\in\{1,2\}$ and each report
“negative” or “nonnegative.” Play starts at the first program location with
all five registers $v_1,m_1,v_2,m_2,z$ zero. Each input symbol reports one
sign for each counter.

- At an increment of $c_i$, every symbol has the next location as its sole
  successor. The transition adds one to $v_i$ and subtracts one from $m_i$.
  A decrement has the same successor and the opposite updates.
- At a test of $c_i$, the environment chooses either the program successor
  named by the reported sign of $c_i$, or the challenge state for that
  report. The sign reported for the other counter has no effect.
- All registers not explicitly updated retain their values. Halt locations
  and challenge states have no outgoing transitions and are exactly the
  accepting states. A halt outputs $z$; $q_{i,-}$ outputs $v_i+1$ and
  $q_{i,+}$ outputs $m_i$. No other state has an output.

## Depends on

- [Integer two-counter machines with sign tests](integer-two-counter-machines-with-sign-tests.md)
- [Reachability games on additive cost register automata](reachability-games-on-additive-cost-register-aut.md)

## Proof depends on

None.

## Sources

- R. Alur and M. Raghothaman, [“Decision problems for additive regular functions”](https://doi.org/10.1007/978-3-642-39212-2_7), *ICALP 2013*, Part II, pp. 37–48, §5.2. The [full version, arXiv:1304.7029v1](https://arxiv.org/abs/1304.7029v1), §5.2, Definition 14, p. 27, gives the states, alphabet, registers, transitions, updates and outputs.
