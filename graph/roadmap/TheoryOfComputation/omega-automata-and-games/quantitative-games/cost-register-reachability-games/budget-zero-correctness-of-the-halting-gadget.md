# A machine halts exactly when its halting gadget admits a budget-zero win

Let $M$ be an integer two-counter machine with sign tests and $G_M$ its
halting gadget. The run of $M$ from the first instruction with both counters
zero reaches a halt instruction if and only if the system has a strategy in
$G_M$ that, from its initial state with all registers zero, reaches an output
at most zero against every choice of the environment.

## Proof sketch

If $M$ halts, the system reports the signs along its finite execution. Along
the play where the environment never challenges, $v_i$ equals the current
value of $c_i$ and $m_i=-v_i$ for $i=1,2$. A challenge to a truthful negative
report therefore outputs $v_i+1\le 0$; a challenge to a truthful nonnegative
report outputs $m_i\le 0$. The unchallenged play reaches a halt and outputs
$z=0$.

Conversely, consider the tree of plays under a winning strategy, stopped at
an affordable output. It is finitely branching and has no infinite branch,
so it is finite. At a test the strategy cannot misreport the tested counter:
the environment could challenge and end play with a positive output. Every
challenge child has a program-location sibling. Following the program child
at every test thus gives the actual machine execution; its leaf must be a
halt, since no other program location has an output.

## Depends on

- [Integer two-counter machines with sign tests](integer-two-counter-machines-with-sign-tests.md)
- [The halting gadget for an integer two-counter machine](integer-counter-halting-gadget.md)
- [Reachability games on additive cost register automata](reachability-games-on-additive-cost-register-aut.md)

## Proof depends on

- [König's lemma for finitely branching graphs](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)

## Sources

- R. Alur and M. Raghothaman, [“Decision problems for additive regular functions”](https://doi.org/10.1007/978-3-642-39212-2_7), *ICALP 2013*, Part II, pp. 37–48, §5.2 (the equivalence at budget zero). The [full version, arXiv:1304.7029v1](https://arxiv.org/abs/1304.7029v1), §5.2, proof of Theorem 7, p. 28, gives the register invariant and the argument with the strategy tree.
