# Translating bounded-width nested sum automata to monitor counters

Let $f$ be supremum, infimum, limit supremum, limit infimum, or limit average (the limit supremum of the prefix averages). Given a [nested weighted automaton](bounded-width-nested-sum-automata.md) over a finite alphabet $\Sigma$ with master value function $f$, sum-valued slaves and width bounded by $k$, one can construct an [$f$-automaton with $k$ monitor counters](automata-with-monitor-counters.md) that assigns the same value to every word in $\Sigma^\omega$. The construction takes exponential time under the paper's unary encoding of weights. For a deterministic input automaton the output is deterministic as well.

## Proof idea

The finite control records the master's state and $k$ slots for slave states. A slot is empty or holds the state of one active invocation; its monitor counter tracks the sum for that invocation. When the invocation finishes, the counter terminates. The proof matches accepting runs and the sequences of values they return. In the deterministic construction the least-indexed free slot is used for a new invocation.

## Depends on

- [Bounded width for nested weighted automata with sum-valued slaves](bounded-width-nested-sum-automata.md)
- [Automata with monitor counters](automata-with-monitor-counters.md)

## Proof depends on

The construction uses no result beyond the definitions above.

## Sources

- K. Chatterjee, T. A. Henzinger and J. Otop, [“Quantitative Automata under Probabilistic Semantics”](https://arxiv.org/pdf/1604.06764v4), *Logical Methods in Computer Science* 15(3):16 (2019), §2, pp. 16:6–7 (weights and value functions), and §3.3, Lemma 3.4(2), p. 16:10, with the $k$-counter construction on pp. 16:13–14.
