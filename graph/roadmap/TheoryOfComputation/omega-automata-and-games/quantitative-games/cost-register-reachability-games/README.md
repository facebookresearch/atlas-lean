# Reachability games on cost register automata

The system chooses an input symbol; the environment chooses a transition. The
system wants to reach an accepting state whose output is within a given
budget. When all register constants are natural numbers, deciding whether the
system can win is [EXPTIME](../../../complexity-classes/time-and-space-complexity-classes/exp.md)-complete.
Allowing integer constants makes the problem undecidable, even at budget zero.

- [Reachability games on additive cost register automata](reachability-games-on-additive-cost-register-aut.md)
- [Integer two-counter machines with sign tests](integer-two-counter-machines-with-sign-tests.md)
- [From zero tests on natural counters to sign tests on integer counters](zero-tests-to-sign-tests.md)
- [The halting gadget for an integer two-counter machine](integer-counter-halting-gadget.md)
- [A machine halts exactly when its halting gadget admits a budget-zero win](budget-zero-correctness-of-the-halting-gadget.md)
- [Undecidability of budgeted reachability in integer additive cost register games](undecidability-of-integer-cost-register-games.md)

## Sources

- R. Alur and M. Raghothaman, [“Decision problems for additive regular functions”](https://doi.org/10.1007/978-3-642-39212-2_7), *ICALP 2013*, Part II, LNCS 7966, pp. 37–48, §5, Theorems 5 and 6 (natural constants) and Theorem 7 (integer constants); [full version, arXiv:1304.7029v1](https://arxiv.org/abs/1304.7029v1), §5.
