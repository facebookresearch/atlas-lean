# Four purely dense-choice counters simulate a two-counter machine

A Minsky machine with two nonnegative integer counters, both initially zero, can be simulated by a machine with four purely dense-choice counters, also initially zero, using only tests against zero. Two counters reproduce a fixed fraction $\delta_0\in(0,1)$ chosen at the start. The remaining two represent the Minsky counters: a value $k\in\mathbb N$ is stored as $k\delta_0$. A simulated unit increment or decrement adds or subtracts $\delta_0$ on a completed transfer, and a zero test tests the corresponding dense counter against zero. No upper bound is imposed on the two counters that hold the simulated values.

## Depends on

- [Dense-choice counter machines](dense-choice-counter-machines.md)
- [Two-register Minsky programs and finite-run reachability](two-register-minsky-programs-and-reachability.md)

## Proof depends on

- [Reusing a dense choice with two counters](reusing-a-dense-choice-with-two-counters.md)

## Sources

- G. Xie, Z. Dang, O. H. Ibarra and P. San Pietro, [“Dense Counter Machines and Verification Problems”](https://doi.org/10.1007/978-3-540-45069-6_8), *CAV 2003*, LNCS 2725, 93–105, §3, Theorem 8, p. 102. The [authors' longer version](https://eecs.wsu.edu/~zdang/papers/cav03journal.pdf), “Reachability Problems for Dense Counter Machines,” gives the simulation in the proof of Theorem 8, p. 18.
- F. Bouchy, A. Finkel and P. San Pietro, [“Dense-choice counter machines revisited”](https://doi.org/10.1016/j.tcs.2014.04.029), *Theoretical Computer Science* 542 (2014), 17–31, §3.1, proof of Proposition 3.1, p. 25, the fixed-fraction simulation before the bound is imposed.
