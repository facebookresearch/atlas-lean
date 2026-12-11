# Halting instances in the two-counter reductions

A machine has a finite set $Q$ of states, designated states $q_0$ and $q_h$, two natural-number counters and a finite set of transitions $(q,\mathrm{op},q')$. A transition changes the state from $q$ to $q'$ and operates on one counter: increment adds one; decrement is enabled only at a positive value and subtracts one; a zero test is enabled only at zero and leaves the value unchanged. The other counter is unchanged.

The initial configuration is $(q_0,0,0)$. The question is whether some finite run reaches $(q_h,n_1,n_2)$ for any final counter values $n_1,n_2$. A machine is deterministic when at most one transition is enabled at each configuration. The two-variable construction takes a deterministic machine; the vector-game construction uses existence of a halting run.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Bérard, B. Bollig, M. Lehaut and N. Sznajder, [Parameterized Synthesis for Fragments of First-Order Logic over Data Words](https://doi.org/10.1007/978-3-030-45231-5_6), FoSSaCS 2020, §5, machine and halting problem in the proof of Theorem 17; [full version](https://arxiv.org/abs/1910.14294v1), Appendix A, first paragraph (determinism).
