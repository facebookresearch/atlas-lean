# Reducing trace inclusion to trace equivalence

For nondeterministic one-counter nets, trace inclusion reduces effectively to trace equivalence. Given two processes $\alpha,\beta$ of such nets over a common finite alphabet, the reduction produces two processes $\gamma,\eta$ of nondeterministic one-counter nets such that

$$
T(\alpha)\subseteq T(\beta)\quad\Longleftrightarrow\quad T(\gamma)=T(\eta).
$$

In both comparisons a process consists of a control state and a natural-number counter value, and $T$ is its set of finite action words executable with no final-state test.

## Depends on

- [Finite traces of a one-counter net process](finite-traces-of-a-net-process.md)
- [Characterization of many-one reducibility by a multi-stack machine](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Sources

- P. Hofman, R. Mayr and P. Totzke, [“Decidability of weak simulation on one-counter nets”](https://doi.org/10.1109/LICS.2013.26), LICS 2013, pp. 203–212; [extended version](https://arxiv.org/abs/1304.4104v2), §7, first sentence of the proof of Theorem 20.
