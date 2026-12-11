# Three cyclic copies of the states preserve mortality

Let $M$ be a deterministic Turing machine with state set $Q$. Replace $Q$ by three copies $Q_1,Q_2,Q_3$. Copy each transition from $Q_i$ to the next copy, in the cycle $1\to2\to3\to1$, with the same tape action. The resulting machine is mortal if and only if $M$ is mortal.

## Depends on

- [Mortality of a deterministic Turing machine](mortality-of-a-turing-machine.md)

## Proof depends on

None.

## Sources

- Denis Kuperberg, [“Positive First-order Logic on Words and Graphs”](https://arxiv.org/pdf/2201.11619v5), *Logical Methods in Computer Science* 19(3):7 (2023), §6.2, p. 7:24, paragraph introducing the three state types.
