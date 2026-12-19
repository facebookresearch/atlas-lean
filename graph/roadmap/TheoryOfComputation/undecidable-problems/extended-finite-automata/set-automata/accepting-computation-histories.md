# Accepting computation histories

Let $M$ be a deterministic one-tape Turing machine with distinct accepting and rejecting states, and let $w$ be an input word. An *accepting computation history* of $M$ on $w$ is a finite, nonempty sequence $C_0,\ldots,C_k$ of configurations. The first configuration is the initial one on $w$; for every $i<k$, one step of $M$ takes $C_i$ to $C_{i+1}$. The state in $C_k$ must be the accepting state, not the rejecting state.

## Depends on

- [Configurations of a one-tape Turing recognizer](configurations-of-a-turing-recognizer.md)

## Proof depends on

None.

## Sources

- M. Sipser, *Introduction to the Theory of Computation*, 2nd ed., Thomson Course Technology, §5.1, Definition 5.5, p. 193.
