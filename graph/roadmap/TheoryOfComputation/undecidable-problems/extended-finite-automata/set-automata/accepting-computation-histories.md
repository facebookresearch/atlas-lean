# Accepting computation histories

Let $M$ be a Turing machine and $w$ an input word. An *accepting computation history* of $M$ on $w$ is a finite, nonempty sequence $C_0,\ldots,C_k$ of configurations. The first configuration is the initial one on $w$, the last is accepting, and for every $i<k$, one step of $M$ takes $C_i$ to $C_{i+1}$. A configuration records the state, the tape contents and the head position.

## Depends on

- [Explicit configurations](../../../turing-machines/universal-machines/codes-for-single-tape-turing-machines/cfg.md)
- [One step of a single-tape Turing machine](../../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/step-some.md)

## Proof depends on

None.

## Sources

- M. Sipser, *Introduction to the Theory of Computation*, 2nd ed., Thomson Course Technology, §5.1, Definition 5.5, p. 193.
