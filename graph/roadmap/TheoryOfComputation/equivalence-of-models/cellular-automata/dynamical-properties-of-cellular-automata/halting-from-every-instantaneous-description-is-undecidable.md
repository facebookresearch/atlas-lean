# Halting of a Turing machine from every instantaneous description is undecidable

It is undecidable in general whether a Turing machine halts when started from every one of its instantaneous descriptions.

**Conventions.** The Turing machine has a single one-way infinite tape and a single read-write head, and is $M=(Q,\Gamma,\Sigma,\delta,q_0,q_f,B)$ with a blank symbol $B$ (the model of the proofs of Theorems 5 and 12 and of Appendix A of the source). An *instantaneous description* (ID) of $M$ is a string $uqv$ in which $u$ and $v$ are strings of tape symbols and $q$ is a state: $M$ is in state $q$, the nonempty portion of its tape is $uv$ and its reading head is over the first symbol of $v$ (the proof of Theorem 8).

**Theorem (Culik and Yu, Corollary 2).** Let $M$ be an arbitrary Turing machine and $\Omega$ the set of all instantaneous descriptions of $M$. Then it is undecidable in general whether $M$ starting with $c\in\Omega$ halts for all $c\in\Omega$.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Whether all finite configurations evolve to the quiescent configuration is undecidable](finite-configurations-evolving-to-quiescence-is-undecidable.md)

## Sources

- Karel Culik II and Sheng Yu, "Undecidability of CA classification schemes", *Complex Systems* 2(2), pp. 177–190, 1988; read in the open-access copy published by the journal ([PDF](https://wpmedia.wolfram.com/sites/13/2018/02/02-2-2.pdf)): Corollary 2 and its proof (p. 184), the construction of $M$ from a cellular automaton in Appendix A (pp. 188–189), the model of Turing machine in the proof of Theorem 5 (p. 183) and the definition of an ID in the proof of Theorem 8 (p. 185).
