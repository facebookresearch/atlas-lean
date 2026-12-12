# Halting of a Turing machine from every instantaneous description is undecidable

It is undecidable in general whether a Turing machine halts when started from every one of its instantaneous descriptions.

**Conventions.** The source states Corollary 2 for an arbitrary Turing machine; the corollary itself does not fix tape-sidedness. The proofs of Theorems 5 and 12 use a single one-way infinite tape and a single read-write head. Appendix A writes the machine as $M=(Q,\Gamma,\Sigma,\delta,q_0,q_f,B)$ with blank symbol $B$, but does not specify that it has a one-way tape. Here *halting* means that no next move is defined, as in the Appendix A construction, which can stop without entering $q_f$. An *instantaneous description* (ID) is a string $uqv$ in which $u$ and $v$ are strings of tape symbols and $q$ is a state: the machine is in state $q$, the nonempty portion of its tape is $uv$ and its head is over the first symbol of $v$ (the proof of Theorem 8). The proof of Theorem 12 refers to Hopcroft and Ullman [3, p. 148] for the definition of an ID.

**Theorem (Culik and Yu, Corollary 2).** Let $M$ be an arbitrary Turing machine and $\Omega$ the set of all instantaneous descriptions of $M$. Then it is undecidable in general whether $M$ starting with $c\in\Omega$ halts for all $c\in\Omega$.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quiescence of all finite configurations and Culik–Yu Class One membership are undecidable](finite-configurations-evolving-to-quiescence-is-undecidable.md)

## Sources

- Karel Culik II and Sheng Yu, "Undecidability of CA classification schemes", *Complex Systems* 2(2), pp. 177–190, 1988; read in the open-access copy published by the journal ([PDF](https://wpmedia.wolfram.com/sites/13/2018/02/02-2-2.pdf)): Corollary 2 and its proof (p. 184), the construction of $M$ from a cellular automaton in Appendix A (pp. 188–189), the model of Turing machine in the proof of Theorem 5 (p. 183), the definition of an ID in the proof of Theorem 8 (p. 185), and the one-way model and reference for IDs in the proof of Theorem 12 (pp. 186–187).
