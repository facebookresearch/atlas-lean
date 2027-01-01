# Simulating a binary decider on encoded counter inputs

There is a fixed computable, one-to-one binary coding $n:\{0,1\}^*\to\mathbb N$ of finite words with the following property. For every deterministic Turing machine $T$ that [decides a language](../../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/decides.md) $B\subseteq\{0,1\}^*$, there is a [total deterministic two-counter decider](total-two-counter-deciders.md) $M$ such that, for every word $w$,

$$
w\in B \quad\Longleftrightarrow\quad 2^{n(w)}\in L(M).
$$

Thus the initial counters for the simulation are $2^{n(w)}$ and $0$, not $n(w)$ and $0$. Totality requires an accepting or rejecting halt with both counters zero on **every** natural-number input. Agreement with $T$ is required only on the encoded inputs.

## Depends on

- [A multi-tape machine deciding a language](../../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/decides.md)
- [Total deterministic two-counter deciders](total-two-counter-deciders.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Minsky's prime-exponent simulation of counter machines](../../../turing-machines/universal-machines/tag-and-counter-universality/minsky-k-counter-to-two-counter-prime-encoding.md)

## Sources

- W. Czerwiński and S. Lasota, [*Regular separability of one counter automata*](https://arxiv.org/pdf/1701.02808v5), *Logical Methods in Computer Science* 15(2):20 (2019), §7, p. 20:23, paragraph on binary languages and footnote 2.
