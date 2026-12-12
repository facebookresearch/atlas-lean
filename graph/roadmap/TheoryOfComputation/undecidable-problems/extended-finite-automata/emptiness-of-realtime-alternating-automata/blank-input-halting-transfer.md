# Passing from general halting to blank-input halting at the left end

The source problem for the unary reduction fixes the input and varies the
machine. Its instances are descriptions of deterministic single-tape machines
started on empty input, with a permanent left marker in cell $0$ and a unique
halting state reached on the head's first return there. This differs from
asking whether a given partial recursive program halts on a given number.

To connect the two decision problems, specify an effective translation from a
program and its input to a machine in the left-end convention. Its correctness
condition is that the translated machine halts on empty input if and only if
the program halts on the given number. Use this equivalence to transfer the
undecidability of general halting to the fixed-input problem. The step count
used later is that of the translated machine, not that of the original program.

## Depends on

- [Halting of a partial recursive program on an input](../../../computability/halting-problem-and-rice-s-theorem/halts.md)
- [The left-end convention for the simulated machine](left-end-halting-convention.md)

## Proof depends on

- [Undecidability of general halting](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- Demirci, Hirvensalo, Reinhardt, Say and Yakaryılmaz, “Alternating, private alternating, and quantum alternating realtime automata,” *Logical Methods in Computer Science* 15(3):22 (2019), proof of Theorem 2.1, pp. 22:3–22:4: undecidability of halting on the empty string and normalization using another left end-marker ([arXiv:1407.0334v5](https://arxiv.org/abs/1407.0334v5)).
