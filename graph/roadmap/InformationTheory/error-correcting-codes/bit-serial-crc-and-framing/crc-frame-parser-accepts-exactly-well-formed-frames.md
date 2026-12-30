# The CRC frame parser accepts exactly the well-formed frames

Run the [fixed-length frame parser](parser.md) for a monic $g$ over $\mathbb F_2$ of degree $r \ge 1$ and payload length $l$,
with the low $r$ coefficients of $g$ as feedback taps, on a finite token sequence, starting in $\mathsf{Idle}$. Then it outputs
$\mathsf{accept}(w_0 \dots w_{l-1})$ exactly once for each occurrence of a block $\mathsf{Start}$, $\mathsf{Bit}(w_0), \dots,
\mathsf{Bit}(w_{l+r-1})$, $\mathsf{End}$ of consecutive tokens whose body polynomial $\sum_j w_j X^{l+r-1-j}$ is divisible by
$g$, and at no other time. In particular every other kind of segment is rejected or dropped:

- a $\mathsf{Bit}$ or $\mathsf{End}$ outside a frame (a missing $\mathsf{Start}$) outputs $\mathsf{reject}$;
- an $\mathsf{End}$ after fewer than $l + r$ body bits, or a body bit after $l + r$ of them, rejects the frame;
- a $\mathsf{Start}$ inside a frame rejects the unfinished frame and opens a new candidate frame;
- a frame still open at the end of the input produces no payload.

## Depends on

- [Parser](parser.md)
- [State](state.md)
- [Output](output.md)
- [Frame Token](../cyclic-redundancy-checks/frame-token.md)
- [Message polynomial of an MSB-first bit sequence](../cyclic-redundancy-checks/message-poly.md)
- [Bitvector of the low coefficients of a binary polynomial](../../../ComputerScience/algebraic-and-numerical-algorithms/binary-polynomial-arithmetic-on-bitvectors/to-bit-vec.md)
- [Run of a sequential transducer](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/sequential-transducers-mealy-and-moore-machines/run-from.md)

## Proof depends on

- [A bit-serial CRC register computes the remainder](serial-crc-register-computes-the-remainder.md)
- [Recovering a monic binary polynomial from its low-coefficient word](../../../ComputerScience/algebraic-and-numerical-algorithms/binary-polynomial-arithmetic-on-bitvectors/monic-modulus-to-bit-vec.md)
- [Bitvector encoding recovers the original word](../../../ComputerScience/algebraic-and-numerical-algorithms/binary-polynomial-arithmetic-on-bitvectors/to-bit-vec-to-polynomial.md)
- [Binary polynomial of the zero bitvector](../../../ComputerScience/algebraic-and-numerical-algorithms/binary-polynomial-arithmetic-on-bitvectors/to-polynomial-zero.md)
- [Final state of a sequential transducer on a concatenation](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/sequential-transducers-mealy-and-moore-machines/run-state-append.md)
- [Output of a sequential transducer on a concatenation](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/sequential-transducers-mealy-and-moore-machines/run-out-append.md)

## Sources

- A. S. Tanenbaum and D. J. Wetherall, *Computer Networks*, 5th edition, Pearson, 2011, Chapter 3 (framing and cyclic redundancy checks).
- W. W. Peterson and D. T. Brown, "Cyclic codes for error detection", *Proceedings of the IRE* 49(1):228–235, 1961.
