# From zero tests on natural counters to sign tests on integer counters

The machine-model step in the halting reduction concerns two programs that
start with both counters zero. On the natural-number side a conditional
decrement takes one branch without changing a zero counter and the other
after decrementing a positive counter. On the integer side a decrement is
unconditional and a test branches on negative versus nonnegative.

## Expansion

Specify an effective translation of the natural-counter programs into
integer sign-test programs using just two counters. Account for both branches
of a conditional decrement, the control transfers and the halt locations.
The required correctness statement is that the original program reaches a
halt from its zero start if and only if the translated program does.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Integer two-counter machines with sign tests](integer-two-counter-machines-with-sign-tests.md)

## Proof depends on

None.

## Sources

- F. Wolter and M. Zakharyaschev, [“Undecidability of the unification and admissibility problems for modal and description logics”](https://doi.org/10.1145/1380572.1380574), *ACM Transactions on Computational Logic* 9(4), article 25 (2008), §2; [authors' manuscript](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf), pp. 4–5 (the natural-counter instruction set).
- R. Alur and M. Raghothaman, [“Decision problems for additive regular functions”](https://doi.org/10.1007/978-3-642-39212-2_7), *ICALP 2013*, Part II, pp. 37–48, §5.2; [arXiv:1304.7029v1](https://arxiv.org/abs/1304.7029v1), pp. 27–28 (the integer-counter instructions and the appeal to two-counter halting in the proof of Theorem 7).
