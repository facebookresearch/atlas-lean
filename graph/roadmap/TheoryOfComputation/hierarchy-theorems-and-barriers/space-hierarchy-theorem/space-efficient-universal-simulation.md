# Universal simulation on padded descriptions in linear workspace

There is a self-delimiting binary encoding $e$ of finite deterministic
multi-tape machine tables and a single deterministic multi-tape machine $U$
with the following property. For each encoded binary machine $M$ there is a
constant $d_M$ such that, for every $k\ge 0$, on the padded description
$w=e(M)10^k$, if $M$ on $w$ halts with bit $b$ after visiting $s$ work cells,
then $U$ on $w$ halts with the same bit and visits at most $d_M(s+1)$ work
cells. Both runs read the entire word $w$ as input, not just the unpadded
description. The constant may depend on the table and number of tapes of $M$,
but not on the padding or the run.

To see why padding need not take workspace, the interpreter copies just the
self-delimiting table and returns its read-only input head to the beginning.
It can then use that head as the simulated input head. The work tapes and
head markers of $M$ can be stored in tracks of a work tape, with a block of
fixed width for each position once $M$ is fixed. Looking up a transition by
scanning the saved table and stepping between these markers costs time but
requires only constant additional storage for that machine. A fixed binary
alphabet suffices to encode the blocks; the output need not be stored on a
work tape.

## Depends on

- [Codes for multi-tape machines](../../turing-machines/universal-machines/codes-for-multi-tape-turing-machines/code.md)
- [Computing an output means halting with it](../../turing-machines/multi-tape-and-multi-stack/multi-tape-turing-machines/computes-iff-exists-halts-at.md)
- [Space bounds of deterministic machines](../../turing-machines/multi-tape-and-multi-stack/multi-tape-turing-machines/runs-in-space-iff-forall-space-used-le.md)

## Proof depends on

- [Every finite-state machine has a code](../../turing-machines/universal-machines/codes-for-multi-tape-turing-machines/exists-code-is-relabelling.md)
- [Step of the machine of a code](../../turing-machines/universal-machines/codes-for-multi-tape-turing-machines/step-to-tm.md)

## Sources

- M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage Learning, 2013, proof of Theorem 9.3, pp. 365–367 (padded descriptions, self-input and machine-dependent constant space overhead).
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, §4.1.3, discussion following Theorem 4.8 (constant-factor space overhead of a universal machine).
