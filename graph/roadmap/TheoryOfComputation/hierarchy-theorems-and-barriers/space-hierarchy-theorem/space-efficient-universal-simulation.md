# Universal simulation on padded descriptions in linear workspace

There is a self-delimiting binary encoding $e$ of finite deterministic
multi-tape machine tables and a single deterministic multi-tape machine $U$
with the following property. For each encoded binary machine $M$ there is a
constant $d_M$ such that, for every $k\ge 0$, on the padded description
$w=e(M)10^k$, if $M$ on $w$ halts with bit $b$ after visiting $s$ work cells,
then $U$ on $w$ halts with the same bit and visits at most $d_M(s+1)$ work
cells. Both machines receive the same padded word $w$ as input. The constant
may depend on the table and number of tapes of $M$, but not on the padding or
the run.

**Proof idea.** The interpreter represents each simulated tape cell by a fixed
number of its own cells once $M$ is fixed. This is why the space overhead can
depend on $M$ without growing with the length of the padding.

## Depends on

- [Codes for multi-tape machines](../../turing-machines/universal-machines/codes-for-multi-tape-turing-machines/code.md)
- [Self-delimiting form of a bitstring](../../complexity-classes/the-classes-p-np-and-conp/delimit.md)
- [Computing an output means halting with it](../../turing-machines/multi-tape-and-multi-stack/multi-tape-turing-machines/computes-iff-exists-halts-at.md)
- [Space bounds of deterministic machines](../../turing-machines/multi-tape-and-multi-stack/multi-tape-turing-machines/runs-in-space-iff-forall-space-used-le.md)

## Proof depends on

- [Parsing a self-delimiting block](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/undelimit-eq-some-iff.md)
- [Every finite-state machine has a code](../../turing-machines/universal-machines/codes-for-multi-tape-turing-machines/exists-code-is-relabelling.md)
- [Step of the machine of a code](../../turing-machines/universal-machines/codes-for-multi-tape-turing-machines/step-to-tm.md)

## Sources

- M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage Learning, 2013, proof of Theorem 9.3, pp. 365–367 (padded descriptions, self-input and machine-dependent constant space overhead).
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, §4.1.3, discussion following Theorem 4.8 (constant-factor space overhead of a universal machine).
