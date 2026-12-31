# A two-valued partial recursive function as the halting state on the blank tape

Let $h$ be a partial recursive function on $\mathbb N$ with values in $\{1,2\}$. Consider [deterministic one-tape machines](../../../complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/machine.md) with the initial state $0$ and the halting states $1$ and $2$, coded by natural numbers through their numbers of symbols and states and their transition tables, with a computable encoding.

There is a computable function that maps every $n\in\mathbb N$ to the code of such a machine $M_n$ with the following property for its run on the blank tape: if $h(n)$ is defined, the run reaches the state $h(n)$; if $h(n)$ is not defined, the run reaches neither the state $1$ nor the state $2$.

## Depends on

- [Deterministic local one-tape machines](../../../complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/machine.md)
- [Initial configurations](../../../complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/initial.md) and [bounded runs](../../../complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/run-2.md), for the run on the empty input word

## Proof depends on

- [The wrapped machine of a code outputs the value where the code is defined](../../../equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/the-wrapped-machine-outputs-the-value-where-defined.md)
- [The wrapped machine of a code halts exactly where the code is defined](../../../equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/tm2-halts-on-fwd-tm-iff.md)
- [The decider of a multi-stack machine](../../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/decider-tm.md) and [its output](../../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/decider-tm-outputs.md), for the value on one tape
- [The recognizer halts iff the multi-stack machine does](../../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/halts-on-recognizer-tm-iff.md), for the inputs at which $h$ is not defined
- [Input code of a bit word](../../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/input-code.md)
- Every partial recursive function has a code (`Turing.ToPartrec.Code.exists_code` in Mathlib)

## Expansion

Give a page to the translation between the two one-tape models of the graph: a machine with a set of tape symbols, a separate blank and a step after which it halts, and a machine with numbered symbols and states and the halting states $1$ and $2$.

## Sources

The statement in this form and its proof are derived here.
