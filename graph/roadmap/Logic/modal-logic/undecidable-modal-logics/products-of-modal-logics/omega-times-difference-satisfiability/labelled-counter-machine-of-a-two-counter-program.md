# A two-counter program as a counter machine with labelled transitions

A *nondeterministic two-counter program* has two counters, numbered $0$ and $1$, with values in $\mathbb N$, and instructions $1,\ldots,m$ with $m\geq1$. Each instruction is an update or a conditional jump. An update adds or subtracts one on a single counter, with subtraction enabled only at positive values, and chooses one of two target instructions, which may be equal. A conditional jump goes to one of two target instructions according to whether a given counter is zero, and changes neither counter. A configuration consists of an instruction and the two counter values. An infinite computation of the program is an infinite sequence of configurations that starts at instruction $1$ with both counters zero and in which each configuration follows from the one before by its instruction.

For a program with $t$ conditional jumps, define a [counter machine](counter-machines-given-by-labelled-transitions.md) with two counters, the initial state $1$, and as states the labels $1,\ldots,m$ and one further state $s_i$ for each conditional jump $i$. Its transitions are

- $(i,\alpha,a)$ and $(i,\alpha,b)$ for an update $i$ with the operation $\alpha\in\{j^{++},j^{--}\}$ and the targets $a,b$;
- $(i,j^{??},a)$, $(i,j^{--},s_i)$ and $(s_i,j^{++},b)$ for a conditional jump $i$ that tests counter $j$, with the target $a$ if it is zero and the target $b$ otherwise.

The state $s_i$ is the number $m+r$ if $i$ is the $r$th conditional jump in increasing order, so the states are the numbers $1,\ldots,m+t$. Each state has one or two outgoing transitions, so the machine has no halting state.

The translation is computable on codes. Let programs have natural-number codes with computable encoding, validity test and decoding, and let pairs of a counter machine and a state be coded as on the page on the [Büchi problem](buchi-problem-for-counter-machines.md). Then there is a computable function that sends the code of each program to the code of the pair of its machine and the state $1$.

In every infinite [reliable computation](reliable-computations-of-a-counter-machine.md) of the machine, successive visits to the set $\{1,\ldots,m\}$ of the instruction labels are one or two transitions apart, and there are infinitely many such visits. Keeping just the configurations at these visits gives a bijection from the infinite reliable computations of the machine onto the infinite computations of the program. For each instruction $i$, a computation of the machine visits the state $i$ infinitely often if and only if the program computation that corresponds to it is at instruction $i$ infinitely often.

## Depends on

- [Counter machines given by labelled transitions](counter-machines-given-by-labelled-transitions.md)
- [Reliable computations of a counter machine](reliable-computations-of-a-counter-machine.md)
- [The Büchi problem for counter machines](buchi-problem-for-counter-machines.md), for the codes of pairs of a machine and a state

## Proof depends on

None.

## Expansion

A good expansion compares one step of the program with the segments of the machine between two successive visits to instruction labels, and then builds the inverse map on infinite computations step by step. It also writes out the function on codes.

## Sources

The translation and its proof are derived here. The following credits are for the conventions only:

- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994, Section 5.1 (not read; unverified), for two-counter programs and recurrence.
- C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016, Section 8.1, pp. 104–106 (not read; unverified), for labelled transitions, reliable computations and the Büchi problem.
