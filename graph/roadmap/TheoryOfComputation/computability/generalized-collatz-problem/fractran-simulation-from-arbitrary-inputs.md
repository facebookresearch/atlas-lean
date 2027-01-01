# Fractran simulation with halting from arbitrary starting values

Let $M$ be a deterministic Turing machine with finitely many states and a single two-way infinite tape over $\{0,1\}$, with $0$ blank. Its transition table is a partial function of the state and the scanned symbol. Every defined transition writes a symbol, moves the head one cell left or right and enters a **different** state. The machine halts when no transition is defined. These are the conventions of Endrullis, Grabmayer and Hendriks in Definition 2.3 and just before Definition 2.5.

Endrullis, Grabmayer and Hendriks give a computable translation from the finite transition table of such a machine $M$ to a Fractran program $P$ such that $M$ halts from every configuration if and only if $P$ halts on every positive integer.

The machine may start in any state with any head position on a tape with finitely many nonblank cells, even in a configuration unreachable from an input. The program's starting values include integers that do not encode machine configurations.

## Depends on

- [Fractran programs](fractran-programs.md): the first applicable fraction and halting on a positive integer.
- [One step of a single-tape Turing machine](../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/step-some.md): the general write and move convention for defined transitions.
- [Halting from a configuration](../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/halts-from.md): the general termination convention, here with an undefined table entry as the stopping condition.

## Proof depends on

- [The Fractran program of a Turing machine simulates its steps on codes, and from any positive integer halts or reaches a code](fractran-program-follows-the-turing-machine.md), for one transition, for halting on codes and for the integers that are not codes

## Expansion

The three steps, the simulation of one transition by finitely many Fractran steps, the agreement of halting on codes, and the halting on the other positive integers, are on the page listed above, for a program that is written out there. It remains to compare that program with the translation in Section 2 of the source.

## Sources

For the uniform-halting translation in Section 2 and the one-transition simulation in Lemma 2.8:

- J. Endrullis, C. Grabmayer and D. Hendriks, "Complexity of Fractran and productivity", in *Automated Deduction – CADE-22*, Lecture Notes in Computer Science 5663, Springer, 2009, pp. 371–387, doi:10.1007/978-3-642-02959-2_28; read as arXiv:0903.4366v3, <https://arxiv.org/abs/0903.4366v3>: Theorem 2.2 (uniform halting of Fractran programs is $\Pi^0_2$-complete), Theorem 2.4 (uniform halting of Turing machines) and the translation of Turing machines into Fractran programs in Section 2, in the numbering of that version.
