# Uniform halting of Fractran programs is Π⁰₂-complete

Deciding whether a Fractran program halts on every positive starting value is complete for the class $\Pi^0_2$ of the arithmetical hierarchy.

**Theorem (Endrullis, Grabmayer and Hendriks).** The uniform halting problem for [Fractran programs](fractran-programs.md), which asks, given a program $P$, whether $P$ halts on every starting value $n_0 \in \mathbb{N}$ with $n_0 > 0$, is [$\Pi^0_2$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)-complete.

Completeness is under computable many-one reductions. The input is a finite list of positive fractions in an effective coding; there is no bound on its length or on its fractions.

## Depends on

- [Fractran programs](fractran-programs.md): the step function and halting on positive inputs.
- [The arithmetical class $\Pi_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md): the class $\Pi^0_2$.
- [The emptiness index set](../../degrees-and-hierarchies/arithmetical-hierarchy/emptiness-index-set-is-pi01-complete.md): the definitions of many-one reduction and completeness.

## Proof depends on

- [Uniform halting from every configuration of a single-tape machine](all-configuration-halting-on-one-tape.md): $\Pi^0_2$-completeness for arbitrary starting states and tapes with finitely many nonblank cells.
- [Fractran simulation with halting from arbitrary starting values](fractran-simulation-from-arbitrary-inputs.md): a computable translation preserving and reflecting uniform halting, including on integers that are not configuration codes.

## Expansion

The remaining membership result is the computability, uniformly in the program $P$, the positive starting value $n$ and the natural number $t$, of the predicate that $P$ halts on $n$ within $t$ steps.

## Sources

- J. Endrullis, C. Grabmayer and D. Hendriks, "Complexity of Fractran and productivity", in *Automated Deduction – CADE-22*, Lecture Notes in Computer Science 5663, Springer, 2009, pp. 371–387, doi:10.1007/978-3-642-02959-2_28; read as arXiv:0903.4366v3, <https://arxiv.org/abs/0903.4366v3>: Theorem 2.2 (uniform halting of Fractran programs is $\Pi^0_2$-complete), Theorem 2.4 (uniform halting of Turing machines) and the translation of Turing machines into Fractran programs in Section 2, in the numbering of that version.
