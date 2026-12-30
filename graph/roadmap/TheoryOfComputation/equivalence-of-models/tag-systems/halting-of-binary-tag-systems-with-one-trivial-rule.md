# Halting of binary tag systems with one trivial rule is undecidable

Let $\beta \ge 2$ and $l \ge \beta - 1$ be integers and $u_0, \dots, u_l \in \{b, c\}$. Consider the
[tag system](tag-systems-and-cyclic-tag-systems.md) with
alphabet $\{b, c\}$, deletion number $\beta$ and the rules

$$
b \to b, \qquad c \to u_0 u_1 \cdots u_l b .
$$

No algorithm decides, given $\beta$ and $u_0 \cdots u_l$, whether this tag system halts when it is started on the word
$u_{\beta - 1} u_\beta \cdots u_l b$. Here it halts if it reaches a word of length less than $\beta$.

So the undecidability in
[The halting problem for binary tag systems is undecidable](the-halting-problem-for-binary-tag-systems-is-un.md) holds for one
rule that only copies the symbol $b$ and for an initial word that is determined by the other rule.

## Depends on

- [Tag systems](tag-systems-and-cyclic-tag-systems.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Cyclic tag systems](cyclic-tag-systems.md)
- [Cyclic tag systems emulate tag systems](cyclic-tag-systems-emulate-tag-systems.md)
- [Tag systems emulate Turing machines](tag-systems-emulate-turing-machines.md)
- [Cyclic tag systems that signal the halting of a Turing machine](cyclic-tag-systems-that-signal-halting.md) supplies a positive marked index and a tape at phase zero.
- [Binary tag systems that halt when a cyclic tag system uses an appendant](binary-tag-systems-that-halt-on-an-appendant.md) supplies both the restricted rules and the prescribed starting suffix.
- [The halting problem for single-tape machines is undecidable](../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Decidability transfers along mapping reductions](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Reading a prefix in deletion-sized steps](reading-a-prefix-in-deletion-sized-steps.md)
- [Coding a cyclic phase by a block entry offset](coding-a-cyclic-phase-by-a-block-entry-offset.md) illustrates the position calculation for a first pass, not the full simulation.

## Expansion

Check the statement, the range of $l$ and the halting convention against Lemma 9 of the source. Compose the two marked-appendant reductions, keeping the initial word determined by the output rule. For the simulation, verify the actual block layout, its entry offsets, the encoding of later appendants and the halt after the marked event. A first-pass phase calculation alone does not imply these properties.

## Sources

- T. Neary, "Undecidability in binary tag systems and the Post correspondence problem for five pairs of words", in *32nd
  Symposium on Theoretical Aspects of Computer Science (STACS 2015)*, LIPIcs 30, pp. 649–661, 2015,
  doi:10.4230/LIPIcs.STACS.2015.649, Lemma 9 (not read; unverified).
