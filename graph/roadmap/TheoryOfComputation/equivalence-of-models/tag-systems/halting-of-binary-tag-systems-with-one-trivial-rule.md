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

## Expansion

- Check the statement, the range of $l$ and the notion of halting against Lemma 9 of the source.
- Add pages for the simulation of a cyclic tag system by such a tag system: the encoding of its word by blocks, and the
  encoding of the marked appendant by the position, modulo $\beta$, at which a block is entered.

## Depends on

- [Tag systems](tag-systems-and-cyclic-tag-systems.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Cyclic tag systems](cyclic-tag-systems.md)
- [Cyclic tag systems emulate tag systems](cyclic-tag-systems-emulate-tag-systems.md)
- [Tag systems emulate Turing machines](tag-systems-emulate-turing-machines.md)

## Sources

- T. Neary, "Undecidability in binary tag systems and the Post correspondence problem for five pairs of words", in *32nd
  Symposium on Theoretical Aspects of Computer Science (STACS 2015)*, LIPIcs 30, pp. 649–661, 2015,
  doi:10.4230/LIPIcs.STACS.2015.649, Lemma 9 (not read; unverified).
