# Some finitely presented homogeneous monoid has undecidable o-conjugacy problem

There is a finitely presented monoid whose defining relations have sides of equal length, and even one whose relations have the same number of each generator on both sides, in which no algorithm decides whether two words are $o$-conjugate.

Elements $x, y$ of a monoid $M$ are $o$-conjugate, $x \sim_o y$, if there are $g, h \in M$ with $xg = gy$ and $hx = yh$; this is an equivalence relation. A presentation $\langle A \mid R \rangle$ of a monoid, with $A$ an alphabet and $R$ a set of relations $u = v$ between words over $A$, is homogeneous if $|u| = |v|$ for every relation, and multihomogeneous if, for every relation $u = v$ and every letter $a \in A$, the words $u$ and $v$ contain $a$ the same number of times; a monoid is (multi)homogeneous if it has such a presentation. Then (source):

1. there exists a finitely presented homogeneous monoid $M = \langle A \mid R \rangle$ in which the $o$-conjugacy problem is undecidable: no algorithm takes two words over $A$ and decides whether they represent $o$-conjugate elements (Theorem 4.1);
2. there exists a finitely presented multihomogeneous monoid with undecidable $o$-conjugacy problem (Theorem 4.8).

Homogeneous monoids have no zero, so for them $o$-conjugacy coincides with $c$-conjugacy, and a finitely presented homogeneous monoid has decidable word problem: its relations preserve length, so two words are equal only if they have the same length, and the finitely many words of that length over the finite alphabet can be searched exhaustively under the finitely many relations.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../TheoryOfComputation/computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [The Cain–Malheiro rewriting system is locally confluent](cain-malheiro-rewriting-system-locally-confluent.md)
- [The Cain–Malheiro rewriting system is noetherian](cain-malheiro-rewriting-system-noetherian.md)
- [Acceptance is equivalent to o-conjugacy in the homogeneous monoid construction](homogeneous-monoid-acceptance-iff-o-conjugacy.md)
- [Computation and rewriting in the homogeneous monoid construction](homogeneous-monoid-computation-and-rewriting.md)
- [One-step computation and rewriting in the homogeneous monoid construction](homogeneous-monoid-one-step-computation-and-rewriting.md)
- [The two-letter encoding embeds the homogeneous monoid into a multihomogeneous monoid](homogeneous-monoid-two-letter-multihomogeneous-embedding.md)
- [The Cain–Malheiro rewriting system](cain-malheiro-rewriting-system.md)

## Expansion

- Prove that for a finitely presented homogeneous monoid $M$ and the [two-letter encoding](homogeneous-monoid-two-letter-multihomogeneous-embedding.md) $\phi:M\to N$, all elements $p,q\in M$ satisfy $p\sim_o q$ in $M$ if and only if $\phi(p)\sim_o\phi(q)$ in $N$ (Cain and Malheiro, Section 4.3, proof of Theorem 4.8).
- Prove that every deterministic Turing machine can be replaced by a deterministic Turing machine that halts on the same inputs, whose transitions either write without moving or move without writing, which has no transition from its unique halting state, and which preserves its stored initial tape contents, erases all other tape symbols, and moves the head to the left of the nonblank tape contents before halting (used without proof in Cain and Malheiro, Section 4.2, proof of Theorem 4.1).
- Prove that the presentation $\langle A\mid R\rangle$ of the [Cain–Malheiro rewriting system](cain-malheiro-rewriting-system.md) is a finite homogeneous presentation (stated without proof in Cain and Malheiro, Section 4.2, proof of Theorem 4.1).

## Sources

- A. J. Cain and A. Malheiro, "Deciding conjugacy in sylvester monoids and other homogeneous monoids", International Journal of Algebra and Computation 25 (2015), no. 5, 899–915, https://doi.org/10.1142/S0218196715500241; read in arXiv:1404.2618v2 (Theorems 4.1 and 4.8 of arXiv:1404.2618v2, with the definitions in Section 2).
