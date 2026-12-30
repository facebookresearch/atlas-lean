# König’s lemma and arithmetical comprehension

Let $\mathsf{KL}$ be the sentence asserting that each infinite, finitely branching tree
$T\subseteq\mathbb N^{<\mathbb N}$ has a path. The tree is a prefix-closed set of
finite string codes. For each node $s$ the numbers $i$ for which appending $i$ to $s$
gives another node must form a finite set. No function bounding the successors is
supplied. A path is a coded function on all of $\mathbb N$ whose every finite prefix
lies in $T$.

Then $\mathsf{ACA}_0$ proves $\mathsf{KL}$, and $\mathsf{RCA}_0+\mathsf{KL}$ proves
every axiom of $\mathsf{ACA}_0$. This equivalence over $\mathsf{RCA}_0$ concerns trees
on arbitrary numerical labels, not just strings of bits.

## Depends on

- [Axioms of second-order arithmetic and provability](theories.md)
- [Recursive comprehension: RCA₀](rca.md)
- [Trees on the natural numbers and their paths](trees.md)
- [Arithmetical comprehension: ACA₀](aca.md)

## Proof depends on

- [Ranges of functions and arithmetical comprehension](ranges.md)

## Sources

- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, Example I.8.8,
  Theorem I.9.3(9) and §I.13, pp. 47–48 (range principle and the tree versions).
