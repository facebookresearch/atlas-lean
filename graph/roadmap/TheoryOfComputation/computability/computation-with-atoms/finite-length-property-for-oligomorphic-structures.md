# Finite length and ascending chain properties for oligomorphic structures

Does every oligomorphic structure have the ascending chain property for equivariant subspaces, does every structure homogeneous over a finite relational vocabulary have the finite length property, and does every oligomorphic structure have the finite length property over every field of characteristic $0$?

Let $\mathbb{A}$ be a countable relational structure whose automorphism group $\mathrm{Aut}(\mathbb{A})$ is *oligomorphic* (acting with finitely many orbits on $\mathbb{A}^d$ for every $d \ge 1$), and fix a field $F$ with trivial atom action. In the [orbit-finitely spanned vector space](orbit-finitely-spanned-vector-spaces.md) $\operatorname{Lin}_F(\mathbb{A}^d)$, $\mathbb{A}$ has the *finite length property* over $F$ if for every $d \ge 1$ there is a finite bound on the length of strict chains of $\mathrm{Aut}(\mathbb{A})$-invariant subspaces of $\operatorname{Lin}_F(\mathbb{A}^d)$, and the *ascending chain property* if every ascending chain of such equivariant subspaces stabilizes. The finite length property implies decidability of solvability for equivariant orbit-finite systems of linear equations and equivalence for weighted orbit-finite automata over $\mathbb{A}$.

## Depends on

- [Oligomorphic relational structures](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-02/part-05/oligomorphic.md)
- [Homogeneous relational structures](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-08/homogeneous.md)
- [Oligomorphicity of homogeneous structures over a finite relational vocabulary](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-08/oligomorphic.md)
- [Orbit-finitely spanned vector spaces](orbit-finitely-spanned-vector-spaces.md)

## Proof depends on

None.

## Expansion

- Finite length for equality and ordered atoms.
- Finite length in characteristic $0$ for structures approximated by finite substructures with few orbits.
- Finite length for Fraïssé limits with free amalgamation over finite unary-and-binary vocabularies, including the Rado graph.
- Decidability of solvability for equivariant orbit-finite systems of linear equations under the finite length hypothesis.

## What would settle it

For each of the three questions, either a proof for the full stated class of structures (all oligomorphic structures for the ascending chain property or for characteristic-$0$ finite length; all homogeneous structures over a finite relational vocabulary for finite length over every field), or a concrete counterexample structure with an infinite ascending chain or unbounded finite chains of equivariant subspaces. Resolving specific Fraïssé limits such as the universal partial order or the countable atomless Boolean algebra would test key open instances without by itself settling the general questions.

## Status

The cited LICS 2026 paper reiterates the ascending chain question of Camina and Evans (1991, Question 2) and the finite-vocabulary homogeneous finite-length question of Evans (2026, Question 1.4), poses the characteristic-$0$ oligomorphic finite-length question, and notes that even the universal partial order and the countable atomless Boolean algebra remain open. This page does not certify the present status of these questions.

## Sources

- J. Yang, M. Bojańczyk and B. Klin, "The Finite Length Property of the Rado Graph and Friends", *41st Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2026)*, LIPIcs 380, Schloss Dagstuhl, 2026, author copy <https://www.cs.ox.ac.uk/people/bartek.klin/papers/lics26.pdf>: Abstract and Section 9 (Conclusion, p. 6:25: the three open questions, citations to Camina–Evans 1991 Q. 2 and Evans 2026 arXiv:2603.29606 Q. 1.4, and the open cases of the universal partial order and countable atomless Boolean algebra).
- M. Bojańczyk, J. Fijalkow, B. Klin and J. Moerman, "Orbit-Finite-Dimensional Vector Spaces and Weighted Register Automata", *TheoretiCS* 3, 2024, article 13, doi:10.46298/theoretics.24.13: Section 4 (finite length property for equality and ordered atoms).
