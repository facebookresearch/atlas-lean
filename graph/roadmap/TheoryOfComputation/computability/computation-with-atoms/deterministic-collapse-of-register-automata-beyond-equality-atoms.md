# Deterministic collapse of register automata beyond equality atoms

Does the deterministic collapse $\mathrm{NRA} \cap \mathrm{coNRA} = \mathrm{DRA}$ for register automata (without guessing) hold over every oligomorphic $\omega$-stable atom structure, and for one-register automata is admitting a well-quasi-order necessary for this collapse?

Fix a countable oligomorphic relational structure $\mathbb{A}$ of atoms and an orbit-finite input alphabet $A$ (for instance $S \times \mathbb{A}$). A *register automaton* (without guessing) over $\mathbb{A}$ is an orbit-finite automaton whose transitions are equivariant and depend only on the atomic relations among the stored register values and the current input letter, without guessing fresh atoms. Klin, Lasota, and Toruńczyk (FoSSaCS 2021) proved that if a language $L \subseteq A^*$ and its complement $A^* \setminus L$ are both recognized by nondeterministic register automata without guessing, then $L$ is recognized by a deterministic register automaton in two settings: for arbitrary register count over equality atoms (Theorem 1), and for one-register automata over any atom structure $\mathbb{A}$ that admits a well-quasi-order (Theorem 2). They conjecture that Theorem 1 generalizes to all oligomorphic $\omega$-stable atom structures and ask whether admitting a well-quasi-order is necessary for Theorem 2.

## Depends on

- [Oligomorphic relational structures](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-02/part-05/oligomorphic.md)
- [$\omega$-stability of a first-order theory](../../../Logic/model-theory/categoricity-and-stability/definable-sets-types-and-algebraic-closure-with/omega-stable.md)
- [Atom structures admitting a well-quasi-order](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/atom-structures/admits-wqo.md)
- [Orbit-finite sets](../../../ComputerScience/programming-language-semantics/nominal-sets/orbit-finite.md)

## Proof depends on

None.

## Expansion

This node records two open generalizations from Klin, Lasota, and Toruńczyk (FoSSaCS 2021, Section 9). It remains to cover $\omega$-stability of the theory of nested equality atoms and the register-automaton conclusion of Theorem 2 in its full generality. This page stays a question until a settling source resolves these questions.

## What would settle it

For the first question, either a proof that $\mathrm{NRA} \cap \mathrm{coNRA} = \mathrm{DRA}$ holds over every oligomorphic $\omega$-stable atom structure, or an oligomorphic $\omega$-stable atom structure admitting a language in $\mathrm{NRA} \cap \mathrm{coNRA} \setminus \mathrm{DRA}$. For the second question, either a proof that every oligomorphic atom structure satisfying the one-register collapse admits a well-quasi-order, or a non-wqo atom structure over which every one-register NRA and co-NRA language is recognized by a DRA.

## Status

The cited FoSSaCS 2021 paper poses both generalizations as open in Section 9 (Final remarks), noting the parallel between the second question and the well-quasi-order dichotomy conjecture for homogeneous structures; this page does not certify their present status.

## Related results

For input alphabets $S \times \mathbb{A}$ with $S$ finite:

- Over infinite equality atoms, see [Theorem 1](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-02/part-08/nra-and-co-nra-imp-dra.md), the [equality of language classes](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-02/part-08/dra-recognizable-iff-nra-and-co-nra.md) and the [elementary bounds on registers and configuration orbits](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-02/part-09/exists-dra-with-elementary-bounds.md). See also [orbit-finiteness of splits over equality atoms](../../../ComputerScience/programming-language-semantics/nominal-sets/orbit-finite-splits.md) for equivariant orbit-finite families of finitely supported sets with a uniform bound on support size.
- [Nested equality atoms](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-02/part-02/nested-eq-structure.md) are [oligomorphic](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-02/part-02/oligomorphic-nested-eq-structure.md) and [admit a well-quasi-order](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-02/part-03/admits-wqo-nested-eq-structure.md). With both factors infinite, the [collapse for nested equality](dra-recognizable-iff-nra-and-co-nra-nest.md) allows arbitrary register counts.
- Suppose one-register automata recognize $L$ and its complement over atoms admitting a well-quasi-order. The [orbit-finite automaton form of Theorem 2](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-02/part-08/theorem-2-orbit-finite-deterministic-aut.md) gives a deterministic automaton with an orbit-finite state space. The [register-automaton form](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-01/one-nra-and-co-one-nra-imp-dra-of-qf-orb.md) linked here also assumes oligomorphy and quantifier-free orbit guards.

## Sources

- B. Klin, S. Lasota and S. Toruńczyk, "Nondeterministic and co-Nondeterministic Implies Deterministic, for Data Languages", *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, LNCS 12650, Springer, 2021, doi:10.1007/978-3-030-71995-1_19, author copy <https://www.cs.ox.ac.uk/people/bartek.klin/papers/fossacs21.pdf>: Section 9 (Final remarks, p. 19: conjecture extending Theorem 1 to arbitrary oligomorphic $\omega$-stable atoms, and open question whether admitting a wqo is necessary for Theorem 2).
