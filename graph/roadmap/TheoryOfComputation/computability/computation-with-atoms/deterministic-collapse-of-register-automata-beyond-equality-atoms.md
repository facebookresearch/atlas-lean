# Deterministic collapse of register automata beyond equality atoms

Does the deterministic collapse $\mathrm{NRA} \cap \mathrm{coNRA} = \mathrm{DRA}$ for register automata (without guessing) hold over every oligomorphic $\omega$-stable atom structure, and for one-register automata is admitting a well-quasi-order necessary for this collapse?

Fix a countable oligomorphic relational structure $\mathbb{A}$ of atoms and an orbit-finite input alphabet $A$ (for instance $S \times \mathbb{A}$). A *register automaton* (without guessing) over $\mathbb{A}$ is an orbit-finite automaton whose transitions are equivariant and depend only on the atomic relations among the stored register values and the current input letter, without guessing fresh atoms. Klin, Lasota, and Toruńczyk (FoSSaCS 2021) proved that if a language $L \subseteq A^*$ and its complement $A^* \setminus L$ are both recognized by nondeterministic register automata without guessing, then $L$ is recognized by a deterministic register automaton in two settings: for arbitrary register count over equality atoms (Theorem 1), and for one-register automata over any atom structure $\mathbb{A}$ that admits a well-quasi-order (Theorem 2). They conjecture that Theorem 1 generalizes to all oligomorphic $\omega$-stable atom structures and ask whether admitting a well-quasi-order is necessary for Theorem 2.

## Depends on

None.

## Proof depends on

None.

## Expansion

This node records two open generalizations from Klin, Lasota, and Toruńczyk (FoSSaCS 2021, Section 9). A good expansion adds separate settled pages for: oligomorphic $\omega$-stable atom structures (such as nested equality atoms), well-quasi-ordered atom structures, orbit-finiteness of the set of splits of an orbit-finite family of sets, Theorem 1 (deterministic collapse over equality atoms with elementary bounds), and Theorem 2 (one-register collapse over wqo atoms). This page stays a question until a settling source resolves these questions.

## What would settle it

For the first question, either a proof that $\mathrm{NRA} \cap \mathrm{coNRA} = \mathrm{DRA}$ holds over every oligomorphic $\omega$-stable atom structure, or an oligomorphic $\omega$-stable atom structure admitting a language in $\mathrm{NRA} \cap \mathrm{coNRA} \setminus \mathrm{DRA}$. For the second question, either a proof that every oligomorphic atom structure satisfying the one-register collapse admits a well-quasi-order, or a non-wqo atom structure over which every one-register NRA and co-NRA language is recognized by a DRA.

## Status

The cited FoSSaCS 2021 paper poses both generalizations as open in Section 9 (Final remarks), noting the parallel between the second question and the well-quasi-order dichotomy conjecture for homogeneous structures; this page does not certify their present status.

## Sources

- B. Klin, S. Lasota and S. Toruńczyk, "Nondeterministic and co-Nondeterministic Implies Deterministic, for Data Languages", *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, LNCS 12650, Springer, 2021, doi:10.1007/978-3-030-71995-1_19, author copy <https://www.cs.ox.ac.uk/people/bartek.klin/papers/fossacs21.pdf>: Section 9 (Final remarks, p. 19: conjecture extending Theorem 1 to arbitrary oligomorphic $\omega$-stable atoms, and open question whether admitting a wqo is necessary for Theorem 2).
