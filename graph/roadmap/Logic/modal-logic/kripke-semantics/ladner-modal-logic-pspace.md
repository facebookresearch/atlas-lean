# Ladner's complexity of the modal logics K, T and S4

Provability and satisfiability in the modal logics K, T and S4 are PSPACE-complete and every normal logic between K and S4 is PSPACE-hard, while for S5 nonprovability is NP-complete, so S5-satisfiability is NP-complete and S5-provability coNP-complete.

**Theorem (Ladner, 1977).** Consider modal formulas over a countably infinite supply of proposition letters, given in a standard encoding (so the number of distinct letters in an input is unbounded). (i) For $L \in \{\mathbf K, \mathbf T, \mathbf{S4}\}$, the set of $L$-provable formulas and the set of $L$-satisfiable formulas are $\mathrm{PSPACE}$-complete. (ii) For every normal modal logic $L$ with $\mathbf K \subseteq L \subseteq \mathbf{S4}$, the set of $L$-provable formulas is $\mathrm{PSPACE}$-hard under polynomial-time reductions. (iii) The set of formulas that are not provable in $\mathbf{S5}$ is $\mathrm{NP}$-complete; equivalently, $\mathbf{S5}$-satisfiability is $\mathrm{NP}$-complete and $\mathbf{S5}$-provability is $\mathrm{coNP}$-complete.

## Expansion

Upper bounds come from tableau procedures that explore a model depth-first, storing only one branch of polynomial length; for $\mathbf{S4}$ the tableau is made finite by loop checking on sets of subformulas. Provability and satisfiability are interreducible via $L \vdash \varphi$ iff $\neg\varphi$ is not $L$-satisfiable, using Kripke completeness, and $\mathrm{PSPACE}$ is closed under complement. Hardness encodes quantified Boolean formulas by formulas whose satisfying models contain trees of truth assignments; the encoding is satisfiable in $\mathbf{S4}$ exactly when it is in $\mathbf K$, which gives (ii). For $\mathbf{S5}$, $\varphi$ is not provable iff $\neg\varphi$ is satisfiable, and every satisfiable formula has an $\mathbf{S5}$ model consisting of one cluster with at most $|\varphi|$ worlds, which can be guessed and checked in polynomial time; $\mathrm{NP}$-hardness comes from propositional satisfiability.

Key unstated prerequisites needed before this node is ready for formalization:

- Tableau procedures in polynomial space with loop checking
- Encodings of quantified Boolean formulas into modal formulas
- Linear-size cluster models for S5

## Depends on

- [Soundness and completeness of K](../soundness-and-completeness-of-normal-modal-logic/derivable-k-iff.md)
- [Strong completeness of S4](../soundness-and-completeness-of-normal-modal-logic/completeness-s4.md)

## Proof depends on

- [Soundness and completeness of K](../soundness-and-completeness-of-normal-modal-logic/derivable-k-iff.md)
- [Strong completeness of S4](../soundness-and-completeness-of-normal-modal-logic/completeness-s4.md)

## Sources

- R. E. Ladner, "The computational complexity of provability in systems of modal propositional logic", SIAM Journal on Computing 6(3) (1977), 467–480, [doi:10.1137/0206033](https://doi.org/10.1137/0206033) (main theorems, including NP-completeness of S5 nonprovability).
