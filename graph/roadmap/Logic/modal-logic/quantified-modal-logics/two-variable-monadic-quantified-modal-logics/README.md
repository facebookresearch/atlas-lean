# Two-variable monadic quantified modal logics

Every logic between $\mathbf{QK}$ and $\mathbf{QGL}$, between $\mathbf{QK}$ and $\mathbf{QGrz}$, or between $\mathbf{QK}$ and $\mathbf{QKTB}$ is undecidable already for formulas with two individual variables and a single monadic predicate letter, without constants, function symbols or equality.

- [The two-variable language with a single monadic predicate letter](two-variable-language-with-one-monadic-letter.md)
- [Logics between QK and QGL or QGrz are undecidable with two variables and one monadic letter](sublogics-of-qgl-and-qgrz-are-undecidable.md)
- [QK, QT, QD, QK4, QS4, QGL and QGrz are undecidable with two variables and one monadic letter](qk-to-qgrz-are-undecidable.md)
- [Logics between QK ⊕ bf and QGL ⊕ bf or QGrz ⊕ bf are undecidable with two variables and one monadic letter](with-the-barcan-formula.md)
- [Logics between QK and QKTB are undecidable with two variables and one monadic letter](sublogics-of-qktb-are-undecidable.md)
- [QKB and QKTB are undecidable with two variables and one monadic letter](qkb-and-qktb-are-undecidable.md)

Kontchakov, Kurucz and Zakharyaschev (2005) reduce the tiling problem for $\mathbb{N} \times \mathbb{N}$ to satisfiability of two-variable formulas with two binary letters and finitely many monadic letters. Rybakov and Shkatov first replace the binary letters by modal formulas in monadic letters, which gives suitable two-variable monadic formulas for $\mathbf{QK}$ and the logics of all frames for GL and for Grz. They then adapt Halpern's technique for single-variable propositional fragments: each monadic letter $P_i$ is replaced by a formula built from the single letter $P$ and modal prefixes that, in a suitably shaped model, picks out the worlds encoding $P_i$, without introducing new individual variables. Since the encoded formula is satisfiable in the weakest logic exactly when it is satisfiable in the strongest one, every logic in the interval is undecidable. For $\mathbf{QKTB}$ the same argument runs on reflexive symmetric frames.

The results are tight in one direction: for $\mathbf{QK}$, $\mathbf{QT}$, $\mathbf{QK4}$ and $\mathbf{QS4}$, additionally requiring that $\Box$ apply only to formulas with at most one free variable gives decidable fragments (Wolter and Zakharyaschev, 2001).

## Sources

M. Rybakov and D. Shkatov, "Undecidability of first-order modal and intuitionistic logics with two variables and one monadic predicate letter", *Studia Logica* 107(4):695–717, 2019, doi:[10.1007/s11225-018-9815-7](https://doi.org/10.1007/s11225-018-9815-7); read as [arXiv:1706.05060v5](https://arxiv.org/abs/1706.05060v5), a corrected version of the published paper, whose page numbers are used: Section 2, pp. 2–11 (Theorem 2.6, Corollary 2.7, Remark 2.8, Theorem 2.11 and Corollary 2.12, and the remark on F. Wolter and M. Zakharyaschev, "Decidable fragments of first-order modal logics", *Journal of Symbolic Logic* 66 (2001), 1415–1438, Theorem 5.1, on p. 9). Correction: *Studia Logica* 110(2):597–598, 2022, doi:[10.1007/s11225-021-09977-8](https://doi.org/10.1007/s11225-021-09977-8), which corrects the proof of Theorem 2.6 and the formulas of Section 2.3 and points to the arXiv text for the corrected paper.
