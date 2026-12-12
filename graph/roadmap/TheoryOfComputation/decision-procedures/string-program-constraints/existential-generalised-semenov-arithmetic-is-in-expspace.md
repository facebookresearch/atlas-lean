# Existential generalised Semënov arithmetic is in EXPSPACE

The existential fragment of generalised Semënov arithmetic, the existential theory of the natural numbers with addition, the power relation $\{(a, 2^a)\}$ and regular predicates on tuples of binary numerals, is decidable in EXPSPACE.

Consider the existential fragment of [generalised Semënov arithmetic](generalised-semenov-arithmetic.md), whose formulas are sized as defined there. Deciding the truth of its sentences, equivalently the satisfiability of its quantifier-free formulas, is possible in deterministic exponential space in the size $|\Phi|$ of the formula.

## Depends on

- [Generalised Semënov arithmetic](generalised-semenov-arithmetic.md)
- [The class EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [Positive conjunctive formulas of Semënov arithmetic have restricted LAVASS](positive-conjunctive-semenov-formulas-have-restricted-lavass.md)
- [Closure properties of LAVASS languages](closure-properties-of-lavass-languages.md)
- [Languages of restricted LAVASS are closed under union, intersection and projections](languages-of-restricted-lavass-are-closed-under-union-intersection-and-projections.md)
- [Emptiness of restricted LAVASS is in nondeterministic exponential space](emptiness-of-restricted-lavass-is-in-nspace.md)
- [Savitch's theorem: NPSPACE = PSPACE](../../complexity-classes/savitch.md)

## Remarks

The source's claims beyond the statement above. Draghici, Haase and Manea define "the family of formulas $\Phi_n \equiv x_1 = 1 \wedge \bigwedge_{1 \le i \le n} x_{i+1} = 2^{x_i} \wedge y < x_n$" (Section 1) and write: "Note that obtaining an elementary upper bound is non-trivial since, e.g., the family of formulas $\Phi_n$ above shows that smallest solution of an existential formula can be non-elementary in bit-length." (Section 1). They also write: "It is clear that generalised Semënov arithmetic is PSPACE-hard since it can readily express the DFA intersection non-emptiness problem, but this still leaves a considerable gap with respect to the EXPSPACE upper bound we established." (Section 7). The source states the PSPACE-hardness without proof.

## Sources

- A. Draghici, C. Haase and F. Manea, "Semënov arithmetic, affine VASS, and string constraints", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 29, 2024, doi:[10.4230/LIPIcs.STACS.2024.29](https://doi.org/10.4230/LIPIcs.STACS.2024.29), numbering of this published version: Theorem 1 (Section 2.3) and its proof in Appendix A.2.
