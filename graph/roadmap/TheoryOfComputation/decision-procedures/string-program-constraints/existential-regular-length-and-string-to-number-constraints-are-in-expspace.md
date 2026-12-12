# Existential regular, length and string-to-number constraints are in EXPSPACE

The existential fragment of the theory of binary strings with regular-membership, length and string-to-number atoms, without concatenation, is decidable in EXPSPACE.

Consider the [theory $T^{\mathrm{RE}}_{\mathrm{ln}}$ of binary strings with regular, length and string-to-number constraints](binary-string-theory-with-regular-length-and-string-to-number.md), and its existential fragment as defined there: the existential sentences of the whole signature, with string constants and mixed integer terms, not only those built from the four atomic forms listed there, with formulas sized as defined there. Satisfiability of such a formula is decidable in [EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md) in its size.

## Depends on

- [The theory of binary strings with regular, length and string-to-number constraints](binary-string-theory-with-regular-length-and-string-to-number.md)
- [The class EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [Binary string constraints translate to generalised Semënov arithmetic](binary-string-constraints-translate-to-generalised-semenov-arithmetic.md)
- [Existential generalised Semënov arithmetic is in EXPSPACE](existential-generalised-semenov-arithmetic-is-in-expspace.md)

## Remarks

The source's claims beyond the statement above. Draghici, Haase and Manea write: "In this section, we show that a certain fragment of string constraints, whose decidability status has been left open in the literature, can be reduced in logarithmic space to generalised Semënov arithmetic, and is hence decidable in EXPSPACE." (Section 6). In Appendix A.4 they write: "Without loss of generality, we may assume that atomic formulas of $T^{\mathrm{RE}}_{\mathrm{ln}}$ are one of the following:" (the four forms listed on the theory's page) and "Furthermore, in a quantifier-free formula $\varphi$ of $T^{\mathrm{RE}}_{\mathrm{ln}}$, we may without loss of generality assume that all atomic formulas occur positive, except for atomic formulas $s = t$." They write: "Formulas of this class of string constraints appear widely in practice – in fact, all formulas in the extensive collection of standard real-world benchmark sets featured in [3, 4] lie in this class or can be reduced to formulas of this class by standard methods." (Section 1). None of these claims is proved in the source.

## Sources

- A. Draghici, C. Haase and F. Manea, "Semënov arithmetic, affine VASS, and string constraints", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 29, 2024, doi:[10.4230/LIPIcs.STACS.2024.29](https://doi.org/10.4230/LIPIcs.STACS.2024.29), numbering of this published version: Section 6, Theorem 15, and Appendix A.4.
