# Satisfiability of nested data LTL is undecidable

**Theorem (Decker, Habermehl, Leucker and Thoma).** Fix an infinite data domain $\Delta$. Under a standard effective encoding of triples $(AP, (A, \le), \varphi)$ consisting of a finite set of propositions $AP$, a finite attribute set $A$ with a tree order $\le$, and a position formula $\varphi$ of [nested data LTL](../nested-data-ltl.md) over $(AP, A)$:

1. Satisfiability of ND-LTL over nonempty finite multi-attributed data words is undecidable (not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)).
2. Satisfiability of ND-LTL over infinite multi-attributed data words is undecidable.
3. Satisfiability of the class-past fragment ND-LTL$^-$ (omitting the future class operators $\mathsf X^{=}$ and $\mathsf U^{=}$) over infinite multi-attributed data words is undecidable.

(Theorem 5 of the source.)

## Depends on

- [Nested data LTL](../nested-data-ltl.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finite-word satisfiability of ND-LTL is undecidable](nd-ltl-finite-satisfiability-is-undecidable.md)
- [Infinite-word satisfiability of ND-LTL⁻ is undecidable](nd-ltl-minus-infinite-satisfiability-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above. Satisfiability of ND-LTL$^+$ over finite and infinite data words and of ND-LTL$^-$ over finite data words is decidable (Section 6.2, Theorem 7, p. 16 of arXiv:1404.6064v1), and satisfiability of both fragments ND-LTL$^+$ and ND-LTL$^-$ is Ackermann-hard (Section 5, Theorem 4, p. 12). Extending the basic data LTL fragments BD-LTL$^+$ or BD-LTL$^-$ with unrestricted tuple navigation yields an undecidable satisfiability problem (Section 5, Proposition 2, p. 11; proof in Appendix C, p. 20). Emptiness of prefix-closed nested data automata (pNDA) over infinite data words is undecidable (Section 6.2, Corollary 1, p. 16).

## Sources

- N. Decker, P. Habermehl, M. Leucker and D. Thoma, "Ordered Navigation on Multi-attributed Data Words", in *CONCUR 2014 - Concurrency Theory*, Lecture Notes in Computer Science 8704, Springer, 2014, pp. 497-511, doi:[10.1007/978-3-662-44584-6_34](https://doi.org/10.1007/978-3-662-44584-6_34) (not read; unverified); read as arXiv:1404.6064v1 (<https://arxiv.org/abs/1404.6064v1>, 25 pp.): Section 5 (Proposition 2, Lemma 4, Theorems 4 and 5, pp. 11-12), Section 6.2 (Theorem 7 and Corollary 1, p. 16), and Appendix C (pp. 20-21).
