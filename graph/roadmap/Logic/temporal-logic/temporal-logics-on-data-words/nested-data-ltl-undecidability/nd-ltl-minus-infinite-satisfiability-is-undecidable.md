# Infinite-word satisfiability of ND-LTL⁻ is undecidable

**Theorem (Decker, Habermehl, Leucker and Thoma).** Fix an infinite data domain $\Delta$. Satisfiability of the class-past fragment [ND-LTL$^-$](../nested-data-ltl.md) (nested data LTL without the future class operators $\mathsf X^{=}$ and $\mathsf U^{=}$) over infinite multi-attributed data words is undecidable: under a standard effective encoding of triples $(AP, (A, \le), \varphi)$ consisting of a finite set of propositions $AP$, a finite attribute set $A$ with a tree order $\le$, and an ND-LTL$^-$ position formula $\varphi$ over $(AP, A)$, the predicate asserting that there exists an infinite multi-attributed data word $w \in (2^{AP} \times \Delta^A)^\omega$ satisfying $(w, 0) \models \varphi$ is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) (Theorem 5 of the source, ND-LTL$^-$ case).

## Depends on

- [Nested data LTL](../nested-data-ltl.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Repeated control-state reachability in reset multi-counter systems is undecidable](rmcs-repeated-control-state-reachability-is-undecidable.md)
- [Repeated control-state reachability in rMCS reduces to infinite-word ND-LTL⁻ satisfiability](rmcs-repeated-reachability-reduces-to-nd-ltl-minus.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- N. Decker, P. Habermehl, M. Leucker and D. Thoma, "Ordered Navigation on Multi-attributed Data Words", in *CONCUR 2014 - Concurrency Theory*, Lecture Notes in Computer Science 8704, Springer, 2014, pp. 497-511, doi:[10.1007/978-3-662-44584-6_34](https://doi.org/10.1007/978-3-662-44584-6_34) (not read; unverified); read as arXiv:1404.6064v1 (<https://arxiv.org/abs/1404.6064v1>, 25 pp.): Section 5, Theorem 5 and the preceding argument (p. 12).
