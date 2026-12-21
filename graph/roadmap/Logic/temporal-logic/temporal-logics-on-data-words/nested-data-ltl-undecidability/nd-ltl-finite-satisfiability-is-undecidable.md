# Finite-word satisfiability of ND-LTL is undecidable

**Theorem (Decker, Habermehl, Leucker and Thoma).** Fix an infinite data domain $\Delta$. Satisfiability of [nested data LTL](../nested-data-ltl.md) (ND-LTL) over finite multi-attributed data words is undecidable: under a standard effective encoding of triples $(AP, (A, \le), \varphi)$ consisting of a finite set of propositions $AP$, a finite attribute set $A$ with a tree order $\le$, and an ND-LTL position formula $\varphi$ over $(AP, A)$, the predicate asserting that there exists a nonempty finite multi-attributed data word $w \in (2^{AP} \times \Delta^A)^+$ satisfying $(w, 0) \models \varphi$ is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) (Theorem 5 of the source, finite-word case).

## Depends on

- [Nested data LTL](../nested-data-ltl.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Two-counter machine halting reduces to finite-word ND-LTL satisfiability](minsky-halting-reduces-to-finite-nd-ltl.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- N. Decker, P. Habermehl, M. Leucker and D. Thoma, "Ordered Navigation on Multi-attributed Data Words", in *CONCUR 2014 - Concurrency Theory*, Lecture Notes in Computer Science 8704, Springer, 2014, pp. 497-511, doi:[10.1007/978-3-662-44584-6_34](https://doi.org/10.1007/978-3-662-44584-6_34) (not read; unverified); read as arXiv:1404.6064v1 (<https://arxiv.org/abs/1404.6064v1>, 25 pp.): Section 5, Theorem 5 and the preceding argument (p. 12).
