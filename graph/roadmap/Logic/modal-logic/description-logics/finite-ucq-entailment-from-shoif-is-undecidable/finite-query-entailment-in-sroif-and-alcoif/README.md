# Finite query entailment in SROIF⁻ and ALCOIF

The construction for SHOIF adapts to two related logics (Rudolph). In SROIF⁻, which adds complex role inclusion axioms under the simplicity and regularity constraints, a new role spans the role chains that the two conjunctive queries for SHOIF detect, so a single one-atom conjunctive query detects both; the finite entailment problem for conjunctive queries over SROIF⁻ knowledge bases is therefore undecidable. For ALCOIF, the SHOIF knowledge bases with no role inclusions and no transitivity axioms, a two-way regular path query takes the place of the conjunctive queries in the source's result on finite 2RPQ entailment, whose reduction the source takes from cited work on query rewriting.

- [SROIF⁻ knowledge bases](sroif-minus-knowledge-bases.md)
- [The finite CQ entailment problem for SROIF⁻ knowledge bases](finite-cq-entailment-problem-sroif-minus.md)
- [The knowledge base of a Post correspondence instance with the badcycle axioms is a SROIF⁻ knowledge base](pcp-knowledge-base-is-sroif-minus.md)
- [Forbidding badcycle loops excludes matches of both queries](badcycle-loops-detect-both-queries.md)
- [A Post correspondence instance has a solution if and only if its SROIF⁻ knowledge base does not finitely entail a one-atom query](pcp-reduces-to-finite-cq-non-entailment-sroif-minus.md)
- [The finite CQ entailment problem for SROIF⁻ knowledge bases is undecidable](finite-cq-entailment-from-sroif-minus-is-undecidable.md)
- [Two-way regular path queries](two-way-regular-path-queries.md)
- [ALCOIF knowledge bases](alcoif-knowledge-bases.md)
- [The finite 2RPQ entailment problem for ALCOIF knowledge bases](finite-2rpq-entailment-problem-alcoif.md)
- [A Post correspondence instance has a solution if and only if its ALCOIF knowledge base does not finitely entail a two-way regular path query](pcp-reduces-to-finite-2rpq-non-entailment-alcoif.md)
- [The finite 2RPQ entailment problem for ALCOIF knowledge bases is undecidable](finite-2rpq-entailment-from-alcoif-is-undecidable.md)
- [Out-of-order PCP boundaries give a closed two-way path](out-of-order-pcp-boundaries-give-a-closed-two-way-path.md)

## Sources

S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: the section *Related Undecidability Results*, pp. 252–253 (the sections *Finite CQ Entailment in SROIF⁻* and *Finite 2RPQ Entailment from ALCOIF KBs*, Definition 14, Theorems 12 and 15 and Corollaries 13 and 16).
