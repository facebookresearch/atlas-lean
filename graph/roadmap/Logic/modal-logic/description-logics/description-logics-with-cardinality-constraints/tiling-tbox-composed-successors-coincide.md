# In every model of the SSCC tiling TBox, h∘v and v∘h coincide and are functional

Let $P = (T, H, V)$ be a [quadrant tiling instance](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md), let $\mathcal T_P$ be its [SSCC TBox](sscc-tbox-of-a-quadrant-tiling-instance.md), with role names $h$ and $v$, and let $\mathcal I$ be a model of $\mathcal T_P$: a finitely branching interpretation, as in [ALCSCC](the-description-logic-alcscc.md), that satisfies the concept inclusions of $\mathcal T_P$ and interprets each role $r_{ij}$ with $\mathrm{trans}(r_{ij}) \in \mathcal T_P$ as a transitive relation. Write

$$
h^{\mathcal I} \circ v^{\mathcal I} = \{(d, e) : (d, d') \in h^{\mathcal I} \text{ and } (d', e) \in v^{\mathcal I} \text{ for some } d' \in \Delta^{\mathcal I}\},
$$

and $v^{\mathcal I} \circ h^{\mathcal I}$ likewise with $h$ and $v$ exchanged. Then $h^{\mathcal I} \circ v^{\mathcal I} = v^{\mathcal I} \circ h^{\mathcal I}$, and this relation is functional: every $d \in \Delta^{\mathcal I}$ is related by it to at most one element.

## Remarks

The source states: "Lemma 9.24. If $\mathcal I$ is a model of $\mathcal T_P$, then the binary relations $h^{\mathcal I} \circ v^{\mathcal I}$ and $v^{\mathcal I} \circ h^{\mathcal I}$ coincide and are functional." (p. 129). The source does not define $\circ$; the page adds the definition above.

## Depends on

- [The SSCC TBox of a quadrant tiling instance](sscc-tbox-of-a-quadrant-tiling-instance.md)
- [The description logic ALCSCC](the-description-logic-alcscc.md)

## Proof depends on

None.

## Sources

- F. De Bortoli, *Complexity and Expressive Power of Description Logics with Numerical Constraints*, doctoral thesis, Technische Universität Dresden, 2025 (submitted 8 May 2025, defended 11 August 2025), <https://nbn-resolving.org/urn:nbn:de:bsz:14-qucosa2-989517>, read in the PDF published on Qucosa under CC BY 4.0, with its printed page numbers: §9.4, Lemma 9.24 and its proof, p. 129.
- F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, "Concrete Domains Meet Expressive Cardinality Restrictions in Description Logics (extended version)", arXiv:2505.21103v1, <https://arxiv.org/abs/2505.21103v1>, an unrefereed preprint: Appendix C.2, Lemma 12, p. 30, the same statement.
