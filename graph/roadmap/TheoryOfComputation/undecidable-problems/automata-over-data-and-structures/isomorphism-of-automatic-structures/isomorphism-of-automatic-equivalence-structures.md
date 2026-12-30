# Isomorphism of automatic equivalence structures is Π⁰₁-complete

Whether two automatic presentations describe isomorphic equivalence structures is a co-recursively-enumerable-complete problem, so it is undecidable.

**Theorem.** An *equivalence structure* is a structure $(D; E)$ with $E$ an equivalence relation on $D$. The isomorphism problem for [automatic](automatic-structure.md) equivalence structures, which asks, given automatic presentations $P_1, P_2$ of equivalence structures, whether $S(P_1) \cong S(P_2)$, is complete for the class [$\Pi^0_1$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md) of the arithmetical hierarchy. In fact there is a single automatic equivalence structure $E_{\mathrm{Good}}$ such that the set of automatic presentations $P$ with $S(P) \cong E_{\mathrm{Good}}$ is $\Pi^0_1$-hard (Proposition 4 of the source).

The construction turns an equivalence structure into a tree of height $2$ (a root, one child per class, and the elements of each class below it), so the isomorphism problem for automatic trees of height at most $2$ is $\Pi^0_1$-hard as well (Corollary 6).

For trees of height at most $2$, the [bounded-height classification](automatic-tree-isomorphism-is-pi-2n-3-complete.md) gives the matching upper bound. It also covers every greater fixed height.

## Depends on

- [Automatic structure](automatic-structure.md)
- [Arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Equivalence relation](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Co-recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Many-one reducibility](../../../degrees-and-hierarchies/many-one-reducible-mk.md)
- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)

## Proof depends on

- Class counts: [uniform decidability of first-order logic with the infinity quantifier on automatic structures](automatic-structure.md)
- [The $\Sigma^0_1$ characterization of recursively enumerable predicates](../../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- Polynomial class sizes: [regularity of word equality and closure of regular relations under intersection](../../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/regular-and-automatic-relations/regular-relations.md) and [closure of regular languages under inverse sequential transduction](../../../automata-and-formal-languages/regular-languages-and-finite-automata/sequential-transducers-mealy-and-moore-machines/is-regular-preimage.md)
- [Strictness of the arithmetical hierarchy](../../../degrees-and-hierarchies/hierarchy-strict.md)

## Sources

- D. Kuske, J. Liu and M. Lohrey, "The Isomorphism Problem on Classes of Automatic Structures", in *Proceedings of the 25th Annual IEEE Symposium on Logic in Computer Science (LICS 2010)*, IEEE Computer Society, 2010, pp. 160–169, doi:[10.1109/LICS.2010.10](https://doi.org/10.1109/LICS.2010.10); read as arXiv:1001.2086v1, whose numbering is used here: Section 3 (the function $h_E$, Lemmas 2 and 3, Proposition 4, Theorem 5) and Corollary 6.
