# A fixed rational subset of the two-dimensional lamplighter group with undecidable membership

For every $n \ge 2$, the wreath product $\mathbb{Z}/n\mathbb{Z} \wr (\mathbb{Z} \times \mathbb{Z})$ contains a fixed rational subset whose membership problem is undecidable; hence $G \wr (\mathbb{Z} \times \mathbb{Z})$ has undecidable rational subset membership problem for every non-trivial finitely generated group $G$.

For $n \ge 2$ let $\mathbb{Z}/n\mathbb{Z} \wr (\mathbb{Z} \times \mathbb{Z})$ be the restricted wreath product. Then (source):

1. there is a fixed rational subset of $\mathbb{Z}/n\mathbb{Z} \wr (\mathbb{Z} \times \mathbb{Z})$ whose membership problem is undecidable (Theorem 10);
2. for every non-trivial finitely generated group $G$, the wreath product $G \wr (\mathbb{Z} \times \mathbb{Z})$ has a fixed rational subset with undecidable membership problem, so its rational subset membership problem is undecidable (Corollary 11). The source states clause 2 for every non-trivial group; it is restricted here to finitely generated $G$, for which $G \wr (\mathbb{Z} \times \mathbb{Z})$ is finitely generated and its elements are words over a finite alphabet.

## Depends on

- [Rational subset membership problem](rational-subset-membership-problem.md)
- [Rational Subset Membership Solvable](rational-subset-membership-solvable.md), for decidability with both the automaton and the word as inputs.
- [Membership problem for a subset of a finitely generated group](membership-problem-for-a-subset.md)
- [Group](../../../group-basics/group.md)
- [Finitely generated group](../../finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Restricted wreath product](../../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md), for a fixed machine with an undecidable halting set.
- [Semidirect product of groups](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md), for the group law on a module and its acting group.
- [The integer powers of a group element that equal the identity are the multiples of its order](../../../orders-and-spectra/element-order-divides-exponent.md), for the kernel of $k \mapsto g^k$ for a group element $g$ of finite or infinite order.
- [A fixed submonoid of Z wr (Z x Z) with undecidable membership](submonoid-membership-wreath-z-by-z-squared.md)
- [Rational subsets as the smallest closed family](is-rational-subset-iff-mem-smallest-clos.md), for closure under finite unions, products and generation of submonoids.
- [Subset Membership many One Reducible](../subset-membership-many-one-reducible.md), for computable word translation with only the target evaluation required to be surjective.
- [Is Rational iff exists dfa](../is-rational-iff-exists-dfa.md), for the finite automaton description of a rational subset.
- [Every finite NFA has an encoding](../../../../TheoryOfComputation/decision-procedures/encoded-finite-automata/exists-language-eq-2.md), for an automaton code with the same language.
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Write $H = \mathbb{Z}^2$ and $R = \mathbb{Z}/n\mathbb{Z}$ with $n \ge 2$. The missing results are:

- **Undecidable module subset sum (Theorem 8).** There are a free $R[H]$-module $M$ of finite rank and a fixed finite set $F \subseteq M \setminus \{0\}$ for which it is undecidable, given $m \in M$ by its finite coefficient lists in a fixed basis, whether $m = \sum_{i=1}^k g_i f_i$ for some $k \ge 0$, pairwise distinct $g_i \in H$ and possibly repeated $f_i \in F$.
- **Rational encoding (Proposition 9).** A many-one reduction of this subset sum problem to membership in a fixed rational subset of $M \rtimes H$, where $H$ acts by the module action.
- **Embedding for finite-rank modules.** An embedding of $M \rtimes H$ into $R \wr H$, with the additive group of $R$ as the lamp group.
- **Cyclic lamp subgroups.** For every non-trivial finitely generated group $G$, an embedding of $\mathbb{Z} \wr H$ or of $(\mathbb{Z}/d\mathbb{Z}) \wr H$ for some $d \ge 2$ into $G \wr H$.

## Sources

- M. Lohrey and B. Steinberg, "Tilings and submonoids of metabelian groups", Theory of Computing Systems 48 (2011), no. 2, 411–427, https://doi.org/10.1007/s00224-010-9264-9; read in arXiv:0903.0648v1 (Theorem 8, Proposition 9, Theorem 10 and Corollary 11 in the section on rational subsets of two-dimensional lamplighter groups of arXiv:0903.0648v1).
