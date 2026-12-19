# Separably closed fields are finitely undecidable

For every prime $p$ and every degree of imperfection $e$, finite or infinite, the complete theory of separably closed fields of characteristic $p$ and imperfection degree $e$ is finitely undecidable: although decidable, none of its finitely axiomatized subtheories is decidable.

**Setting.** For a prime $p$ and $e \in \mathbb{N}_{>0} \cup \{\infty\}$, $\mathsf{SCF}_{p,e}$ is the theory, in the language of rings, of separably closed fields of characteristic $p$ whose degree of imperfection $[K : K^p] = p^e$ (degree of imperfection $e$; for $e = \infty$, larger than every $n$). Each $\mathsf{SCF}_{p,e}$ is complete and decidable; the source states decidability in its Example 3.9 and, for both facts, refers to F. Delon, "Separably closed fields", in *Model Theory and Algebraic Geometry*, Lecture Notes in Mathematics 1696, Springer, 1999, pp. 143–177 (decidability at pp. 146–153).

**Theorem (Tyrrell).** Let $p$ be a prime. For every $e \in \mathbb{N}_{>0}$, $\mathsf{SCF}_{p,e}$ is [finitely undecidable](finitely-undecidable-theories.md) (Corollary 3.7), and $\mathsf{SCF}_{p,\infty}$ is finitely undecidable (Corollary 3.8).

The case $e = 0$, algebraically closed fields of characteristic $p$, is Ziegler's earlier result.

## Depends on

- [Finitely undecidable theories](finitely-undecidable-theories.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Separable extension](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Definable integers or polynomial rings make the theory of a field hereditarily undecidable](definable-integers-give-hereditary-undecidability.md)
- [Ziegler's subfields of a separably closed field of finite imperfection degree](ziegler-fields-in-a-separably-closed-field.md)
- [Compactness theorem for first-order logic](../../compactness-theorem-for-first-order-logic.md)

## Expansion

- Prove that for each prime $q \neq p$ the field $K_q$ of Ziegler's subfields can be chosen to contain $\widetilde{\mathbb F_p(t)}(u_1, \ldots, u_e)$ and to be separable and algebraic over it (Tyrrell, 2025, Section 3, the construction and the proof of Proposition 3.1).
- Prove that for a family of structures $(M_i)_{i \in I}$ and an ultrafilter $\mathcal U$ on $I$, a first-order sentence $\varphi$ holds in the ultraproduct $\prod_i M_i / \mathcal U$ if and only if the set of $i$ with $M_i \models \varphi$ belongs to $\mathcal U$ (used without proof in Tyrrell, 2025, proof of Corollary 3.7).
- Prove that $u_1, \ldots, u_e$ form a $p$-basis of the separable closure of $\widetilde{\mathbb F_p(t)}(u_1, \ldots, u_e)$ (used without proof in Tyrrell, 2025, proof of Corollary 3.7).
- Prove that an algebraic extension of a field of characteristic $p$ does not have a larger degree of imperfection (used without proof in Tyrrell, 2025, proof of Corollary 3.7).

## Sources

- B. Tyrrell, "Finite undecidability in NIP fields", *The Journal of Symbolic Logic* 90(2):509–532, 2025, doi:10.1017/jsl.2023.73; read as arXiv:2210.12729v4, <https://arxiv.org/abs/2210.12729v4>: Corollaries 3.7 and 3.8, Proposition 3.1 and Section 3 of arXiv:2210.12729v4.
