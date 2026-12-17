# Knapsack is undecidable for wreath products over the Heisenberg group

For every finitely generated non-trivial group $G$, the knapsack problem for the restricted wreath product $G \wr H_3(\mathbb{Z})$ over the discrete Heisenberg group is undecidable, although the knapsack problem for $H_3(\mathbb{Z})$ itself is decidable.

Let $H_3(\mathbb{Z})$ be the discrete Heisenberg group of upper unitriangular $3 \times 3$ integer matrices, and for a group $G$ let $G \wr H_3(\mathbb{Z})$ be the restricted wreath product, the semidirect product of the finitely supported functions $H_3(\mathbb{Z}) \to G$ with $H_3(\mathbb{Z})$ acting by translation. For every finitely generated non-trivial group $G$, the knapsack problem $\mathrm{KP}(G \wr H_3(\mathbb{Z}))$, with exponents in the natural numbers, is undecidable (Theorem 3.3 of the source).

## Depends on

- [Solvable knapsack instance with natural exponents](knapsack-instance-with-natural-exponents.md)
- [Group](../../../group-basics/group.md)
- [Restricted wreath product](../../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Positive intersection knapsack](positive-intersection-knapsack.md)
- [Positive Cayley-graph satisfiability is undecidable in the Heisenberg group](heisenberg-positive-sat-undecidable.md)

## Expansion

Section 6 encodes finite systems of equations over the nonnegative integers as positive existential sentences over the extended Cayley graph of $H_3(\mathbb Z)$. Powers of the central matrix represent integers, and Lemma D.1 supplies the product of two exponents in the central coordinate. This establishes the undecidability of $\mathrm{SAT}^+(H_3(\mathbb Z))$. The remaining logical bridge is the effective reduction from $\mathrm{SAT}^+(H)$ to $\mathrm{KP}^+(H)$ in Lemma A.4, the direction of Theorem 3.2 that gives undecidability of $\mathrm{KP}^+(H_3(\mathbb Z))$.

The wreath-product step uses the characterization in Theorem 3.1. For finitely generated $G\ne 1$ and infinite finitely generated $H$, it requires decidability of systems of exponent equations over $G$ together with decidability of $\mathrm{KP}^+(H)$ when $G$ is abelian, or of the full intersection problem $\mathrm{KP}^{\pm}(H)$ otherwise. The full problem permits disjointness constraints in addition to loop constraints and contains the positive problem as the restriction with no disjointness constraints. Thus the characterization transfers positive intersection undecidability at $H=H_3(\mathbb Z)$ to ordinary knapsack in the wreath product for either kind of lamp group.

Two separate comparison results remain: Ganardi, König, Lohrey and Zetzsche proved undecidability for $G\wr(H_3(\mathbb Z)\times\mathbb Z^\ell)$ for some $\ell$ (Theorem 5.2 of their STACS 2018 paper), whereas König, Lohrey and Zetzsche proved decidability of ordinary knapsack in $H_3(\mathbb Z)$ itself (Theorem 6.8 of their 2016 paper).

## Sources

- P. Bergsträßer, M. Ganardi and G. Zetzsche, "A characterization of wreath products where knapsack is decidable", 38th International Symposium on Theoretical Aspects of Computer Science (STACS 2021), Leibniz International Proceedings in Informatics (LIPIcs) 187 (2021), article 11, https://doi.org/10.4230/LIPIcs.STACS.2021.11; read in arXiv:2101.06132v1 (Theorem 3.3 of arXiv:2101.06132v1, with the undecidability of $\mathrm{KP}^+(H_3(\mathbb{Z}))$ proved in its section "Applications").
