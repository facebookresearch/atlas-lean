# A fixed submonoid of Z wr Z with undecidable membership

The wreath product $\mathbb{Z} \wr \mathbb{Z}$ contains a fixed finitely generated submonoid whose membership problem is undecidable; consequently Thompson's group $F$ and Baumslag's finitely presented metabelian group contain such submonoids.

Let $\mathbb{Z} \wr \mathbb{Z}$ be the restricted wreath product, the semidirect product of the finitely supported functions $\mathbb{Z} \to \mathbb{Z}$ with $\mathbb{Z}$ acting by translation. There is a fixed finitely generated submonoid $M$ of $\mathbb{Z} \wr \mathbb{Z}$ whose membership problem is undecidable (Theorem 6 of the source).

Since $\mathbb{Z} \wr \mathbb{Z}$ embeds in both, Thompson's group $F$ and Baumslag's finitely presented metabelian group $\langle a, s, t \mid [s, t] = [a^t, a] = 1,\ a^s = a a^t \rangle$ contain finitely generated submonoids with undecidable membership problem (Corollary 1). By contrast, the source proves that $H \wr V$ has decidable [rational subset membership problem](rational-subset-membership-problem.md) for every finite group $H$ and virtually free group $V$, in particular for $H \wr \mathbb{Z}$ (Theorem 3).

## Depends on

- [Membership problem for a subset of a finitely generated group](membership-problem-for-a-subset.md)
- [Thompson's group $F$ by its standard presentation](../../../../Geometry/geometric-group-theory/branch-and-thompson-groups/thompson-s-group-f/thompson-f.md)
- [Restricted wreath product](../../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md)
- [Group](../../../group-basics/group.md)
- [Submonoid membership problem](submonoid-membership-problem.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Group given by generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md), for the meaning of Baumslag's presentation.
- [Metabelian groups](../../../../Geometry/geometric-group-theory/finite-permutation-approximations/permutation-stability/metabelian.md), for the condition on the second derived subgroup.
- [Rational subset membership problem](rational-subset-membership-problem.md), for the automaton and word inputs over a finite generating alphabet.
- [Free group](../../../free-groups/free-group.md), for the free subgroup in the definition of virtual freeness.
- [Index of a subgroup](../../../group-basics/cosets-index-and-normality/subgroup-index.md), for the finite-index condition.

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

- [Some multi-stack machine has an undecidable halting set](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md), for undecidability with one fixed machine and variable input.
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md), for the characterization of recognizable sets as domains of partial recursive functions.
- [Subset Membership many One Reducible](../subset-membership-many-one-reducible.md), for the reduction between word evaluations for a fixed subset when the target evaluation is surjective.
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md), for closure of decidable predicates under computable preimages.

## Expansion

- **Fixed-machine acceptance (Theorem 4).** For some fixed two-counter machine $C$ with initial state $q_0$ and final state $q_f$, it is undecidable, given $m,n \in \mathbb{N}$, whether $(q_0,m,n)$ reaches $(q_f,0,0)$.
- **Submonoid representation of acceptance (Theorem 5).** For this $C$ there are a finite nonempty set $\Sigma$, a fixed finitely generated submonoid $N$ of $\mathbb{Z}^{\Sigma} \wr \mathbb{Z}$ and a computable map $(m,n) \mapsto w_{m,n}$ to words over a fixed finite set of group generators and their inverses. The word $w_{m,n}$ represents an element of $N$ exactly when $(q_0,m,n)$ reaches $(q_f,0,0)$ in $C$.
- **Finite-index embedding.** For each integer $d \ge 1$, $\mathbb{Z}^d \wr \mathbb{Z}$ is isomorphic to a subgroup of index $d$ in $\mathbb{Z} \wr \mathbb{Z}$.
- **Embeddings for Corollary 1 (Cleary).** The group $\mathbb{Z} \wr \mathbb{Z}$ embeds in Thompson's group $F$ and in Baumslag's finitely presented metabelian group above.

## Sources

- M. Lohrey, B. Steinberg and G. Zetzsche, "Rational subsets and submonoids of wreath products", Information and Computation 243 (2015), 191–204, https://doi.org/10.1016/j.ic.2014.12.014; read in arXiv:1302.2455v1 (Theorem 3 in Section 4 and Theorems 4, 5 and 6 and Corollary 1 in Section 5, with the llncs class numbering theorems and corollaries separately, of arXiv:1302.2455v1).
