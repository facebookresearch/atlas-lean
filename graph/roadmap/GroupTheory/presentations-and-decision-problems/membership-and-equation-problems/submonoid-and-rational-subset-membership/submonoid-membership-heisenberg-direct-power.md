# Some direct power of the Heisenberg group has a submonoid with undecidable membership

For all sufficiently large $n$, the direct power $\mathbb{H}^n$ of the integer Heisenberg group contains a fixed finitely generated submonoid with undecidable membership problem; so do free nilpotent groups of class at least 2 and large rank.

Let $\mathbb{H}$ be the integer Heisenberg group, the group of upper unitriangular $3 \times 3$ integer matrices, equivalently the free nilpotent group of class $2$ and rank $2$, and let $\mathbb{H}^n$ be the direct product of $n$ copies of $\mathbb{H}$. For a finitely generated submonoid $M$ of a finitely generated group $G$, the membership problem for $M$ asks, given an element $g \in G$ as a word in the generators, whether $g \in M$ (see [submonoid membership problem](submonoid-membership-problem.md)).

**Theorem (Roman'kov).**

1. For every sufficiently large $n \in \mathbb{N}$, the group $\mathbb{H}^n$ contains a finitely generated submonoid $M$ whose membership problem is undecidable (Theorem 5.2 of arXiv:2209.14786v1).
2. If a $k$-generated nilpotent group of class $c$ contains a finitely generated submonoid with undecidable membership problem, then so does the free nilpotent group $N_{k,c}$ of rank $k$ and class $c$ (Proposition 5.3 of arXiv:2209.14786v1). Hence for every $c \geq 2$ and every sufficiently large $k$, $N_{k,c}$ contains a finitely generated submonoid with undecidable membership problem.

This answers a question of Lohrey and Steinberg whether some finitely generated nilpotent group has undecidable submonoid membership, and a question of Colcombet, Ouaknine, Semukhin and Worrell for direct powers of $\mathbb{H}$. The submonoid is fixed; only the element varies.

## Depends on

- [Submonoid membership problem](submonoid-membership-problem.md)
- [Group](../../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Membership problem for a subset of a finitely generated group](membership-problem-for-a-subset.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [A Heisenberg power-product block encodes addition](../knapsack-and-exponential-equations/heisenberg-addition-power-product.md)
- [A Heisenberg power-product block encodes multiplication](../knapsack-and-exponential-equations/heisenberg-multiplication-power-product.md)

## Expansion

Use the Davis–Putnam–Robinson–Matiyasevich theorem to obtain a fixed integer polynomial $D$ for which deciding whether $D(x_1,\ldots,x_m)=\upsilon$ has an integer solution is undecidable as $\upsilon$ varies. The reduction in Lemma 2.1 and Section 2 replaces integer variables by differences of nonnegative variables, then introduces variables for sums and products. Copies of variables give disjoint arithmetic blocks, with equality equations identifying the copies and a separate equation prescribing the output. The treatment of the sign of $\upsilon$ must preserve a fixed generating set for the undecidable parameter family.

The linked addition and multiplication lemmas give the local blocks for Theorem 5.1. Section 4 still requires the assembly argument: combine the blocks, attach central components to the generators to enforce equality of repeated exponents, and prescribe the output in the final coordinate. Prove both that a solution supplies a word for $g(\upsilon)$ and that any word for $g(\upsilon)$ supplies a solution. Check that the ambient power and the submonoid are independent of the query parameter, that $g(\upsilon)$ is computable, and that adjoining identity coordinates gives the conclusion for all larger powers.

For Proposition 5.3, show that under the surjection $N_{k,c}\to G$ the full preimage of $M$ is generated as a monoid by lifts of its generators and by a finite set of kernel generators together with their inverses. The required finite generation of the kernel uses the fact that every subgroup of a finitely generated nilpotent group is finitely generated; Proposition 5.3 invokes that fact without proving it. Membership of a word in $M$ then reduces to membership of its lift in the preimage. Apply the same preimage argument to the surjections from free nilpotent groups of class at least $2$ and sufficiently large rank onto the selected Heisenberg power.

## Sources

- V. Roman'kov, "Undecidability of the submonoid membership problem for a sufficiently large finite direct power of the Heisenberg group", *Siberian Electronic Mathematical Reports* 20 (2023), no. 1, 293–305; read as arXiv:2209.14786v1, <https://arxiv.org/abs/2209.14786v1>: Theorems 5.1 and 5.2 and Proposition 5.3, with the numbering of that version.
