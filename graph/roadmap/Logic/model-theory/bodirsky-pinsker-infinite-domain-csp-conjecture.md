# The Bodirsky–Pinsker infinite-domain CSP dichotomy conjecture

Let $\mathcal{A}$ be a reduct of a countable finitely bounded homogeneous relational structure $\mathcal{B}$ over a finite relational signature. Does $\mathrm{CSP}(\mathcal{A})$ satisfy a P versus NP-complete complexity dichotomy governed by primitive-positive constructibility of $K_3$?

For a relational structure $\mathcal{A}$ over a finite relational signature $\tau$, the constraint satisfaction problem $\mathrm{CSP}(\mathcal{A})$ asks whether a given finite $\tau$-structure admits a homomorphism to $\mathcal{A}$. A relational structure $\mathcal{B}$ is *homogeneous* if every isomorphism between finite substructures of $\mathcal{B}$ extends to an automorphism of $\mathcal{B}$; it is *finitely bounded* if there is a finite set $\mathcal{N}$ of finite $\tau$-structures such that a finite $\tau$-structure embeds into $\mathcal{B}$ if and only if it embeds no member of $\mathcal{N}$. A *reduct* $\mathcal{A}$ of $\mathcal{B}$ is obtained by forgetting relations (equivalently, taking a first-order reduct whose relations are first-order definable in $\mathcal{B}$).

**Conjecture (Bodirsky and Pinsker).** Let $\mathcal{A}$ be a reduct of a countable finitely bounded homogeneous structure $\mathcal{B}$. Then exactly one of the following holds:

1. $\mathcal{A}$ pp-constructs $K_3$, and consequently $\mathrm{CSP}(\mathcal{A})$ is NP-complete; or
2. $\mathcal{A}$ does not pp-construct $K_3$, in which case its polymorphism clone $\mathrm{Pol}(\mathcal{A})$ satisfies the pseudo-Siggers identity and $\mathrm{CSP}(\mathcal{A})$ is solvable in polynomial time.

Here the pseudo-Siggers identity on $\mathrm{Pol}(\mathcal{A})$ asks for a $6$-ary polymorphism $s$ and unary polymorphisms $\alpha, \beta$ such that $\alpha(s(x, y, z, x, y, z)) = \beta(s(y, z, x, z, x, y))$ holds identically.

## Depends on


- [The complexity class P](../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The complexity class NP](../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Homogeneous relational structures](../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-08/homogeneous.md)
- [Finitely bounded relational structures](finitely-bounded-relational-structure.md)
- [The polymorphism clone of a relational structure](polymorphism-clone.md)

## Proof depends on

None.

## Expansion

The definitions of homogeneity, finite boundedness, and the polymorphism clone apply to the templates in the conjecture. The [model-complete core definition](omega-categorical-model-complete-core.md) gives the orbit-preservation condition in the $\omega$-categorical setting. The remaining foundational topics are a standalone treatment of $\omega$-categorical relational structures, Fraïssé limits, and pp-constructibility.

The algebraic step is the Barto–Pinsker implication from failure to pp-construct $K_3$ to satisfaction of the pseudo-Siggers identity, together with the converse on $\omega$-categorical model-complete cores. Separate special-case results are the classifications for temporal CSPs, Graph-SAT, CSPs of reducts of homogeneous graphs, and MMSNP. These restricted classifications do not settle the polynomial-time tractability implication for the full class of templates in the conjecture.

## What would settle it

Either a polynomial-time algorithm deciding $\mathrm{CSP}(\mathcal{A})$ for every reduct $\mathcal{A}$ of a countable finitely bounded homogeneous structure that does not pp-construct $K_3$, or a template $\mathcal{A}$ within this class that does not pp-construct $K_3$ yet has $\mathrm{CSP}(\mathcal{A})$ outside P (for instance NP-intermediate under $\mathrm{P} \ne \mathrm{NP}$, or NP-hard). Because Barto and Pinsker already proved that not pp-constructing $K_3$ yields the pseudo-Siggers identity, only the tractability implication remains open; confirming the dichotomy for a fixed template $\mathcal{B}$ or a restricted subclass does not settle the general conjecture.

## Status

The cited source states the conjecture as wide open in 2025. Pinsker, Rydval, Schöbi, and Spiess confirm that the hardness half and the pseudo-Siggers characterization are already known, review confirmed families (temporal CSPs, Graph-SAT, Poset-SAT, homogeneous graphs, MMSNP, Hypergraph-SAT), and prove structural reductions showing the conjecture is equivalent to its restriction to templates without algebraicity. This page does not certify the present status of the conjecture.

## Sources

- M. Pinsker, J. Rydval, M. Schöbi and C. Spiess, "Three Fundamental Questions in Modern Infinite-Domain Constraint Satisfaction", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, Schloss Dagstuhl, 2025, pp. 83:1–83:20, doi:10.4230/LIPIcs.MFCS.2025.83, full version arXiv:2502.06621: Abstract, Section 1.2 (definitions of homogeneity, finite boundedness, reducts, and Conjecture 4, the Bodirsky–Pinsker conjecture with its open tractability part), and Section 2.1 (confirmed subclasses and reduction to templates without algebraicity).
