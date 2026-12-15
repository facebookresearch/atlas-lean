# Joint embedding for 3-dimensional permutation classes is undecidable

No algorithm decides, given finitely many forbidden 3-dimensional permutations, whether the class of 3-dimensional permutations avoiding them has the joint embedding property; the same holds in every dimension $n \geq 3$. For ordinary permutations ($n = 2$) the question, Ruškuc's atomicity problem, is left open by the source.

**Definition.** An *$n$-dimensional permutation* is a finite structure $(A, <_1, \dots, <_n)$ with $n$ linear orders on the same set $A$; ordinary permutations are the case $n = 2$, and embeddings are injective maps preserving all $n$ orders. An *$n$-dimensional permutation class* is a class of finite $n$-dimensional permutations closed under isomorphism and substructures; it is *finitely constrained* if it consists of all structures that embed none of finitely many given forbidden $n$-dimensional permutations.

**Theorem (Braunfeld).** There is no algorithm that, given a finite set of forbidden 3-dimensional permutations, decides whether the corresponding 3-dimensional permutation class has the [joint embedding property](joint-embedding-property.md).

**Corollary.** For every $n \geq 3$, the joint embedding property is undecidable for $n$-dimensional permutation classes given by finitely many forbidden $n$-dimensional permutations.

For hereditary classes of permutations, the joint embedding property is the same as atomicity, not being a union of two proper subclasses.

## Depends on

- [Joint embedding property](joint-embedding-property.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [The Braunfeld class of a solvable string tiling problem has joint embedding](braunfeld-class-of-a-solvable-string-tiling-problem-has-joint-embedding.md)
- [Joint embedding in the Braunfeld class gives a solution of the string tiling problem](joint-embedding-in-braunfeld-class-gives-a-string-tiling.md)

## Expansion

- Define string tiling problems and their solutions (Braunfeld, Section 2.1).
- Define the 3-dimensional permutation class $\mathcal Q_{\mathcal T}$ of a string tiling problem $\mathcal T$ (Braunfeld, Section 6.2).
- Prove that it is undecidable whether a string tiling problem has a solution (used without proof in Braunfeld, Section 2.1, citing Cherlin, Lemma 7.6).
- Prove that $\mathcal Q_{\mathcal T}$ is finitely constrained, with forbidden 3-dimensional permutations computable from $\mathcal T$ (Braunfeld, Sections 4 and 6.2).
- Prove that if $\mathcal T$ has a solution, then any two members of $\mathcal Q_{\mathcal T}$ have a joint embedding in $\mathcal Q_{\mathcal T}$ whose two images are disjoint (Braunfeld, proof of Lemma 6.4).
- Prove that for $n \ge 3$ and a finitely constrained 3-dimensional permutation class $\mathcal C$, the class $L(\mathcal C)$ of $n$-dimensional permutations whose reduct to the first three orders lies in $\mathcal C$ is finitely constrained (stated without proof in Braunfeld, proof of Corollary 6.7).
- Prove that if $L(\mathcal C)$ has the joint embedding property, then so does $\mathcal C$ (Braunfeld, proof of Corollary 6.7).
- Prove that if any two members of $\mathcal C$ have a joint embedding in $\mathcal C$ with disjoint images, then $L(\mathcal C)$ has the joint embedding property (not covered in Braunfeld).

## Sources

- S. Braunfeld, "The undecidability of joint embedding for 3-dimensional permutation classes", *Discrete Mathematics & Theoretical Computer Science* 22(2), Permutation Patterns 2019, 2021, paper 6165, doi:10.46298/dmtcs.6165; read as arXiv:2002.11494v4, <https://arxiv.org/abs/2002.11494v4>: Theorem 1.3 (statement), Theorem 6.6 and Corollary 6.7 of arXiv:2002.11494v4 with their proofs, and Section 2 (string tiling problems).
