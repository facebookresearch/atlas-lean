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

## Expansion

- Define a string tiling problem as two tile types, a bound $D \in \mathbb N$ and a set of tiling rules, each forbidding a given tile type at horizontal distance $d \le D$ to the right of, or directly above, a given tile type, and a solution of it as a map from $\mathbb N^2$ to the two tile types that breaks no rule (Braunfeld, 2021, Section 2.1).
- Prove that it is undecidable whether a string tiling problem has a solution (used without proof in Braunfeld, 2021, Section 2.1, citing G. Cherlin, *Forbidden substructures and combinatorial dichotomies: WQO and universality*, 2011, Lemma 7.6).
- Prove that from every string tiling problem $\mathcal T$ one can compute a finite set $\mathcal F_{\mathcal T}$ of 3-dimensional permutations such that, if $\mathcal T$ has a solution, any two members of the class $\mathcal Q_{\mathcal T}$ of 3-dimensional permutations with no substructure in $\mathcal F_{\mathcal T}$ have a joint embedding in $\mathcal Q_{\mathcal T}$ whose two images are disjoint (Braunfeld, 2021, Sections 4 and 6.2, proof of Lemma 6.4).
- Prove that if that class $\mathcal Q_{\mathcal T}$ has the joint embedding property, then $\mathcal T$ has a solution (Braunfeld, 2021, Lemma 6.5).
- Prove that for $n \ge 3$ and a finitely constrained 3-dimensional permutation class $\mathcal C$, the class $L(\mathcal C)$ of $n$-dimensional permutations whose reduct to the first three orders lies in $\mathcal C$ is finitely constrained (stated without proof in Braunfeld, 2021, proof of Corollary 6.7).
- Prove that if $L(\mathcal C)$ has the joint embedding property, then so does $\mathcal C$ (Braunfeld, 2021, proof of Corollary 6.7).
- Prove that if any two members of $\mathcal C$ have a joint embedding in $\mathcal C$ with disjoint images, then $L(\mathcal C)$ has the joint embedding property (not covered in Braunfeld, 2021, proof of Corollary 6.7).

## Sources

- S. Braunfeld, "The undecidability of joint embedding for 3-dimensional permutation classes", *Discrete Mathematics & Theoretical Computer Science* 22(2), Permutation Patterns 2019, 2021, paper 6165, doi:10.46298/dmtcs.6165; read as arXiv:2002.11494v4, <https://arxiv.org/abs/2002.11494v4>: Theorem 1.3 (statement), Theorem 6.6 and Corollary 6.7 of arXiv:2002.11494v4 with their proofs, and Section 2 (string tiling problems).
