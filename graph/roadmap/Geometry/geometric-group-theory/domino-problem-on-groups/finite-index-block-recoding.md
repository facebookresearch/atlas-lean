# Block recoding over a finite-index subgroup preserves the Medvedev degree

Let $H\leq G$ have finite index, and fix nonempty finite generating sets for $G$ and $H$. Choose a finite set $T\subseteq G$ meeting each right coset $Hg$ in exactly one element. For a finite nonempty alphabet $A$ define the block map $B\colon A^G\to (A^T)^H$ by

$$
B(x)(h)(t)=x(ht)\qquad(h\in H,\ t\in T).
$$

If $X\subseteq A^G$ is a nonempty subshift of finite type, then $B(X)$ is a nonempty subshift of finite type on $H$ over the alphabet $A^T$. The equality $m(B(X))=m(X)$ holds in the sense that the pullbacks of $X$ and $B(X)$ to the respective free groups are Medvedev reducible to one another.

## Depends on

- [Finitely generated group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Index of a subgroup](../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)
- [Subshifts of finite type on a finitely generated group](../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/subshifts-of-finite-type-on-groups.md)
- [Medvedev degrees of mass problems](medvedev-reducibility.md)
- [Medvedev spectrum of finite-type subshifts](sft-medvedev-spectrum.md)

## Proof depends on

- [Schreier decomposition of a product](../../../GroupTheory/extensions-and-cohomology/complements-and-transversals-of-subgroups/schreier-factor-mul-schreier-rep.md)
- [Computable translation of words](../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/exists-computable-word-translation.md)
- [Primitive recursiveness of free-group word reduction](../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/primrec-free-group-reduce.md)

## Sources

- S. Barbieri and N. Carrasco-Vargas, *Medvedev degrees of subshifts on groups*, Theoretical Computer Science 1086 (2026), 116251, arXiv:2406.12777v2 numbering, §§4.1–4.2, Definition 4.2, Lemmas 4.3 and 4.6 and Proposition 4.7, pp. 8–9 (SFT case).
