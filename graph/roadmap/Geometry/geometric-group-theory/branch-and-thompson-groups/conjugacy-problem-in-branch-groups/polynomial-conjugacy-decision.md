# Polynomial-time conjugacy decision in the first Grigorchuk group

Let $u,v$ be words over the standard generators $a,b,c,d$ of the first Grigorchuk group $\Gamma$, and let $n=\max\{|u|,|v|\}$ be the number of letters in the longer word. The decision-tree algorithm of Lysenok, Myasnikov and Ushakov determines in $O(n^8)$ elementary steps whether the values $\bar u,\bar v$ are conjugate in $\Gamma$: that is, whether $x^{-1}\bar u x=\bar v$ for some $x\in\Gamma$. The input words need not be reduced: the initial reduction takes linear time and does not increase their lengths.

Source: Lysenok, Myasnikov and Ushakov, *The Conjugacy Problem in the Grigorchuk Group is polynomial time decidable*, [arXiv:0808.2502v1](https://arxiv.org/pdf/0808.2502v1), §2.1, p. 4 (input reduction), and §4, Theorem 4.6 and its proof (elementary steps of the decision-tree algorithm).

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)
- [Standard generators of the first Grigorchuk group](../amenability-and-growth-of-branch-groups/grigorchuk-growth/grig-gen.md)
- [Value of a word in the generators](../finite-state-automorphisms-of-rooted-trees/algorithmic-questions/word-value.md)
- [Conjugation by a group element](../../../../GroupTheory/automorphisms/inner-automorphisms-and-characteristic-subgroups/conjugation-homomorphism-to-the-automorphism-group.md)
- [Solvable conjugacy problem for a quotient of a free group](../../../../GroupTheory/presentations-and-decision-problems/decision-problems-in-free-abelianized-extensions/conjugacy-problem-solvable.md)
- [Decidability of a predicate (qualitative, not a time bound)](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A first-level obstruction to conjugacy in the first Grigorchuk group](first-level-conjugacy-obstruction.md)
