# Polynomial-time conjugacy decision in the first Grigorchuk group

There is an algorithm that takes two words $u,v$ over the standard generators $a,b,c,d$ of the first Grigorchuk group $\Gamma$ and decides, in $O(n^8)$ time, whether their values are conjugate in $\Gamma$. Here $n=\max\{|u|,|v|\}$ counts letters in the longer input word. The decision is whether some $x\in\Gamma$ satisfies $x^{-1}\bar u x=\bar v$, where the bars denote the values of the input words.

Source: Lysenok, Myasnikov and Ushakov, *The Conjugacy Problem in the Grigorchuk Group is polynomial time decidable*, [arXiv:0808.2502v1](https://arxiv.org/pdf/0808.2502v1), §4, Theorem 4.6 and its proof (the time bound in terms of the longer word).

## Depends on

- [Standard generators of the first Grigorchuk group](../amenability-and-growth-of-branch-groups/grigorchuk-growth/grig-gen.md)
- [Value of a word in the generators](../finite-state-automorphisms-of-rooted-trees/algorithmic-questions/word-value.md)
- [Solvable conjugacy problem for a quotient of a free group](../../../../GroupTheory/presentations-and-decision-problems/decision-problems-in-free-abelianized-extensions/conjugacy-problem-solvable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A first-level obstruction to conjugacy in the first Grigorchuk group](first-level-conjugacy-obstruction.md)
