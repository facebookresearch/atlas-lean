# Cameron permutoids and their quotients can be computed when the word problem is uniformly solvable

For finite presentations from a class whose word problem one algorithm solves, another algorithm computes the Cameron permutoid of any radius and lists its non-trivial quotient permutoids up to isomorphism.

Fix a collection $\mathcal{C}$ of [finite presentations](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) $\langle A \mid R \rangle$ with a uniformly [solvable word problem](../../presentations-and-decision-problems/word-problem-for-groups/word-problem-solvable.md): some algorithm decides, given $P = \langle A \mid R \rangle$ in $\mathcal{C}$ and a word $w$ in $A^{\pm 1}$, whether $w$ represents the identity of the group presented by $P$. A finite presentation $\langle A \mid R \rangle$ is given with $A = \{a_1, \dots, a_k\}$ and $R$ as a finite list of words, a word being a finite list of pairs $(i, \varepsilon)$ with $1 \le i \le k$ and $\varepsilon \in \{1, -1\}$, standing for $a_i^{\varepsilon}$. A finite [permutoid](permutoid.md) $(\Pi; X)$ is coded with $X = \{1, \dots, n\}$ for some $n \ge 1$ and $\Pi$ as a finite list of its elements, each written as its list of pairs $(x, p(x))$ for $x \in \mathrm{dom}(p)$. Algorithms are [multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

**Lemma.** There is an algorithm that, given $P$ in $\mathcal{C}$ and an integer $\rho \ge 1$, outputs a code of the [Cameron permutoid](cameron-permutoid.md) $B_\rho(P)$ and a finite list of codes of non-trivial [quotient permutoids](permutoid.md) of $B_\rho(P)$, pairwise non-isomorphic, such that every non-trivial quotient permutoid of $B_\rho(P)$ is isomorphic to one of them.

## Depends on

- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Solvable word problem](../../presentations-and-decision-problems/word-problem-for-groups/word-problem-solvable.md)
- [Permutoids and their developments](permutoid.md)
- [Cameron permutoids](cameron-permutoid.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Searching a computable list with a computable test is computable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/computable-list-any.md), for running through the finitely many candidate quotients

## Expansion

A good expansion adds a page for building $B_\rho(P)$ from an algorithm that solves the word problem uniformly (Remark 3.3, p. 4), and a page for listing the non-trivial quotient permutoids of a finite permutoid up to isomorphism, a step derived here.

## Sources

- M. R. Bridson and H. Wilton, "Undecidability and the developability of permutoids and rigid pseudogroups" (with an appendix by B. Steinberg), *Forum of Mathematics, Sigma* 5 (2017), article e10, doi:[10.1017/fms.2017.6](https://doi.org/10.1017/fms.2017.6) (not read; unverified); read in arXiv:1405.4368v2 ([arXiv](https://arxiv.org/abs/1405.4368v2)), whose numbering is used: Remark 3.3 (p. 4) supplies the construction of $B_\rho(P)$ when one algorithm solves the word problem for every presentation in the class; the listing of its non-trivial quotient permutoids up to isomorphism, which the proof of Proposition 4.3 (p. 6) uses without argument, is derived here.
