# Developability of finite rigid pseudogroups is undecidable

No algorithm decides whether a finite rigid pseudogroup embeds in the pseudogroup of a free action of some finite group on a finite set.

Let $X$ be a finite set. A *pseudogroup* on $X$ is a set $H$ of bijections $h\colon U \to V$ between subsets $U, V$ of $X$, the empty map between empty subsets included, such that: for all $h\colon U \to V$ and $h'\colon U' \to V'$ in $H$, the inverse $h^{-1}$ and the composite $h'h\colon h^{-1}(V \cap U') \to h'(V \cap U')$ belong to $H$; the restriction of each $h \in H$ to any subset of its domain belongs to $H$; and the identity map of $X$ belongs to $H$. It is *rigid* if $f \cup g \in H$ whenever $f, g \in H$ and $f(x) = g(x)$ for some $x \in X$. A [group action](../group-actions/group-action.md) $\Gamma \times Y \to Y$ is *free* if no element of $\Gamma$ other than the identity fixes a point of $Y$. A pseudogroup $H$ on $X$ has a *finite development* if there are a finite set $Y$ containing $X$ and a free action on $Y$ of some finite group $\Gamma$ such that every element of $H$ agrees, on its domain, with the action of some element of $\Gamma$.

**Theorem (Bridson–Wilton).** There is no algorithm that, given a finite set $X$ and a rigid pseudogroup $H$ on $X$, decides whether $H$ has a finite development.

Here $X = \{1, \dots, n\}$, and $H$ is given as the finite list of its elements, each written as its list of pairs $(x, h(x))$ for $x$ in its domain; no multi-stack machine decides, on such codes, whether the coded pseudogroup has a finite development.

## Depends on

- [Group](../../group-basics/group.md)
- [Action of a monoid or a group on a set](../group-actions/group-action.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A finitely presented group has a non-trivial finite quotient exactly when a non-trivial quotient of its Cameron permutoid is developable](non-trivial-finite-quotients-through-cameron-permutoids.md), for conditions (1) and (2) of Proposition 5.4
- [Having a proper finite-index subgroup is undecidable for finitely presented groups](../../profinite-and-topological-groups/triviality-problem-for-profinite-completions/proper-finite-index-subgroup-undecidable.md), for its case of biautomatic groups

## Expansion

A good expansion adds a page for the remaining equivalences of Proposition 5.4 (p. 8), stated for non-trivial quotient permutoids: conditions (3) and (4), on rigid finite developments and on rigid developable associated pseudogroups; a page stating that the word problem is uniformly solvable for finite presentations of biautomatic groups (Section 4, p. 5, citing Epstein et al., pp. 32 and 112); and a page for the algorithm that, given a finite presentation $P$ from a class of finite presentations with a uniformly [solvable word problem](../../presentations-and-decision-problems/word-problem-for-groups/word-problem-solvable.md) and an integer $\rho \ge 1$, computes the [Cameron permutoid](cameron-permutoid.md) $B_\rho(P)$ and lists its non-trivial quotient permutoids up to isomorphism, passes to their associated pseudogroups and keeps the rigid ones (Remark 3.3, p. 4; proof of Proposition 4.3, p. 6; Section 5, pp. 6 and 8).

## Sources

- M. R. Bridson and H. Wilton, "Undecidability and the developability of permutoids and rigid pseudogroups" (with an appendix by B. Steinberg), *Forum of Mathematics, Sigma* 5 (2017), article e10, doi:[10.1017/fms.2017.6](https://doi.org/10.1017/fms.2017.6) (not read; unverified); read in arXiv:1405.4368v2 ([arXiv](https://arxiv.org/abs/1405.4368v2)), whose numbering is used: Section 5 (pp. 6–7) for pseudogroups on finite sets, rigidity and developability; Theorem 5.2 (p. 7), with its proof (p. 8) through Lemma 5.3 (p. 7) and Proposition 5.4 (p. 8). The page follows the appendix's reading of pseudogroups on finite sets, as sets of partial bijections closed under composition, inverses and restriction, without the union condition of the general definition on p. 6 (pp. 6, 7, 9).
- D. B. A. Epstein, J. W. Cannon, D. F. Holt, S. V. F. Levy, M. S. Paterson and W. P. Thurston, *Word Processing in Groups*, Jones and Bartlett, 1992, pp. 32 and 112, for solving the word problem uniformly, as cited in the paper above (not read; unverified).
