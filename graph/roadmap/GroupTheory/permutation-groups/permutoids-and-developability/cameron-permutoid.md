# Cameron permutoids

For a group with a generating set and a positive integer $\rho$, the Cameron permutoid consists of the left multiplications by the non-identity elements of the ball of radius $\rho$, each restricted to that ball, together with the identity map of the ball of radius $2\rho$, all viewed as partial permutations of the ball of radius $2\rho$.

Let $G$ be a [group](../../group-basics/group.md) with a generating set $A$, and for an integer $r \ge 0$ let $B_r \subseteq G$ consist of the elements of $G$ that are products of at most $r$ elements of $A \cup A^{-1}$. Fix an integer $\rho \ge 1$. Let $p_1$ be the identity map of $B_{2\rho}$ and, for $b \in B_\rho$ with $b \ne 1$, let $p_b\colon B_\rho \to B_{2\rho}$ be the map $x \mapsto bx$. Each $p_b$ is a partial permutation of $B_{2\rho}$, and with $\Pi_\rho = \{p_b : b \in B_\rho\}$ the pair $(\Pi_\rho; B_{2\rho})$ is a [permutoid](permutoid.md), which is finite when $A$ is finite. It is called the *Cameron permutoid* of $(G, A)$ and $\rho$. For a [finite presentation](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) $P = \langle A \mid R \rangle$ of a group $G$, the Cameron permutoid of $(G, A)$ and $\rho$ is written $B_\rho(P)$.

## Depends on

- [Group](../../group-basics/group.md)
- [Permutoids and their developments](permutoid.md)
- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)

## Proof depends on

None.

## Sources

- M. R. Bridson and H. Wilton, "Undecidability and the developability of permutoids and rigid pseudogroups" (with an appendix by B. Steinberg), *Forum of Mathematics, Sigma* 5 (2017), article e10, doi:[10.1017/fms.2017.6](https://doi.org/10.1017/fms.2017.6) (not read; unverified); read in arXiv:1405.4368v2 ([arXiv](https://arxiv.org/abs/1405.4368v2)), whose numbering is used: Section 3 (pp. 3–4) for the construction, and Lemma 3.1 and Definition 3.2 (p. 4). The source names these permutoids after Peter Cameron, who considered them in a 2004 note (p. 4, footnote 1).
- P. J. Cameron, *Extending partial permutations*, note, 2004, as cited in the paper above (not read; unverified).
