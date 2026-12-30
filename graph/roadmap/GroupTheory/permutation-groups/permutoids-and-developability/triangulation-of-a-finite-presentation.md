# Triangulation of a finite presentation

A finitely presented group is also presented by the elements of a large enough ball as generators and by the words of length three in them that represent the identity as relators.

Let $P = \langle A \mid R \rangle$ be a [finite presentation](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) of a group $G$, and let $m \ge 1$ be an integer with $2m > |r|$ for every relator $r \in R$, where $|r|$ is the length of $r$ as a word. Let $B \subseteq G$ consist of the elements of $G$ represented by words in $A^{\pm 1}$ of length at most $m$, and let $T$ be the set of products $b_1 b_2 b_3$ of three letters $b_1, b_2, b_3 \in B \cup B^{-1}$ in the [free group](../../free-groups/free-group.md) $F(B)$ on the set $B$, not necessarily reduced, whose value in $G$ is the identity. Let $G_T$ be the [group given by the generators](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md) $B$ and the relators $T$.

**Lemma.** The map sending each $a \in A$ to the element of $B$ it represents induces an isomorphism from $G$ onto $G_T$.

## Depends on

- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Free group](../../free-groups/free-group.md)
- [Group given by generators and relations](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md)

## Proof depends on

Dependencies not recorded.

## Expansion

The source states this triangulation procedure as well known and gives no proof (Lemma 3.5, p. 4). A good expansion proves it as a page, or links a source that does.

## Sources

- M. R. Bridson and H. Wilton, "Undecidability and the developability of permutoids and rigid pseudogroups" (with an appendix by B. Steinberg), *Forum of Mathematics, Sigma* 5 (2017), article e10, doi:[10.1017/fms.2017.6](https://doi.org/10.1017/fms.2017.6) (not read; unverified); read in arXiv:1405.4368v2 ([arXiv](https://arxiv.org/abs/1405.4368v2)), whose numbering is used: Lemma 3.5 (p. 4), stated there as well known. The page reads the source's words of length three as products of three letters that need not be reduced, the relations $b_1 b_2 = b_3$ that the source's proof of Proposition 3.6 uses (p. 5).
