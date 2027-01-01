# Adding relators gives a quotient map of Cameron permutoids

If a finite presentation is enlarged by further relators on the same generators, the natural epimorphism between the presented groups induces a quotient map between their Cameron permutoids of any radius.

Let $P = \langle A \mid R \rangle$ and $P' = \langle A \mid R' \rangle$ be [finite presentations](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) on the same finite set $A$ with $R \subseteq R'$, presenting groups $G$ and $G'$, and let $\pi\colon G \to G'$ be the epimorphism that is the identity on $A$. Fix an integer $\rho \ge 1$, and let $B_\rho(P) = (\Pi_\rho; B_{2\rho})$ and $B_\rho(P') = (\Pi'_\rho; B'_{2\rho})$ be the [Cameron permutoids](cameron-permutoid.md) of $P$ and $P'$, with $p_b \in \Pi_\rho$ for $b \in B_\rho$ and $p'_c \in \Pi'_\rho$ for $c \in B'_\rho$.

**Lemma.** The maps $\Phi\colon B_{2\rho} \to B'_{2\rho}$, the restriction of $\pi$, and $\phi\colon \Pi_\rho \to \Pi'_\rho$, $\phi(p_b) = p'_{\pi(b)}$, form a [quotient map](permutoid.md) of permutoids $B_\rho(P) \to B_\rho(P')$.

## Depends on

- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Cameron permutoids](cameron-permutoid.md)
- [Permutoids and their developments](permutoid.md)

## Proof depends on

Dependencies not recorded.

## Expansion

The source states this lemma without proof, as obvious from the way the definitions are set up (Lemma 3.4, p. 4). A good expansion proves it as a page.

## Sources

- M. R. Bridson and H. Wilton, "Undecidability and the developability of permutoids and rigid pseudogroups" (with an appendix by B. Steinberg), *Forum of Mathematics, Sigma* 5 (2017), article e10, doi:[10.1017/fms.2017.6](https://doi.org/10.1017/fms.2017.6) (not read; unverified); read in arXiv:1405.4368v2 ([arXiv](https://arxiv.org/abs/1405.4368v2)), whose numbering is used: Lemma 3.4 (p. 4), which the source states without proof, as obvious from the definitions.
