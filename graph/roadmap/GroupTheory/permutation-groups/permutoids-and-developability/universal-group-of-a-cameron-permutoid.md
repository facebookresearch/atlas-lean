# The universal group of a Cameron permutoid is the presented group

The universal group of the Cameron permutoid of a finite presentation maps onto the presented group, isomorphically once the radius exceeds half the length of every relator.

Let $P = \langle A \mid R \rangle$ be a [finite presentation](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) of a group $G$, let $\rho \ge 1$ be an integer, and let $B_\rho(P) = (\Pi_\rho; B_{2\rho})$ be its [Cameron permutoid](cameron-permutoid.md), with $p_b \in \Pi_\rho$ for $b \in B_\rho$.

**Lemma.** Sending each generator $p_b$ of the [universal group](universal-group-of-a-permutoid.md) $\Gamma(B_\rho(P))$ to $b$ defines a surjective homomorphism $\Gamma(B_\rho(P)) \to G$. If moreover $2\rho > |r|$ for every relator $r \in R$, where $|r|$ is the length of $r$ as a word, this homomorphism is an isomorphism.

## Depends on

- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Cameron permutoids](cameron-permutoid.md)
- [Universal group of a permutoid](universal-group-of-a-permutoid.md)

## Proof depends on

- [Homomorphisms out of a presented group (von Dyck's theorem)](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/universal-property-of-presented-groups.md), for defining the homomorphism on generators
- [Triangulation of a finite presentation](triangulation-of-a-finite-presentation.md), for the presentation of $G$ by the ball with relators of length three, with $m = \rho$

## Sources

- M. R. Bridson and H. Wilton, "Undecidability and the developability of permutoids and rigid pseudogroups" (with an appendix by B. Steinberg), *Forum of Mathematics, Sigma* 5 (2017), article e10, doi:[10.1017/fms.2017.6](https://doi.org/10.1017/fms.2017.6) (not read; unverified); read in arXiv:1405.4368v2 ([arXiv](https://arxiv.org/abs/1405.4368v2)), whose numbering is used: Proposition 3.6 (pp. 4–5), with its proof (p. 5).
