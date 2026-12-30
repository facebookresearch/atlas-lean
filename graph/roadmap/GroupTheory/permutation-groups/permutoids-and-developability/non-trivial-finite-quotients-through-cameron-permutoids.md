# A finitely presented group has a non-trivial finite quotient exactly when a non-trivial quotient of its Cameron permutoid is developable

For a finite presentation and a radius more than half the length of every relator, the presented group has a non-trivial finite quotient exactly when some non-trivial quotient permutoid of the Cameron permutoid is developable.

Let $P = \langle A \mid R \rangle$ be a [finite presentation](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) of a group $G$, and let $\rho \ge 1$ be an integer with $2\rho > |r|$ for every relator $r \in R$, where $|r|$ is the length of $r$ as a word. Let $B_\rho(P)$ be the [Cameron permutoid](cameron-permutoid.md) of $P$ and $\rho$.

**Lemma.** The Cameron permutoid $B_\rho(P)$ has a non-trivial [quotient permutoid](permutoid.md) that is [developable](permutoid.md) exactly when the group $G$ has a non-trivial finite quotient.

## Remarks

The source's claims beyond the statement above. The Cameron permutoid $B_\rho(P)$ itself need not be developable even when $G$ has non-trivial finite quotients, since there may be no finite quotient of $G$ into which $B_\rho(P)$ injects, for instance for a non-cyclic group with only cyclic finite quotients, like a one-relator example of Baumslag (Remark 4.4, p. 6).

## Depends on

- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Cameron permutoids](cameron-permutoid.md)
- [Permutoids and their developments](permutoid.md)

## Proof depends on

- [The universal group of a developable permutoid has a non-trivial finite quotient](developable-permutoids-have-universal-groups-with-finite-quotients.md), for a developable non-trivial quotient permutoid
- [A morphism of permutoids induces a homomorphism of universal groups](morphisms-induce-homomorphisms-of-universal-groups.md), for the surjection onto the universal group of a quotient permutoid
- [The universal group of a Cameron permutoid is the presented group](universal-group-of-a-cameron-permutoid.md), for identifying the universal group of $B_\rho(P)$ with $G$
- [First isomorphism theorem for groups](../../group-basics/first-isomorphism-groups.md), for passing between surjections onto finite groups and finite quotients
- [Schreier's lemma: finite-index subgroups of finitely generated groups are finitely generated](../../free-groups/free-groups-and-actions-on-trees/schreier-lemma.md), for presenting a finite quotient of $G$ on the generators $A$ by finitely many relators that include $R$
- [Adding relators gives a quotient map of Cameron permutoids](quotients-of-cameron-permutoids-from-added-relators.md), for the Cameron permutoid of that quotient as a quotient permutoid of $B_\rho(P)$
- [Cameron permutoids of finite groups are developable](cameron-permutoids-of-finite-groups-are-developable.md), for the developability of that quotient permutoid

## Sources

- M. R. Bridson and H. Wilton, "Undecidability and the developability of permutoids and rigid pseudogroups" (with an appendix by B. Steinberg), *Forum of Mathematics, Sigma* 5 (2017), article e10, doi:[10.1017/fms.2017.6](https://doi.org/10.1017/fms.2017.6) (not read; unverified); read in arXiv:1405.4368v2 ([arXiv](https://arxiv.org/abs/1405.4368v2)), whose numbering is used: the equivalence proved within the proof of Proposition 4.3 (p. 6), restated as the equivalence of conditions (1) and (2) of Proposition 5.4 (p. 8); Remark 4.4 (p. 6), which credits to Cameron the observation that $G$ has a non-trivial finite quotient when $B_\rho(P)$ is developable, stated there without the word non-trivial for $B_\rho(P)$ that Lemma 2.4(3) includes. Proposition 5.4 states condition (2) for some quotient permutoid, without the word non-trivial that the proof of Proposition 4.3 uses. The proof of Proposition 4.3 takes $\rho \ge \frac{1}{2} \max_{r \in R} |r|$, while Propositions 3.6 and 5.4 take $\rho > \frac{1}{2} \max_{r \in R} |r|$; the page follows the latter.
- G. Baumslag, "A non-cyclic one-relator group all of whose finite quotients are cyclic", *Journal of the Australian Mathematical Society* 10 (1969), 497–498, for the example, as cited in the paper above (not read; unverified).
