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

None.

## Expansion

A good expansion adds pages for the universal group $\Gamma(\Pi; X)$ attached to a permutoid (Definition 2.3, p. 3) with Lemma 2.4(1) and (3) (p. 3); for the isomorphism between the universal group of $B_\rho(P)$ and $G$ for such $\rho$ (Proposition 3.6, pp. 4–5); for the quotient maps between Cameron permutoids that come from adding relators (Lemma 3.4, p. 4); and for the developability of $B_\rho(P)$ for every $\rho$ when $P$ presents a finite group (Corollary 3.8, p. 5).

## Sources

- M. R. Bridson and H. Wilton, "Undecidability and the developability of permutoids and rigid pseudogroups" (with an appendix by B. Steinberg), *Forum of Mathematics, Sigma* 5 (2017), article e10, doi:[10.1017/fms.2017.6](https://doi.org/10.1017/fms.2017.6) (not read; unverified); read in arXiv:1405.4368v2 ([arXiv](https://arxiv.org/abs/1405.4368v2)), whose numbering is used: the equivalence proved within the proof of Proposition 4.3 (p. 6), restated as the equivalence of conditions (1) and (2) of Proposition 5.4 (p. 8); Remark 4.4 (p. 6), which credits to Cameron the observation that $G$ has a non-trivial finite quotient when $B_\rho(P)$ is developable, stated there without the word non-trivial for $B_\rho(P)$ that Lemma 2.4(3) includes. Proposition 5.4 states condition (2) for some quotient permutoid, without the word non-trivial that the proof of Proposition 4.3 uses. The proof of Proposition 4.3 takes $\rho \ge \frac{1}{2} \max_{r \in R} |r|$, while Propositions 3.6 and 5.4 take $\rho > \frac{1}{2} \max_{r \in R} |r|$; the page follows the latter.
- G. Baumslag, "A non-cyclic one-relator group all of whose finite quotients are cyclic", *Journal of the Australian Mathematical Society* 10 (1969), 497–498, for the example, as cited in the paper above (not read; unverified).
