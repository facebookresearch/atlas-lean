# Nontrivial properties of limit sets of binary cellular automata are undecidable

For one-dimensional cellular automata on two states, every property of the limit set that holds for some but not all nonsurjective automata is undecidable.

Let $F : \{0, 1\}^{\mathbb{Z}} \to \{0, 1\}^{\mathbb{Z}}$ be a one-dimensional [cellular automaton](../cellular-automata-on-z-d.md) on two states. Its *limit set* is $\Omega_F = \bigcap_{j \ge 0} F^j(\{0, 1\}^{\mathbb{Z}})$, the set of configurations that lie in $F^j(\{0, 1\}^{\mathbb{Z}})$ for every $j$; $F$ is surjective exactly when $\Omega_F = \{0, 1\}^{\mathbb{Z}}$. A *property of limit sets* is a set $\mathcal{P}$ of subsets of $\{0, 1\}^{\mathbb{Z}}$, and $F$ satisfies it when $\Omega_F \in \mathcal{P}$.

**Theorem.** Let $\mathcal{P}$ be a property of limit sets such that some nonsurjective cellular automaton on $\{0, 1\}$ has its limit set in $\mathcal P$ and some other nonsurjective cellular automaton on $\{0, 1\}$ does not. Then it is [undecidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), given a cellular automaton $F$ on $\{0, 1\}$ by its radius $r$ and its local rule $f : \{0, 1\}^{2r+1} \to \{0, 1\}$, that is, with neighborhood $(-r, \dots, r)$, whether $\Omega_F \in \mathcal{P}$.

## Expansion

A good expansion adds pages for two missing direct prerequisites of the proof. The first, from a settling source, is the undecidability of nilpotency for one-dimensional cellular automata that have a spreading state, the problem that the proof reduces (Theorem 2.2, p. 4), which the source derives from Kari's proof of the [undecidability of nilpotency](../nilpotency-of-cellular-automata-is-undecidable.md). The second, an own result from the source's proof of Lemma 4.1 (p. 8), is a version of that lemma giving two nonsurjective binary automata with a common quiescent state, which the construction requires.

## Depends on

- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two binary automata with a common quiescent state separate a nontrivial property of limit sets](two-binary-automata-separate-a-nontrivial-property-of-limit-sets.md): the two automata $G_0$ and $G_1$ for the property.
- [A binary construction keeps the limit sets of two automata when a spreading automaton is nilpotent and makes them equal otherwise](binary-construction-separating-limit-sets-by-nilpotency.md): the automata $F_0$ and $F_1$ computed from a nilpotency instance.
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md): nilpotency would reduce to the predicate $\Omega_{F_0} \in \mathcal P \wedge \Omega_{F_1} \notin \mathcal P$ on the computed pairs, and each of its two parts to membership in $\mathcal P$.
- [Decidability by multi-stack machines is closed under complement](../../../computability/decidable-and-recognizable-predicates/not.md) and [decidable predicates are closed under conjunction](../../../computability/decidable-and-recognizable-predicates/and-3.md): that predicate would be decidable.

## Remarks

The source's claims beyond the statement above. Guillon and Richard combine the theorem with the decidability of surjectivity, which they attribute to Amoroso and Patt, and note that it carries over to any fixed alphabet with at least two letters, which they state without proof (Section 4, p. 9). They present their result as refining the Rice theorem that Kari proved for automata with arbitrary state sets (abstract and introduction, pp. 1–2). As a consequence they obtain the corresponding statement for projections of two-dimensional subshifts of finite type (Corollary 5.1, p. 10).

## Sources

- P. Guillon and G. Richard, *Revisiting the Rice theorem of cellular automata*, STACS 2010, LIPIcs 5, pp. 441–452, [doi:10.4230/LIPIcs.STACS.2010.2474](https://doi.org/10.4230/LIPIcs.STACS.2010.2474) (not read; unverified); read in [arXiv:1001.0253v4](https://arxiv.org/abs/1001.0253v4), whose numbering and pages are used: Theorem 4.3 with its proof and the paragraph after it (p. 9); Definition 1.3 and the remark after it (p. 3); Theorem 2.2 (p. 4); the abstract and introduction (pp. 1–2); Corollary 5.1 (p. 10).
