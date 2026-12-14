# Non-amenability of Monod's piecewise projective groups H(A)

For every subring $A \le \mathbb{R}$ with $A \neq \mathbb{Z}$, Monod's group $H(A)$ admits no left-invariant mean and contains finitely generated torsion-free non-amenable subgroups without non-abelian free subgroups.

**Theorem (Monod, 2013).** Let $A \le \mathbb{R}$ be any subring with $A \neq \mathbb{Z}$. Then Monod's group $H(A)$ admits no left-invariant mean (is non-amenable). Consequently, $H(A)$ contains finitely generated subgroups that admit no left-invariant mean, are torsion-free (in fact bi-orderable), and contain no subgroup isomorphic to $F_2$.

## Depends on

- [Monod's groups of piecewise projective homeomorphisms](monod-piecewise-projective-homeomorphism-groups.md)
- [Left-invariant mean on a group](../left-invariant-mean.md)
- [Free group](../../../../GroupTheory/free-groups/free-group.md)
- [Finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Orderable groups](../../../../GroupTheory/orderable-groups/README.md)

## Proof depends on

- [Monod's groups of piecewise projective homeomorphisms](monod-piecewise-projective-homeomorphism-groups.md)
- [Non-amenability of H(A) for A different from the integers](monod-groups-are-non-amenable.md)
- [Finitely generated non-amenable subgroups of Monod's groups](finitely-generated-non-amenable-monod-subgroups.md)
- [Bi-orderability of Monod's group H](bi-orderability-of-monod-groups.md)
- [Orbit comparison for Monod's piecewise projective groups](monod-projective-orbit-comparison.md)
- [Countable dense subrings in Monod's non-amenability argument](countable-dense-subring-of-a-real-subring.md)
- [Density of countable projective subgroups](density-of-countable-projective-subgroups.md)
- [Monod's groups as a bundle](monod-groups.md)
- [The ambient group of Monod's groups](ambient-h.md)
- [The real projective line](real-projective-line.md)
- [The point at infinity of the real projective line](infinity.md)
- [Projective action of SL₂(A) on the real projective line](projective-map.md)
- [Hyperbolic fixed points of PSL₂(A) on the real projective line](hyperbolic-fixed-points.md)
- [Monod's piecewise projective groups contain no non-abelian free subgroup](monod-piecewise-projective-groups-have-no-free-subgroups.md)
- [Subgroups of groups with a left-invariant mean admit one](../invariant-means/invariant-means-pass-to-subgroups.md)
- [Zimmer-amenable G-space](../../../../GroupTheory/extensions-and-cohomology/continuous-bounded-cohomology/zimmer-amenable-g-space.md)
- Torsion-freeness of bi-orderable groups, needed for the torsion-free clause of the statement.

## Expansion

Split out: (1) orbit equivalence coincidence $\mathrm{PSL}_2(A) \cdot p \subseteq \{\infty\} \cup H(A) \cdot p$ for every $p \in \mathbb{P}^1(\mathbb{R}) \setminus \{\infty\}$ via hyperbolic cut-and-paste (Monod Proposition 9); (2) density of $\mathrm{PSL}_2(A)$ in $\mathrm{PSL}_2(\mathbb{R})$ when $A \neq \mathbb{Z}$ and non-amenability of the induced countable orbit equivalence relation on $\mathbb{P}^1(\mathbb{R})$ with Lebesgue measure (Carrière–Ghys; Zimmer's theorem that countable amenable group actions generate amenable Borel equivalence relations), proving Theorem 1; (3) passage to a finitely generated non-amenable subgroup of $H(A)$ via countable directed unions (Monod Corollary 3); and (4) bi-orderability (hence torsion-freeness) of $H$ via germs on $\mathbb{R}$ (Monod Proposition 6).
The orbit comparison is recorded in Proposition 9, with its hyperbolic cut-and-paste proof. The countable dense-subring reduction and the density of the resulting projective subgroup are recorded separately. The Proof of Theorem 1 also uses $H(A') \le H(A)$ for $A' \le A$ and countability of $H(A')$ when $A'$ is countable; open: stated results for these steps.

The non-amenability proof requires Carrière–Ghys [22, Théorème 3]; preservation of Zimmer amenability under extensions, cited as Zimmer [2.4] or Adams–Elliott–Giordano [Corollary C]; the equivalence between amenability of an almost-everywhere free countable-group action and its orbit relation, with Zimmer [20, 4.3] and Adams–Elliott–Giordano [Theorem A] cited; and the result that a measurable action of a countable amenable group generates an amenable orbit relation, cited as Schmidt [1.6(1)]. Open: a page for each of these cited results. The almost-everywhere freeness step uses the at-most-two-fixed-points property of a non-trivial projective transformation. Removing $\infty$ uses its being a null point; the source also cites Kechris–Miller [9.3] for preservation of amenability under restriction. These steps remain required.

Corollary 3 records the finitely generated subgroup conclusion. Its proof requires closure of amenability under directed unions of amenable groups. The directed union is over all finitely generated subgroups of $H(A)$; the corollary does not impose countability on $A$.

Proposition 6 records bi-orderability of $H = H(\mathbb{R})$ and all its subgroups. Needed for the torsion-free clause of this statement: a stated result that bi-orderable groups are torsion-free.

## Sources

- Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad. Sci. USA 110 (2013), no. 12, 4524–4527, [DOI 10.1073/pnas.1218426110](https://doi.org/10.1073/pnas.1218426110); [arXiv:1209.5229v2](https://arxiv.org/abs/1209.5229v2), Theorem 1, Corollary 3, Proposition 6, and Proposition 9.
