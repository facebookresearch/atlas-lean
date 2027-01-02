# The trivial-character multiplicity counts orbits

Let $\pi_X$ be the complex permutation character of a finite group $G$ acting on a finite set $X$. Write $1_G$ for the trivial character and $X/G$ for the set of orbits. The multiplicity of $1_G$ in $\pi_X$ is

$$
\langle\pi_X,1_G\rangle_G=|X/G|.
$$

## Depends on

- [A permutation character counts fixed points](permutation-character-counts-fixed-points.md)
- [Class inner product](../../../../RepresentationTheory/finite-group-representations/characters-of-representations/class-inner-product.md)
- [Character of the trivial representation](../../burnside-s-p-a-q-b-theorem/char-fun-triv.md)
- [Orbit of a point under a group action](../../../permutation-groups/group-actions/orbit.md)

## Proof depends on

- [The orbits of a group action partition the set acted on](../../../permutation-groups/group-actions/orbits-partition.md) — Chua, §7, p. 32.
- [Burnside's lemma: counting orbits by fixed points](../../../permutation-groups/finite-permutation-groups/burnside-s-lemma/burnside-lemma.md) — Cameron, §5, proof of Proposition 5.1(a), pp. 7–8.
- [Orbit–stabilizer formula: the length of an orbit is the index of a stabilizer](../../../permutation-groups/group-actions/orbit-stabilizer-formula.md) — Chua, §7, p. 33.

## Expansion

- Prove that $\langle \pi_X, 1_G \rangle_G = \frac{1}{|G|} \sum_{g \in G} \pi_X(g) = \frac{1}{|G|} \sum_{g \in G} |\operatorname{Fix}_g(X)|$ (Chua, 2016, Section 7, Definition (Permutation character), p. 32, and proof of the last lemma on p. 32, p. 33).
- Prove that for a finite group $G$ acting on a finite set $X$ with $N = |X/G|$ orbits, $\sum_{g \in G} |\operatorname{Fix}_g(X)| = N \cdot |G|$ ([Burnside's lemma: counting orbits by fixed points](../../../permutation-groups/finite-permutation-groups/burnside-s-lemma/burnside-lemma.md)).
- Prove that writing $X = X_1 \sqcup \dots \sqcup X_\ell$ as the disjoint union of its $G$-orbits splits the permutation character as $\pi_X = \pi_{X_1} + \dots + \pi_{X_\ell}$ (stated without proof in Chua, 2016, Section 7, p. 32).
- Prove by double counting $\{(g, x) \in G \times X : g \cdot x = x\}$ that $\sum_{g \in G} |\operatorname{Fix}_g(X)| = \sum_{x \in X} |G_x|$ (Chua, 2016, Section 7, p. 33).
- Prove that for any $x \in X$, the index $[G : G_x]$ of the stabilizer $G_x$ equals $|G \cdot x|$ ([Orbit–stabilizer formula: the length of an orbit is the index of a stabilizer](../../../permutation-groups/group-actions/orbit-stabilizer-formula.md)).

## Sources

- P. J. Cameron, [*Notes on permutation characters*](https://webspace.maths.qmul.ac.uk/p.j.cameron/permgps/pc.pdf), May 2001, p. 1, orbit identities in the second paragraph, before Lemma 0.1.
- P. J. Cameron, [*Notes on ordinary representation theory*](https://cameroncounts.wordpress.com/wp-content/uploads/2020/01/rep_thy.pdf), January 2020, §5, Proposition 5.1(a), p. 7.
- D. Chua, [*Part II — Representation Theory*](https://dec41.user.srcf.net/notes/II_L/representation_theory.pdf), Lent 2016, notes based on lectures by S. Martin, §7, last lemma on p. 32 and proof on pp. 32–33.
- For the orbit-counting identity in Cameron’s proof: [`MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Quotient.lean#L267 "MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group"), mathlib4 at the pinned revision.
