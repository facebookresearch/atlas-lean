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
- [The orbits of a group action partition the set acted on](../../../permutation-groups/group-actions/orbits-partition.md)
- [Multiplicity equals the dimension of the intertwining space](../../../../RepresentationTheory/finite-group-representations/schur-s-lemma-and-multiplicities/multiplicity-eq-finrank-intertwining-map.md)

## Proof depends on

- [Orbit sums form a basis of the invariant subspace](orbit-sums-basis-of-the-invariants.md)
- [The average of a character is the dimension of the invariants](../../induced-characters-and-frobenius-schur-indicator/average-of-a-character-is-the-dimension-of-the-invariants.md)

## Sources

- P. J. Cameron, [*Notes on permutation characters*](https://webspace.maths.qmul.ac.uk/p.j.cameron/permgps/pc.pdf), May 2001, p. 1, orbit identities in the second paragraph, before Lemma 0.1.
- P. J. Cameron, [*Notes on ordinary representation theory*](https://cameroncounts.wordpress.com/wp-content/uploads/2020/01/rep_thy.pdf), January 2020, §5, Proposition 5.1(a), p. 7.
- D. Chua, [*Part II — Representation Theory*](https://dec41.user.srcf.net/notes/II_L/representation_theory.pdf), Lent 2016, notes based on lectures by S. Martin, §7, last lemma on p. 32 and proof on pp. 32–33.
- For the orbit-counting identity in Cameron’s proof: [`MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Quotient.lean#L267 "MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group"), mathlib4 at the pinned revision.
