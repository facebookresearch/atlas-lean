# Comparing Büchi and deterministic Muller acceptance

For the deterministic Muller upper bound, compare the Büchi language $L^B(T_z)$ over $\Sigma=\{a,b\}$ with $L^M(S)$ for a candidate deterministic Muller system $S=(\mathcal A,\mathcal F)$ over the same alphabet. On the Muller side the accepting-run predicate is $\operatorname{Inf}(\rho)\in\mathcal F$ for a run $\rho$ on the picture, not the Büchi predicate for a single accepting set.

## Depends on

- [Büchi acceptance of infinite pictures](buchi-recognition.md)
- [Deterministic tiling systems on infinite pictures](deterministic-tiling-systems.md)
- [Muller acceptance of infinite pictures](muller-recognition.md)
- [Analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Coding infinite pictures and tiling runs by words](arithmetical-coding-of-picture-runs.md)
- [Equivalence of Büchi picture languages](equivalence-of-buchi-picture-languages.md)
- [The indices of deterministic Büchi tiling systems are recursive](recursive-deterministic-tiling-indices.md)

## Expansion

Expand the comparison on coded pictures and runs and the restriction of the candidate index to deterministic systems. The proof spells out the recursive Büchi index restriction and the Büchi–Büchi comparison; it identifies the Muller case as similar and does not give the corresponding calculation separately.

## Sources

- Olivier Finkel, “Highly Undecidable Problems about Recognizability by Tiling Systems,” *Fundamenta Informaticae* 91(2), 305–323 (2009), [doi:10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045). Definition 2.1 and the opening of the proof of Theorem 5.13(1–2) in [arXiv:0811.3704v1](https://arxiv.org/abs/0811.3704v1).
