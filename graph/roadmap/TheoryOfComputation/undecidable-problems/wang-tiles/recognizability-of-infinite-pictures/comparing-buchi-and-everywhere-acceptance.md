# Comparing Büchi and everywhere acceptance

The upper-bound argument for A-recognizability compares $L^B(T_z)$ with $L^A(T_y)$ for systems over $\Sigma=\{a,b\}$. On the second side an accepting run must have its state in the designated set at **every** position of the picture. The index $y$ of the candidate system is a number variable, not a picture or run variable.

## Depends on

- [Büchi acceptance of infinite pictures](buchi-recognition.md)
- [Everywhere acceptance of infinite pictures](everywhere-recognition.md)
- [Analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Coding infinite pictures and tiling runs by words](arithmetical-coding-of-picture-runs.md)
- [Comparing Büchi and somewhere acceptance](comparing-buchi-and-somewhere-acceptance.md)

## Expansion

Expand the comparison of the two accepting-run predicates and the existential number quantifier on $y$. Finkel gives the argument for E-acceptance and says that the A-acceptance case is similar; no separate fixed-index formula is displayed there.

## Sources

- Olivier Finkel, “Highly Undecidable Problems about Recognizability by Tiling Systems,” *Fundamenta Informaticae* 91(2), 305–323 (2009), [doi:10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045). Definition 2.1 and the opening of the proof of Theorem 5.11(2) in [arXiv:0811.3704v1](https://arxiv.org/abs/0811.3704v1).
