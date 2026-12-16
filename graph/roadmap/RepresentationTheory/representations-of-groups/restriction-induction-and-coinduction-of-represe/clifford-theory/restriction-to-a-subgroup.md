# Restriction of a group representation to a subgroup

Let $R$ be a semiring, $f\colon H\to G$ a monoid homomorphism, and $\rho$ a representation of $G$ on an $R$-module $U$. Restriction along $f$ keeps the underlying $R$-module $U$ and lets $h\in H$ act by $\rho(f(h))$. Restriction to a subgroup is the case in which $f$ is the inclusion of that subgroup.

## Sources

- Peter Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s prepublication version of 23 February 2016, §4.3, p. 58, paragraph before Lemma 4.3.7; §1.1, pp. 1–2, for the coefficient ring and the left-action convention.
- The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Rep.res`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Rep/Res.lean#L42 "Rep.res"), for restriction along a monoid homomorphism.
