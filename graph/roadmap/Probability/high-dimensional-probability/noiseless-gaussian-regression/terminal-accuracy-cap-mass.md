# Local spherical mass of a terminal accuracy cap

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

Let $\sigma_d$ be uniform probability on the unit sphere in $\mathbb R^d$, $d\ge1$, viewed as an ambient measure. Write $B(z,r)$ for the **closed** Euclidean ball. For all $y,z\in\mathbb R^d$, $\varepsilon,r>0$, and integers $a\ge0$ with $2a\le d-1$,

$$
\sigma_d\bigl(B(y,\varepsilon)\cap B(z,r)\bigr)
\le 3\cdot4^d\,\varepsilon^a r^a.
$$

In particular, for a fixed unit estimate $y$, the same bound holds if the first ball is replaced by the angular success event $\arccos\langle y,s\rangle\le\varepsilon$: the chord length is no greater than the angle in radians.

## Depends on

- [Sphere Law](sphere-law.md)
- [Angular Error](angular-error.md)

## Proof depends on

## Sources

- [Claimed proofs of the ambient ball estimate, the intersection estimate `terminal_cap_mass`, and the chord–angle comparison](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Sphere.lean#L138-L193)
- [Claimed proof of the terminal cap as a continuation weight](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Caps.lean#L26-L45)
- [*Memory and precision in noiseless Gaussian regression*, Lemma 2.1, pp. 6–7 (sphere-centered formulation)](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=6), claimed (preprint, 27 Sep 2026)
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
