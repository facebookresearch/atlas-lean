# Reflection bounds angular success below a linear sample budget

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

Let $d>0$ and let an admissible seeded learner observe at most $T$ exact Gaussian row–label pairs in dimension $d$. If $4T\le d$ and $\varepsilon\le1/10$, its angular success under the uniform sphere prior is at most $21/32$, irrespective of how many states it has.

## Depends on

- [Seeded finite-state noiseless Gaussian learner](seeded-noiseless-gaussian-learner.md)
- [Uniform Success](uniform-success-2.md)

## Proof depends on

## Sources

- [Claimed proof of the spherical projection second moment and reflection estimate](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Sphere.lean#L306-L323); [claimed proof of `sphere_reflection_success_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Sphere.lean#L381-L400).
- [Claimed proof of the learner estimate `linear_success_bound`, including the constant $21/32$](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Rotational.lean#L86-L130).
- [*Memory and precision in noiseless Gaussian regression*, Lemma 6.1, pp. 18–19 (full-data reflection argument)](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=18), claimed (preprint, 27 Sep 2026).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
