# Angular precision at subquadratic memory for a joint kernel

There exists an absolute $c>0$ such that for every sequence of natural bit budgets $M(d)$ with $M(d)/d^2\to0$ as $d\to\infty$, there is $d_0$ with the following property for all $d\ge d_0$. Let $T\ge0$ be a natural horizon and $0<\varepsilon\le1/10$. For any joint completed-kernel experiment in dimension $d$ with $M(d)$ bits and horizon $T$, if its uniform-prior angular success at $\varepsilon$ is at least $2/3$, then

$$
T\ge c\,d\log(1/\varepsilon).
$$

Success refers to the joint Markov output kernel under the independent seed–sphere–Gaussian-row experiment. The threshold compares extended nonnegative reals; the logarithm is natural.

## Depends on

- [Joint experiment for a completed-kernel Gaussian learner](joint-completed-kernel-experiment.md)

## Proof depends on

- [Angular precision at fixed quadratic memory for a joint kernel](fixed-quadratic-joint-kernel-precision.md)

## Informally uses

- [Sample lower bounds for angular accuracy at two memory scales](../angular-precision-memory-sample-theorem.md)

## Sources

- [Pinned quantifiers, model and two-thirds threshold](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L403-L433)
- [Named proof `kernel_subquadratic_memory`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Learners/JointKernelExperiment.lean#L57-L68)
- [`OAI.PosteriorReplicas.source_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Main.lean#L19-L25)
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.json)
- [OpenAI, *Posterior replicas and conditional information in Gaussian regression*, 27 September 2026, Theorem 1.2, p. 4](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Posterior-replicas-and-conditional-information-in-Gaussian-regression-September-27-2026/paper.pdf) (unrefereed manuscript).
