# Angular precision at fixed quadratic memory for a joint kernel

Take a joint completed-kernel experiment in dimension $d\ge32$ with $M$ bits and horizon $T$. Fix a real $A>0$ with $M\le A d^2$, and let $0<\varepsilon\le 1/10$. If the experiment's uniform-prior angular success is at least $2/3$, then

$$
T\ge\frac{d\log(1/\varepsilon)}{4(400000+100A)}.
$$

The success threshold is in the extended nonnegative reals and the logarithm is natural.

## Depends on

- [Joint experiment for a completed-kernel Gaussian learner](joint-completed-kernel-experiment.md)

## Proof depends on

None.

## Informally uses

- [Sample lower bounds for angular accuracy at two memory scales](../angular-precision-memory-sample-theorem.md)

## Expansion

Link the fixed-seed realization and precision theorem for completed transition kernels, and the joint-kernel success average and seed-selection inequality. The related seeded learner uses separately specified measurability and is not the statement of this joint experiment.

## Sources

- [Named proof of `JointKernelExperiment.fixed_quadratic_memory`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Learners/JointKernelExperiment.lean#L20-L53)
- [The fixed-seed completed-kernel bound](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Learners/KernelSuccess.lean#L60-L89)
- [`OAI.PosteriorReplicas.source_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Main.lean#L19-L25)
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.json)
