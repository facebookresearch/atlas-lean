# Posterior replica identities and Gaussian streaming information bounds

Posterior replicas are conditionally independent draws from an explicit fiber given a row array and its exact labels. The finite equal-label identity describes that comparison measure; the density-version result then identifies the prescribed values at the common label under constrained rows. The message bounds keep the different row widths and the Gaussian and Haar side laws separate. The precision endpoint concerns a jointly measurable output from completed kernels and uses two-thirds success under the uniform sphere prior.

## Projection fibers and equal-label measures

- [Explicit tilted fibers for Gaussian and spherical priors](tilted-projection-fiber.md)
- [Open-ball lower density for a Gaussian label map](open-ball-lower-density.md)
- [Gaussian-convolution lower density for a Gaussian label map](gaussian-convolution-lower-density.md)
- [Gaussian rows constrained to equal replica labels](constrained-replica-rows.md)
- [Finite equal-label measure identity for posterior replicas](equal-label-measure-identity.md)
- [Joint measurability and density agreement at an equal replica label](density-agreement-at-equal-labels.md)

## Information after independent side projections

- [Gaussian exact-label message and independent side experiment](exact-label-block-experiment.md)
- [Gaussian replica information bound with general widths](gaussian-replica-information-general.md)
- [Gaussian replica information at doubled block width](gaussian-replica-block.md)
- [Distance-bin information at a half-dimensional side width](distance-replica-block.md)
- [Synthetic Gaussian projection information bound](synthetic-replica-block.md)
- [Incidence information at quarter-dimensional side width](incidence-replica-block.md)
- [Haar side-projection information for an update from a finite state](haar-state-information.md)

## Completed-kernel learners

- [Joint experiment for a completed-kernel Gaussian learner](joint-completed-kernel-experiment.md)
- [Angular precision at fixed quadratic memory for a joint kernel](fixed-quadratic-joint-kernel-precision.md)
- [Angular precision at subquadratic memory for a joint kernel](subquadratic-joint-kernel-precision.md)

## Background

- [Conditional information from marginal kernels](../conditional-information-from-marginal-kernels.md)
- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)
- [Finite kernel learner and terminal-tagged success](../models/kernel-learner-terminal-law.md)
- [Sample lower bounds for angular accuracy at two memory scales](../angular-precision-memory-sample-theorem.md): a related seeded learner with different measurability and output assumptions.
- [Smoothed and exact Gaussian density bounds with actual rows](../actual-row-smoothed-and-exact-bounds.md): a different experiment from the independent side comparison here.
- [Ambient Gram and ellipsoid estimates](../ambient-gram-ellipsoid-and-memory-precision.md): inverse-volume bounds under different support and growth assumptions.
- [Fiber information drift across a Gaussian block](../fiber-block-information-drift.md): a comparison of successive states.
- [Finite-entropy dyadic regularization](../finite-entropy-dyadic-regularization.md): a related localization problem.

## Sources

- [Pinned comparator statement of the eight results](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L447-L450); [Formalization scope, family 140](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/140.md#scope).
- [`OAI.PosteriorReplicas.source_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Main.lean#L19-L25); [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.json).
- [OpenAI, *Posterior replicas and conditional information in Gaussian regression*, 27 September 2026, Theorems 1.1–1.2, §3.3, and §§5–9](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Posterior-replicas-and-conditional-information-in-Gaussian-regression-September-27-2026/paper.pdf) (unrefereed manuscript).
