# Randomized numerical linear algebra

Randomized algorithms for linear systems and matrix functionals with guarantees in expectation or with high probability. The randomized Kaczmarz method solves a consistent linear system with full column rank by projecting onto the solution hyperplane of one randomly chosen equation at a time, with probabilities proportional to the squared row norms, and its expected squared error decreases geometrically at a rate set by the scaled condition number $\|A\|_F/\sigma_{\min}(A)$. Trace estimators average quadratic forms $z^{\mathsf T} A z$ in random probe vectors and need only matrix–vector products; for nonzero real symmetric positive semidefinite matrices, Rademacher probes have a smaller variance than Gaussian ones, and the relative error is controlled by the intrinsic dimension $\operatorname{tr} A / \|A\|_2$.

- [Randomized Kaczmarz method converges in expectation](randomized-kaczmarz-converges-in-expectation.md)
- [Variance and relative error of the Rademacher trace estimator](girard-hutchinson-trace-estimators.md)

## Related topics

- [Randomized range finder](../randomized-range-finder/README.md): randomized low-rank approximation, a sibling topic.
- [Hutchinson's randomized trace estimator](../../../Biology/statistical-genetics/greml-and-haseman-elston-estimation-of-snp-herit/hutchinson-randomized-trace-estimator.md): the estimator, its unbiasedness and its Gaussian variance.
- [Projection methods for linear systems](../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/projection-methods-for-linear-systems/README.md): deterministic one-dimensional projection methods for square systems.
- [Matrix concentration inequalities](../../../Probability/concentration-inequalities/matrix-concentration-inequalities/README.md)
