# Strict concavity of the conditional Rasch log-likelihood

Let $N\ge 1$ people answer the same $k\ge 1$ items, let $H=\{\beta\in\mathbb R^k:\sum_i\beta_i=0\}$, and let $\ell_x:H\to\mathbb R$ be the [conditional log-likelihood](conditional-log-likelihood-for-rasch-item-difficulties.md) of the item difficulties for an observed table $x$ of binary answers. The score of a person is the number of their correct answers.

If at least one person has a score strictly between $0$ and $k$, then $\ell_x$ is [strictly concave](../../../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/convex-and-strictly-convex-functions.md) on $H$, that is, $-\ell_x$ is strictly convex. If every person has score $0$ or $k$, then $\ell_x$ is zero on $H$.

## Depends on

- [Conditional log-likelihood for Rasch item difficulties](conditional-log-likelihood-for-rasch-item-difficulties.md)
- [Convex and strictly convex functions](../../../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/convex-and-strictly-convex-functions.md)

## Proof depends on

- The function $g\mapsto\log\sum_{s\in X}\exp(\sum_i g_i f_i(s))$ of finitely many real parameters, for real functions $f_i$ on a nonempty finite set $X$, is strictly convex if only the zero combination of the $f_i$ is constant on $X$ (`Cslib.MachineLearning.ExponentialFamily.strictConvexOn_logPartition` in CSLibExt)
- [Finite sums of convex functions are convex](../../../../../../Analysis/convex-analysis-and-variations/convex-functions/convex-on-finset-sum.md)

## Expansion

Compare the statement with a published account of the conditional likelihood of the Rasch model as an exponential family.

## Sources

- Helmut Strasser, *The covariance structure of cml-estimates in the Rasch model*, peer-reviewed manuscript dated 23 August 2012, Statistics & Risk Modeling, §1, p. 2, (1), and §3, pp. 10–11, (14), <https://research.wu.ac.at/ws/portalfiles/portal/19849780/covariance_final.pdf>, for the conditional log-likelihood. The manuscript uses item easiness, the negative of the difficulty used here.
- The statement in this form and its proof are derived here.
