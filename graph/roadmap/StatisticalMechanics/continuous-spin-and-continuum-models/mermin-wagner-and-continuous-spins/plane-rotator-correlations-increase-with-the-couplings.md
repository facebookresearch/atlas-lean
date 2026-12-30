# Correlations of plane rotators increase with the couplings

Let $V$ be a finite set, let $m_1, \dots, m_k \in \mathbb{Z}^V$, and for $K \in [0, \infty)^k$ let $\mathbb{E}_K$ be the expectation under the
probability measure on $(\mathbb{R} / 2\pi\mathbb{Z})^V$ whose density with respect to the uniform measure is proportional to
$\exp\bigl(\sum_{j=1}^k K_j \cos(m_j \cdot \theta)\bigr)$, where $m \cdot \theta = \sum_{v \in V} m(v) \theta_v$. Then for all
$p, q \in \mathbb{Z}^V$:

1. $\mathbb{E}_K[\cos(p \cdot \theta) \cos(q \cdot \theta)] \ge \mathbb{E}_K[\cos(p \cdot \theta)]\, \mathbb{E}_K[\cos(q \cdot \theta)]$;
2. $\mathbb{E}_K[\cos(p \cdot \theta)]$ is nonnegative, and it is nondecreasing in each of the variables $K_1, \dots, K_k$.

In particular, in the XY model on a finite graph with nonnegative couplings $K_{\{x, y\}}$ on the edges, whose density is proportional to
$\exp\bigl(\sum K_{\{x, y\}} \cos(\theta_x - \theta_y)\bigr)$, every correlation $\mathbb{E}_K[\cos(\theta_x - \theta_y)]$ is
nondecreasing in every coupling.

## Depends on

None.

## Proof depends on

- [Uniqueness of regular left-invariant measures up to a scalar](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md), for the invariance of the
  uniform measure under a surjective homomorphism of the torus

## Expansion

- Find the inequality for plane rotators in J. Ginibre, General formulation of Griffiths' inequalities, *Communications in Mathematical
  Physics* 16 (1970), 310–328 (not read; unverified), and credit it with its location.
- Add a page for the change of variables from two independent copies of the angles to their sums and differences.

## Sources

- The proof given with this page is derived here.
