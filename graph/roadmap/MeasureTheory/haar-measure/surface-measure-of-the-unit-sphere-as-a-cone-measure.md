# Surface measure of the unit sphere as a cone measure

Let $d \ge 2$, write $\lambda$ for Lebesgue measure on $\mathbb R^d$, and let $\mathbb S = \{x \in \mathbb R^d : |x| = 1\}$ be
the Euclidean unit sphere. A local parametrization of $\mathbb S$ is a $C^2$ map $\Sigma : D \to \mathbb R^d$ on an open
set $D \subseteq \mathbb R^{d-1}$ that maps $D$ homeomorphically onto an open subset of $\mathbb S$ and whose derivative
$\Sigma'(y)$ is injective at every $y \in D$. The surface measure of $\mathbb S$ is the Borel measure $\sigma$ on
$\mathbb S$ for which

$$
\sigma(\Sigma(A)) = \int_A \bigl|\det\bigl[\partial_1 \Sigma(y) \mid \cdots \mid \partial_{d-1} \Sigma(y) \mid \Sigma(y)\bigr]\bigr|\, dy
$$

for every local parametrization $\Sigma : D \to \mathbb R^d$ and every Borel set $A \subseteq D$, where the matrix has the
partial derivatives of $\Sigma$ at $y$ as its first $d - 1$ columns and the unit normal $\Sigma(y)$ as its last. This
measure is the sphere measure of $\lambda$, as defined on
[Total mass of the sphere measure of a Haar measure](total-mass-of-the-sphere-measure-of-a-haar-measure.md): for every
Borel set $B \subseteq \mathbb S$,

$$
\sigma(B) = d\, \lambda(\{t x : 0 < t < 1,\ x \in B\}).
$$

## Depends on

- [Total mass of the sphere measure of a Haar measure](total-mass-of-the-sphere-measure-of-a-haar-measure.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../../Analysis/real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md)
- [Derivative of an interval integral at the upper endpoint](../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Haar measure of a dilate](haar-measure-of-a-dilate.md)

## Sources

- B. K. Driver, *Analysis Tools with Applications*, lecture notes, version of 9 June 2003, <https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf>, Chapter 22: the surface integral over a parametrized hypersurface, Definition 22.4 (p. 513); the surface measure of an embedded hypersurface, Definition 22.9 and Remark 22.11 (pp. 516–517); its characterization by the volume of thin layers along the normal, Lemma 22.12 (p. 517), proved by a change of variables and by differentiating an integral in its upper limit; and its value on subsets of spheres centred at $0$, Example 22.13 (p. 518), whose computation uses the scaling of Lebesgue measure and gives, for the unit sphere, $d$ times the Lebesgue measure of the union of the segments from $0$ to the points of the set. The source takes the closed segments from $0$, and Lemma 22.12 takes a set whose closure is compact and lies in the image of one parametrization; the statement takes the open segments and every Borel set. The source also takes this cone formula as its definition of the surface measure of the sphere, Definition 9.34 (p. 217).
