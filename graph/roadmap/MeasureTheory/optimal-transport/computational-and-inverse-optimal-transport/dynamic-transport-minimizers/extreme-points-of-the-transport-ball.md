# Extreme points of the transport ball

For $a\ge0$, $b>0$, the extreme points of the unit sublevel of $R_{a,b}$ are the zero pair and exactly the following nonzero pairs:

$$
\rho_\gamma=w_\gamma\,dt\otimes\delta_{\gamma(t)},\qquad m_\gamma=\dot\gamma\rho_\gamma,\qquad
w_\gamma=\left(a+\frac b2\int_0^1|\dot\gamma(t)|^2\,dt\right)^{-1}.
$$

The path $\gamma:[0,1]\to\overline\Omega$ is absolutely continuous with square-integrable derivative. The denominator must be positive, excluding constant paths when $a=0$. Here $\delta_x$ is the unit mass at $x$.

## Depends on

- [The homogeneous transport regularizer](the-homogeneous-transport-regularizer.md)
- [Point mass on a measurable set](../../../measures/measures-and-countable-additivity/measures/dirac-measure.md)
- [Krein–Milman theorem](../../../../Analysis/banach-spaces/duality-and-weak-topologies/krein-milman.md): the extreme-point convention.

## Proof depends on

- [Superposition on a bounded domain](superposition-on-a-bounded-domain.md)
- [Disintegration and the mass balance](disintegration-and-the-mass-balance.md)
- [Continuous slices of a transport solution](continuous-slices-of-a-transport-solution.md)
- [Compactness of coercive transport sublevels](compactness-of-coercive-transport-sublevels.md): only convexity and one-homogeneity are needed at zero mass weight.

## Expansion

Separate extremality of single trajectories from the converse. In the converse handle zero kinetic energy separately and justify splitting the lifted path measure when a slice is not a single point mass.

## Sources

- K. Bredies, M. Carioni, S. Fanzon and F. Romero, [*On the extremal points of the ball of the Benamou–Brenier energy*](https://www.silviofanzon.com/assets/pdf/journal/2021-Bre-Car-Fan-Rom.pdf), Bull. London Math. Soc. 53 (2021), Definition 5 and Theorem 6, p. 1441; proof in §3.2, pp. 1442–1447, including the zero mass-weight case on p. 1446.
