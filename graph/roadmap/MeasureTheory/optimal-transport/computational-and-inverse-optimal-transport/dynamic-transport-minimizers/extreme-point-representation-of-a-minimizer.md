# Extreme-point representation of a minimizer

Let $a,b>0$ and let $H$ be a finite-dimensional Hilbert space, considered over $\mathbb R$ even for complex data. Let $A$ be real-linear from narrowly continuous curves of finite signed measures on $\overline\Omega$ to $H$. Assume weak-star convergence of the slices at every time implies norm convergence of their images under $A$. Take a convex lower semicontinuous $F:H\to\mathbb R\cup\{+\infty\}$ bounded below. Suppose

$$
G(\rho,m)=R_{a,b}(dt\otimes\rho_t,m)+F(A\rho)
$$

is proper on such curves paired with finite vector momentum measures. Some minimizer, identified with its spacetime pair, is a sum of at most $\dim_{\mathbb R}H$ extreme points of the unit sublevel of $R_{a,b}$ with positive coefficients totaling its regularizer value. The zero minimizer uses the empty sum.

## Depends on

- [The homogeneous transport regularizer](the-homogeneous-transport-regularizer.md)
- [Continuous slices of a transport solution](continuous-slices-of-a-transport-solution.md)
- [Weak-star topology on the continuous dual](../../../../Topology/topological-modules/weak-star-topology.md)
- [Krein–Milman theorem](../../../../Analysis/banach-spaces/duality-and-weak-topologies/krein-milman.md): extreme points in the real convex structure.

## Proof depends on

- [Finite-dimensional representation of extreme minimizers](../finite-dimensional-representation-of-extreme-minimizers.md)
- [Compactness of coercive transport sublevels](compactness-of-coercive-transport-sublevels.md)
- [Weak-star compact dual balls](weak-star-compact-dual-balls.md)
- [Metrizing weak-star compact sets](metrizing-weak-star-compact-sets.md)
- [An extreme point of a nonempty compact set](an-extreme-point-of-a-nonempty-compact-set.md)

## Expansion

Extract an extreme minimizer by convexity and weak-star compactness. Handle zero separately. For a nonzero extreme minimizer, use coercivity and lower semicontinuity to exclude rays and prove line closure at its positive regularizer level. Apply the representation theorem to the map $(\rho,m)\mapsto A\rho$ and rescale that sublevel to the unit ball.

## Sources

- K. Bredies, M. Carioni, S. Fanzon and F. Romero, [*On the extremal points of the ball of the Benamou–Brenier energy*](https://www.silviofanzon.com/assets/pdf/journal/2021-Bre-Car-Fan-Rom.pdf), Bull. London Math. Soc. 53 (2021), §4, (40)–(43) and Remark 9, pp. 1447–1448 (hypotheses and existence); §4.1, Theorem 11 and the proof up to (47), pp. 1448–1449, applying Boyer, Chambolle, De Castro, Duval, de Gournay and Weiss, Corollary 2, as cited there.
