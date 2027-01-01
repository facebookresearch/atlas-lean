# Local momentum balance from Newton's law on material volumes

Let $U$, $I$, $u$, $\rho$, the particle paths and the material volumes be as for the [local mass balance](local-mass-balance-from-material-volumes.md). Let $b\colon U\times I\to\mathbb R^3$ be continuous, with $\rho b$ the body force per volume, and let $\sigma\colon U\times I\to\mathbb R^{3\times3}$ be a stress such that $\sigma(\cdot,t)$ is continuously differentiable on $U$ for every $t\in I$; the traction on a face with unit normal $n$ is $\sigma n$. Write $\partial_j=\partial/\partial x_j$ and sum repeated indices from $1$ to $3$.

Suppose that Newton's law holds for every material volume at the time at which it is a ball: for every $t_0\in I$, every open ball $B$ with $\overline B\subseteq U$ and outward unit normal $\nu$ on $\partial B$, and every $i$, the momentum $P_i(t)=\int_{\Omega(t)}\rho u_i(x,t)\,dx$ of the material volume that is $B$ at time $t_0$ satisfies

$$
P_i'(t_0)=\int_B\rho b_i(x,t_0)\,dx+\int_{\partial B}\sigma_{ij}(x,t_0)\,\nu_j(x)\,dA(x).
$$

1. Then $\partial_t(\rho u_i)+\partial_j(\rho u_iu_j-\sigma_{ij})=\rho b_i$ throughout $U\times I$, for $i=1,2,3$.
2. If moreover $\partial_t\rho+\partial_j(\rho u_j)=0$ throughout $U\times I$, then $\rho(\partial_tu_i+u_j\partial_ju_i)=\rho b_i+\partial_j\sigma_{ij}$ throughout $U\times I$.

Neither the symmetry of $\sigma$ nor a constitutive law is used.

## Depends on

- [Local mass balance from mass conservation on material volumes](local-mass-balance-from-material-volumes.md), for the setting
- [Cauchy traction](../../elasticity-and-structures/linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/traction.md)
- [Surface measure of $\partial \Omega$](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/surface-measure.md)

## Proof depends on

- [Reynolds transport theorem for a region carried by a flow](reynolds-transport-theorem-volume-form.md), with $f=\rho u_i$ and $v=u$
- [Divergence theorem on a bounded domain in ℝ³ with C¹ boundary](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/divergence-theorem-on-a-bounded-domain-with-c1-boundary.md), on the ball, for the traction
- [Positive volume of Euclidean open balls](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/densities-of-euclidean-sets/positive-volume-of-euclidean-open-balls.md), for the localization
- [Product rule in coordinates](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md), for item 2

## Expansion

- Source check: compare with the derivation of the equations of motion in terms of the stresses in the source below.

## Sources

- H. Lamb, *Hydrodynamics*, 6th ed., Cambridge University Press, 1932 (Dover reprint, 1945), Art. 6, p. 3, and Art. 328, equation (1), p. 576, for the equations of motion, as background. The statement in this form and its proof are derived here.
