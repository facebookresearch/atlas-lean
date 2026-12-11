# Body Jacobian and the space-body Jacobian relation

Differentiating the body-form product-of-exponentials map gives the body twist $\mathcal{V}_b = J_b(\theta)\dot\theta$ via the $6 \times n$ body Jacobian $J_b(\theta)$, which is linked to the space Jacobian $J_s(\theta)$ by the exact adjoint identity $J_s(\theta) = \mathrm{Ad}_{T(\theta)} J_b(\theta)$.

Let $T(\theta) \in \mathrm{SE}(3)$ be the body-form forward kinematics of an $n$-joint open chain with body screw axes $\mathcal{B}_i = \mathrm{Ad}_{M^{-1}}\mathcal{S}_i$:

$$
T(\theta) = M e^{[\mathcal{B}_1]\theta_1} \cdots e^{[\mathcal{B}_n]\theta_n}.
$$

Then:

1. **Body Jacobian columns.** For every differentiable joint trajectory $\theta(t)$, the body twist $[\mathcal{V}_b] = T(\theta)^{-1}\dot T(\theta)$ satisfies $\mathcal{V}_b = J_b(\theta)\dot\theta$, where the $i$-th column of $J_b(\theta) \in \mathbb{R}^{6 \times n}$ is

    $$
    J_{b,n} = \mathcal{B}_n, \qquad J_{b,i}(\theta) = \mathrm{Ad}_{e^{-[\mathcal{B}_n]\theta_n} \cdots e^{-[\mathcal{B}_{i+1}]\theta_{i+1}}}(\mathcal{B}_i) \quad (1 \le i \le n - 1).
    $$

2. **Space–body Jacobian relation.** For every $\theta \in \mathbb{R}^n$,

    $$
    J_s(\theta) = \mathrm{Ad}_{T(\theta)} J_b(\theta), \qquad J_b(\theta) = \mathrm{Ad}_{T(\theta)^{-1}} J_s(\theta).
    $$

**Proof.** Writing $F_i = e^{[\mathcal{B}_i]\theta_i}$ gives $\dot F_i = F_i[\mathcal{B}_i]\dot\theta_i$ and $F_i^{-1} = e^{-[\mathcal{B}_i]\theta_i}$. Applying the product rule to $T = M F_1 \cdots F_n$ and left-multiplying by $T^{-1} = F_n^{-1} \cdots F_1^{-1} M^{-1}$ yields

$$
T^{-1}\dot T = \sum_{i=1}^n F_n^{-1} \cdots F_{i+1}^{-1} [\mathcal{B}_i] F_{i+1} \cdots F_n \, \dot\theta_i = \sum_{i=1}^n \big[\mathrm{Ad}_{F_n^{-1} \cdots F_{i+1}^{-1}}(\mathcal{B}_i)\big] \dot\theta_i,
$$

which establishes part 1. For part 2, since $\mathcal{V}_s = \mathrm{Ad}_{T(\theta)}\mathcal{V}_b$ holds for every $\dot\theta \in \mathbb{R}^n$, we obtain $J_s(\theta)\dot\theta = \mathrm{Ad}_{T(\theta)} J_b(\theta)\dot\theta$ for all $\dot\theta \in \mathbb{R}^n$, hence $J_s(\theta) = \mathrm{Ad}_{T(\theta)} J_b(\theta)$; inverting $\mathrm{Ad}_{T(\theta)}$ gives $J_b(\theta) = \mathrm{Ad}_{T(\theta)^{-1}} J_s(\theta)$.

## Depends on

- [The space Jacobian of the product-of-exponentials formula](the-space-jacobian-of-the-product-of-exponentials-formula.md)
- [Body-form product-of-exponentials forward kinematics](body-product-of-exponentials-forward-kinematics.md)
- [Adjoint representation of SE(3) and wrench transformation](adjoint-representation-and-wrench-transformation.md)

## Proof depends on

- [The space Jacobian of the product-of-exponentials formula](the-space-jacobian-of-the-product-of-exponentials-formula.md)
- [Body-form product-of-exponentials forward kinematics](body-product-of-exponentials-forward-kinematics.md)
- [Adjoint representation of SE(3) and wrench transformation](adjoint-representation-and-wrench-transformation.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 5.1.2 (Body Jacobian, pp. 183–185) and Section 5.1.4 (Relationship between the space and body Jacobian, p. 187).
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 3, Section 3.4.1, Spatial and body manipulator Jacobians, pp. 115–120.
