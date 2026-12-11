# Body-form product-of-exponentials forward kinematics

For an open serial chain with home end-effector pose $M \in \mathrm{SE}(3)$ and space screw axes $\mathcal{S}_1, \dots, \mathcal{S}_n$, defining body screw axes $\mathcal{B}_i = \mathrm{Ad}_{M^{-1}}\mathcal{S}_i$ yields the body-form product-of-exponentials map equal to the space-form map for every $\theta \in \mathbb{R}^n$.

Let $M \in \mathrm{SE}(3)$ be the end-effector frame at $\theta = 0$, let $\mathcal{S}_1, \dots, \mathcal{S}_n \in \mathbb{R}^6$ be the joint screw axes expressed in the space frame at $\theta = 0$, and define the body-frame joint screw axes $\mathcal{B}_i = \mathrm{Ad}_{M^{-1}}\mathcal{S}_i$ for $i = 1, \dots, n$. Then for every joint vector $\theta = (\theta_1, \dots, \theta_n) \in \mathbb{R}^n$:

1. **Conjugation of screw exponentials.** For each $i \in \{1, \dots, n\}$,

    $$
    M^{-1} e^{[\mathcal{S}_i]\theta_i} M = e^{[\mathcal{B}_i]\theta_i}.
    $$

2. **Equivalence of space and body forms.**

    $$
    T(\theta) = e^{[\mathcal{S}_1]\theta_1} e^{[\mathcal{S}_2]\theta_2} \cdots e^{[\mathcal{S}_n]\theta_n} M = M e^{[\mathcal{B}_1]\theta_1} e^{[\mathcal{B}_2]\theta_2} \cdots e^{[\mathcal{B}_n]\theta_n}.
    $$

**Proof.** By definition of $\mathrm{Ad}_{M^{-1}}$, $[\mathcal{B}_i] = M^{-1}[\mathcal{S}_i]M$. Because conjugation by an invertible matrix is a continuous algebra automorphism, $M^{-1} ([\mathcal{S}_i]\theta_i)^k M = ([\mathcal{B}_i]\theta_i)^k$ for every $k \ge 0$; summing the matrix exponential series gives part 1. For part 2, inserting $M M^{-1} = I_4$ between consecutive exponentials and shifting $M$ leftward across each factor gives

$$
e^{[\mathcal{S}_1]\theta_1} \cdots e^{[\mathcal{S}_n]\theta_n} M = M \big(M^{-1} e^{[\mathcal{S}_1]\theta_1} M\big) \cdots \big(M^{-1} e^{[\mathcal{S}_n]\theta_n} M\big) = M e^{[\mathcal{B}_1]\theta_1} \cdots e^{[\mathcal{B}_n]\theta_n}.
$$

## Depends on

- [The exponential of a screw motion and the product-of-exponentials formula](the-exponential-of-a-screw-motion-and-the-product-of-exponentials-formula.md)
- [Adjoint representation of SE(3) and wrench transformation](adjoint-representation-and-wrench-transformation.md)

## Proof depends on

- [The exponential of a screw motion and the product-of-exponentials formula](the-exponential-of-a-screw-motion-and-the-product-of-exponentials-formula.md)
- [Adjoint representation of SE(3) and wrench transformation](adjoint-representation-and-wrench-transformation.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 4.1.3, Second formulation: screw axes in the end-effector frame, pp. 148–150.
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 3, Section 3.2.2, The product of exponentials formula, pp. 85–90.
