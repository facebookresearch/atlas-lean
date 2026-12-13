# Matrix logarithm on the special Euclidean group SE(3)

Every rigid motion $T = (R, p) \in \mathrm{SE}(3)$ admits exponential coordinates $([\mathcal{S}], \theta)$ with $e^{[\mathcal{S}]\theta} = T$ and $\theta \in [0, \pi]$ (or $\theta = \|p\|_2$ for pure translations), unique with $\theta \in (0, \pi)$ when $R \ne I_3$ and $\operatorname{tr} R \ne -1$.

Let $T = (R, p) \in \mathrm{SE}(3)$ with $R \in \mathrm{SO}(3)$ and $p \in \mathbb{R}^3$. Then there exist a screw axis $\mathcal{S} = (\omega, v) \in \mathbb{R}^6$ and scalar $\theta \ge 0$ satisfying $e^{[\mathcal{S}]\theta} = T$, given explicitly by:

1. **Pure translation ($R = I_3$).** If $p = 0$, take $\theta = 0$ and any unit screw axis (yielding $[\mathcal{S}]\theta = 0$). If $p \ne 0$, take $\omega = 0$, $v = p/\|p\|_2$, and $\theta = \|p\|_2 > 0$; this choice is unique among pure-translation screws with $\omega = 0$, $\|v\|_2 = 1$, and $\theta > 0$ (without $\omega = 0$, full-turn helical screws with $\theta = 2\pi k$ and $\omega = p/\|p\|_2$ also map to $(I_3, p)$).
2. **General rotation ($R \ne I_3$).** Choose a unit vector $\hat\omega \in \mathbb{R}^3$ and angle $\theta \in (0, \pi]$ with $e^{[\hat\omega]\theta} = R$ (unique for $\theta \in (0, \pi)$, i.e., $\operatorname{tr} R \ne -1$; when $\theta = \pi$, both $(\hat\omega, \pi)$ and $(-\hat\omega, \pi)$ represent $R$). On $(0, 2\pi)$ the matrix

    $$
    G(\theta) = I_3 \theta + (1 - \cos\theta)[\hat\omega] + (\theta - \sin\theta)[\hat\omega]^2
    $$

    is invertible with explicit inverse

    $$
    G^{-1}(\theta) = \frac{1}{\theta} I_3 - \frac{1}{2}[\hat\omega] + \left(\frac{1}{\theta} - \frac{1}{2}\cot\frac{\theta}{2}\right)[\hat\omega]^2,
    $$

    and setting $v = G^{-1}(\theta)p$ yields $\mathcal{S} = (\hat\omega, v)$ with $e^{[\mathcal{S}]\theta} = T$, unique among pairs $(\mathcal{S}, \theta)$ with $\|\omega\|_2 = 1$ and $\theta \in (0, \pi)$ whenever $\operatorname{tr} R \ne -1$.

**Proof.** Part 1 follows from the translational screw exponential $e^{[\mathcal{S}]\theta} = (I_3, v\theta)$ (and when $\theta = 2\pi$, $G(2\pi) = 2\pi(I_3 + [\hat\omega]^2) = 2\pi\hat\omega\hat\omega^\top$, illustrating why $\omega = 0$ is needed for uniqueness). For part 2, $\theta \in (0, \pi]$ implies $\theta \ne 0$ and $\sin(\theta/2) \ne 0$, so $1/\theta$ and $\cot(\theta/2)$ are finite. Using $[\hat\omega]^3 = -[\hat\omega]$ and $[\hat\omega]^4 = -[\hat\omega]^2$, multiplying $G(\theta)$ and $G^{-1}(\theta)$ produces coefficient $1$ on $I_3$, while the coefficients on $[\hat\omega]$ and $[\hat\omega]^2$ simplify via half-angle identities to

$$
-\frac{\sin\theta}{2} + \frac{1 - \cos\theta}{2}\cot\frac{\theta}{2} = 0, \qquad \frac{1 + \cos\theta}{2} - \frac{\sin\theta}{2}\cot\frac{\theta}{2} = 0.
$$

Thus $G(\theta)G^{-1}(\theta) = I_3$, giving $G(\theta)v = p$ and $e^{[\mathcal{S}]\theta} = (R, p) = T$. Uniqueness for $\theta \in (0, \pi)$ follows from uniqueness of $(\hat\omega, \theta)$ on $\mathrm{SO}(3)$ and invertibility of $G(\theta)$.

## Depends on

- [Homogeneous transformation matrices represent rigid motions](homogeneous-transformation-matrices-represent-rigid-motions.md)
- [Rodrigues' formula and exponential coordinates of rotations](rodrigues-formula-and-exponential-coordinates-of-rotations.md)
- [The exponential of a screw motion and the product-of-exponentials formula](the-exponential-of-a-screw-motion-and-the-product-of-exponentials-formula.md)

## Proof depends on

- [Homogeneous transformation matrices represent rigid motions](homogeneous-transformation-matrices-represent-rigid-motions.md)
- [Rodrigues' formula and exponential coordinates of rotations](rodrigues-formula-and-exponential-coordinates-of-rotations.md)
- [The exponential of a screw motion and the product-of-exponentials formula](the-exponential-of-a-screw-motion-and-the-product-of-exponentials-formula.md)
- [Lie algebra so(3) and the cross-product isomorphism](lie-algebra-so3-and-cross-product-isomorphism.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 3.3.3.2, Matrix logarithm of rigid-body motions, equation (3.92), pp. 106–108.
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 2, Section 2.3.2, Proposition 2.8 and exponential coordinates on $\mathrm{SE}(3)$, pp. 39–45.
