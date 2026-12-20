# Adjoint representation of SE(3) and wrench transformation

The map $T \mapsto \mathrm{Ad}_T$ is a group homomorphism from $\mathrm{SE}(3)$ into $\mathrm{SL}_6(\mathbb{R})$ transforming spatial twists between coordinate frames, and frame invariance of mechanical power determines the co-adjoint wrench law $\mathcal{F}_a = \mathrm{Ad}_{T_{ba}}^\top \mathcal{F}_b$.

For $T = (R, p) \in \mathrm{SE}(3)$, recall the $6 \times 6$ adjoint matrix defined by $[\mathrm{Ad}_T \mathcal{V}] = T[\mathcal{V}]T^{-1}$:

$$
\mathrm{Ad}_T = \begin{bmatrix} R & 0 \\ [p]R & R \end{bmatrix} \in \mathbb{R}^{6 \times 6}.
$$

A **spatial wrench** $\mathcal{F} = (m, f) \in \mathbb{R}^6$ pairs a moment $m \in \mathbb{R}^3$ and force $f \in \mathbb{R}^3$ with instantaneous power $\mathcal{F}^\top \mathcal{V} = m^\top \omega + f^\top v$. Then:

1. **Group homomorphism and inverse.** The assignment $T \mapsto \mathrm{Ad}_T$ satisfies $\mathrm{Ad}_{T_1 T_2} = \mathrm{Ad}_{T_1}\mathrm{Ad}_{T_2}$, $\mathrm{Ad}_{I_4} = I_6$, $\det(\mathrm{Ad}_T) = (\det R)^2 = 1$, and

    $$
    \mathrm{Ad}_T^{-1} = \mathrm{Ad}_{T^{-1}} = \begin{bmatrix} R^\top & 0 \\ -R^\top [p] & R^\top \end{bmatrix}.
    $$

2. **Space–body twist conversion.** Along any $C^1$ motion $T(t) \in \mathrm{SE}(3)$, $\mathcal{V}_s = \mathrm{Ad}_T \mathcal{V}_b$ and $\mathcal{V}_b = \mathrm{Ad}_{T^{-1}} \mathcal{V}_s$.
3. **Time derivative.** Along any $C^1$ motion $T(t) \in \mathrm{SE}(3)$ with body twist $\mathcal{V}_b$ and space twist $\mathcal{V}_s$,

    $$
    \frac{d}{dt}\mathrm{Ad}_{T(t)} = \mathrm{Ad}_{T(t)}[\mathrm{ad}_{\mathcal{V}_b}] = [\mathrm{ad}_{\mathcal{V}_s}]\mathrm{Ad}_{T(t)}.
    $$

4. **Co-adjoint wrench transformation.** If $\mathcal{V}_b = \mathrm{Ad}_{T_{ba}}\mathcal{V}_a$ for every admissible twist $\mathcal{V}_a \in \mathbb{R}^6$ and power is frame-invariant ($\mathcal{F}_a^\top \mathcal{V}_a = \mathcal{F}_b^\top \mathcal{V}_b$), then

    $$
    \mathcal{F}_a = \mathrm{Ad}_{T_{ba}}^\top \mathcal{F}_b = \mathrm{Ad}_{T_{ab}}^{-\top} \mathcal{F}_b.
    $$

**Proof.** Conjugation is multiplicative,

$$
(T_1 T_2)[\mathcal{V}](T_1 T_2)^{-1} = T_1\big(T_2[\mathcal{V}]T_2^{-1}\big)T_1^{-1},
$$

giving $\mathrm{Ad}_{T_1 T_2} = \mathrm{Ad}_{T_1}\mathrm{Ad}_{T_2}$ and $\mathrm{Ad}_T^{-1} = \mathrm{Ad}_{T^{-1}}$; block lower-triangularity gives $\det(\mathrm{Ad}_T) = (\det R)^2 = 1$. For part 2,

$$
[\mathcal{V}_s] = \dot T T^{-1} = T(T^{-1}\dot T)T^{-1} = T[\mathcal{V}_b]T^{-1} = [\mathrm{Ad}_T \mathcal{V}_b].
$$

For part 3, differentiating $T[\mathcal{V}]T^{-1}$ yields

$$
\frac{d}{dt}\big(T[\mathcal{V}]T^{-1}\big) = T\big([\mathcal{V}_b][\mathcal{V}] - [\mathcal{V}][\mathcal{V}_b]\big)T^{-1} = \big[\mathrm{Ad}_T [\mathrm{ad}_{\mathcal{V}_b}]\mathcal{V}\big]
$$

for every $\mathcal{V} \in \mathbb{R}^6$, and similarly $\dot T T^{-1} = [\mathcal{V}_s]$ yields

$$
[\mathrm{ad}_{\mathcal{V}_s}]\mathrm{Ad}_T = \mathrm{Ad}_T[\mathrm{ad}_{\mathcal{V}_b}].
$$

For part 4, frame invariance gives

$$
\mathcal{F}_a^\top \mathcal{V}_a = \mathcal{F}_b^\top (\mathrm{Ad}_{T_{ba}}\mathcal{V}_a) = (\mathrm{Ad}_{T_{ba}}^\top \mathcal{F}_b)^\top \mathcal{V}_a
$$

for all $\mathcal{V}_a \in \mathbb{R}^6$, forcing $\mathcal{F}_a = \mathrm{Ad}_{T_{ba}}^\top \mathcal{F}_b$.

## Depends on

- [The matrix Lie algebra se(3)](se3-twists/se3.md)
- [The space twist of a rigid motion](se3-twists/space-twist.md)
- [The body twist of a rigid motion](se3-twists/body-twist.md)
- [The adjoint-algebra matrix gives the twist bracket](se3-twists/adjoint-algebra-matrix.md)
- [The space Jacobian of the product-of-exponentials formula](the-space-jacobian-of-the-product-of-exponentials-formula.md)

## Proof depends on

- [Homogeneous transformation matrices represent rigid motions](homogeneous-transformation-matrices-represent-rigid-motions.md)
- [Lie algebra so(3) and the cross-product isomorphism](lie-algebra-so3-and-cross-product-isomorphism.md)
- [The vee map for se(3)](se3-twists/se3-vee.md)
- [The space twist of a rigid motion](se3-twists/space-twist.md)
- [The body twist of a rigid motion](se3-twists/body-twist.md)
- [The twist bracket is the matrix commutator](se3-twists/twist-bracket-commutator.md)
- [The adjoint-algebra matrix gives the twist bracket](se3-twists/adjoint-algebra-matrix.md)
- [The space Jacobian of the product-of-exponentials formula](the-space-jacobian-of-the-product-of-exponentials-formula.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 3.3.2 (Definition 3.20, pp. 99–101), Section 3.4 (wrenches, pp. 108–110), and Section 8.2.2 (pp. 288–290).
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 2, Section 2.4.2 (adjoint transformation, pp. 54–56) and Section 2.5.1 (wrenches, pp. 61–64).
