# Euclidean motors and rigid-body kinematics in Cl(4, 1)

Inside $\mathrm{Spin}^+(4, 1)$, translations are null-bivector exponentials $T_a = 1 - \frac{1}{2} a n_\infty$ and rigid motions of $\mathbb{R}^3$ lift to motors $M = T_a R$ fixing $n_\infty$, acting uniformly on all geometric blades by the sandwich product $A \mapsto M A \tilde{M}$.

Work in Conformal Geometric Algebra $C\ell(4, 1)$ with horosphere embedding $F : \mathbb{R}^3 \to \mathbb{R}^{4, 1}$.

1. **Translators:** For any translation vector $a \in \mathbb{R}^3$, the null bivector $a n_\infty$ satisfies $(a n_\infty)^2 = 0$, so its exponential truncates at first order to the **translator**

$$
T_a = \exp\!\left(-\frac{1}{2} a n_\infty\right) = 1 - \frac{1}{2} a n_\infty \in \mathrm{Spin}^+(4, 1),
$$

which obeys $T_a \tilde{T}_a = 1$, $T_a T_b = T_{a + b}$, $T_a n_\infty \tilde{T}_a = n_\infty$, and

$$
T_a\, F(x)\, \tilde{T}_a = F(x + a) \qquad \text{for all } x \in \mathbb{R}^3.
$$

2. **Motors and the double cover of $\mathrm{SE}(3)$:** Every Euclidean rotor $R \in \mathrm{Spin}(3) \subset \mathrm{Spin}^+(4, 1)$ commutes with $n_0$ and $n_\infty$ and satisfies $R F(x) \tilde{R} = F(R x \tilde{R})$. Define the **motor group** as the stabilizer of $n_\infty$ in $\mathrm{Spin}^+(4, 1)$:

$$
\mathcal{M} = \{M \in \mathrm{Spin}^+(4, 1) : M n_\infty \tilde{M} = n_\infty\}.
$$

Every motor factors uniquely as $M = T_a R$ ($a \in \mathbb{R}^3$, $R \in \mathrm{Spin}(3)$) and induces the rigid-body motion $x \mapsto R x \tilde{R} + a$ via $M F(x) \tilde{M} = F(R x \tilde{R} + a)$, acting covariantly on all spheres, planes, circles, and lines by $A \mapsto M A \tilde{M}$. The resulting homomorphism $\mathcal{M} \twoheadrightarrow \mathrm{SE}(3)$ is a $2$-to-$1$ double cover with kernel $\{\pm 1\}$ (isomorphic to the unit dual quaternion group $\mathrm{Spin}(3) \ltimes \mathbb{R}^3$). Every motor with nontrivial rotation admits a Chasles screw factorization $M = T_{\parallel} R_{\ell}$ into a commuting translation along and rotation about a screw axis line $\ell$.

## Depends on

- [Representation of spheres, planes, circles, and lines as blades in Cl(4, 1)](cga-blades-spheres-planes-circles-and-lines.md)
- [Versors, rotors, and grade-preserving sandwich automorphisms](../geometric-algebra-and-calculus/versors-rotors-and-sandwich-action.md)

## Proof depends on

- [Representation of spheres, planes, circles, and lines as blades in Cl(4, 1)](cga-blades-spheres-planes-circles-and-lines.md)
- [Versors, rotors, and grade-preserving sandwich automorphisms](../geometric-algebra-and-calculus/versors-rotors-and-sandwich-action.md)
- [Worked Cl(3, 0) capstone: unit rotor action and explicit 2-to-1 double cover Spin(3) -> SO(3)](../pin-spin-and-spin-c-groups/worked-cl30-rotor-double-cover-so3.md)

## Sources

- L. Dorst, D. Fontijne, and S. Mann, [*Geometric Algebra for Computer Science*](https://doi.org/10.1016/B978-0-12-369465-2.X5000-2), Morgan Kaufmann, 2007, Ch. 13 and Ch. 16.
- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 10, §10.3 (p. 355).
- H. Li, D. Hestenes, and A. Rockwood, [*Generalized homogeneous coordinates for computational geometry*](https://doi.org/10.1007/978-3-662-04621-0_2), in *Geometric Computing with Clifford Algebras*, Springer, 2001, pp. 27–59.
