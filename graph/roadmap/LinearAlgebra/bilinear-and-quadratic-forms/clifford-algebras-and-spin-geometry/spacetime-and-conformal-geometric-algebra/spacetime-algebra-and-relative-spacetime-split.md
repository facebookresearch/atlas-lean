# Spacetime Algebra Cl(1, 3) and the relative spacetime split

In the Spacetime Algebra $C\ell(1, 3)$ of Minkowski space, fixing an inertial timelike unit vector $\gamma_0$ induces an algebra isomorphism between the even subalgebra $C\ell^+(1, 3)$ and the $3$-dimensional Euclidean algebra $C\ell(3, 0)$ via the relative spatial bivectors $\sigma_k = \gamma_k \gamma_0$.

Let $\mathbb{R}^{1, 3}$ be four-dimensional Minkowski space with quadratic form $Q_{1,3}(x) = (x^0)^2 - (x^1)^2 - (x^2)^2 - (x^3)^2$ and orthonormal basis $\{\gamma_0, \gamma_1, \gamma_2, \gamma_3\}$ satisfying $\gamma_0^2 = +1$, $\gamma_k^2 = -1$ ($k = 1, 2, 3$), and $\gamma_\mu \gamma_\nu = -\gamma_\nu \gamma_\mu$ for $\mu \ne \nu$, with reciprocal frame $\gamma^0 = \gamma_0$ and $\gamma^k = -\gamma_k$. The $16$-dimensional real Clifford algebra $C\ell(1, 3)$ is **Hestenes's Spacetime Algebra (STA)**.

1. **Unit pseudoscalar:** The spacetime volume element $I = \gamma_0 \gamma_1 \gamma_2 \gamma_3$ satisfies $I^2 = -1$, commutes with every element of $C\ell^+(1, 3)$, and anticommutes with every odd element (in particular $I \gamma_\mu = -\gamma_\mu I$).
2. **Relative spatial basis and even-subalgebra isomorphism:** Given the inertial timelike unit vector $\gamma_0$, define the three timelike bivectors

$$
\sigma_k = \gamma_k \gamma_0 \in C\ell^{(2)}(1, 3) \subset C\ell^+(1, 3) \qquad (k = 1, 2, 3).
$$

Then $\sigma_k^2 = +1$, $\sigma_j \sigma_k = -\sigma_k \sigma_j$ ($j \ne k$), and $\sigma_1 \sigma_2 \sigma_3 = \gamma_0 \gamma_1 \gamma_2 \gamma_3 = I$. Consequently, sending $\sigma_k \mapsto e_k$ ($k = 1, 2, 3$) defines an observer-dependent algebra isomorphism

$$
C\ell^+(1, 3) \xrightarrow{\;\sim\;} C\ell(3, 0) \cong M_2(\mathbb{C})
$$

mapping the spacetime pseudoscalar $I = \sigma_1 \sigma_2 \sigma_3$ to the Euclidean pseudoscalar $e_1 e_2 e_3$.

3. **Spacetime split of vectors and bivectors:** Right-multiplication by $\gamma_0$ maps every spacetime vector $x = x^0 \gamma_0 + \sum_{k=1}^3 x^k \gamma_k$ to $x \gamma_0 = x^0 + \mathbf{x}$ with relative spatial vector $\mathbf{x} = \sum_{k=1}^3 x^k \sigma_k$, and splits any spacetime bivector $F \in C\ell^{(2)}(1, 3)$ uniquely into $F = \mathbf{E} + I \mathbf{B}$ with relative vectors $\mathbf{E}, \mathbf{B} \in \operatorname{span}_{\mathbb{R}}\{\sigma_1, \sigma_2, \sigma_3\}$.

## Depends on

- [Worked Cl(3, 0) capstone: even subalgebra isomorphism with the quaternions](../pin-spin-and-spin-c-groups/worked-cl30-even-subalgebra-quaternion-isomorphism.md)
- [The Lorentz group](../../lorentz-transformations/lorentz-group.md)

## Proof depends on

- [Worked Cl(3, 0) capstone: even subalgebra isomorphism with the quaternions](../pin-spin-and-spin-c-groups/worked-cl30-even-subalgebra-quaternion-isomorphism.md)
- [Low-dimensional isomorphism Spin^+(1, 3) ≅ SL(2, C)](../pin-spin-and-spin-c-groups/low-dimensional-isomorphism-spin13-sl2c.md)
- [The Lorentz group](../../lorentz-transformations/lorentz-group.md)

## Sources

- D. Hestenes, [*Space-Time Algebra*](https://doi.org/10.1007/978-3-319-18413-5), 2nd ed., Birkhäuser / Springer, 2015 (1st ed. 1966), Ch. 1 (Geometric Algebra).
- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 5, §§5.1–5.3 (pp. 127–142).
