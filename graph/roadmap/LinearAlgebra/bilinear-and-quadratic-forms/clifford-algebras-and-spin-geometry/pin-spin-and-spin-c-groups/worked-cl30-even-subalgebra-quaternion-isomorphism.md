# Worked Cl(3, 0) capstone: even subalgebra isomorphism with the quaternions

In the $8$-dimensional Euclidean Clifford algebra $C\ell(3, 0)$ with $e_i^2 = 1$, the unit pseudoscalar $I = e_{123}$ is central with $I^2 = -1$ and the even subalgebra $C\ell^+(3, 0)$ is isomorphic to Hamilton's quaternions $\mathbb{H}$ via $(e_{23}, e_{31}, e_{12}) \leftrightarrow (-i, -j, -k)$.

Let $C\ell(3, 0)$ be the real Clifford algebra of Euclidean $\mathbb{R}^3$ with orthonormal basis $\{e_1, e_2, e_3\}$ satisfying $e_1^2 = e_2^2 = e_3^2 = 1$ and $e_r e_s = -e_s e_r$ for $r \ne s$. Write $e_{rs} = e_r e_s$ and $I = e_1 e_2 e_3$.

1. **Basis and dimension:** The $2^3 = 8$ elements $\{1;\; e_1, e_2, e_3;\; e_{12}, e_{23}, e_{31};\; I = e_{123}\}$ form an $\mathbb{R}$-basis of $C\ell(3, 0)$, with even subalgebra $C\ell^+(3, 0) = \operatorname{span}_{\mathbb{R}}\{1, e_{23}, e_{31}, e_{12}\}$.
2. **Central pseudoscalar:** Direct multiplication verifies $I e_r = e_r I$ for $r \in \{1, 2, 3\}$ (so $I \in Z(C\ell(3, 0))$ and $Z(C\ell(3, 0)) = \mathbb{R} \oplus \mathbb{R} I \cong \mathbb{C}$) and

$$
I^2 = (e_1 e_2 e_3)(e_1 e_2 e_3) = -e_1^2 e_2^2 e_3^2 = -1.
$$

3. **Explicit quaternion isomorphism:** The three basis bivectors satisfy

$$
e_{23}^2 = e_{31}^2 = e_{12}^2 = -1, \qquad e_{23} e_{31} = -e_{12}, \qquad e_{31} e_{12} = -e_{23}, \qquad e_{12} e_{23} = -e_{31}, \qquad e_{23} e_{31} e_{12} = +1.
$$

Therefore the $\mathbb{R}$-linear map $\Phi : C\ell^+(3, 0) \to \mathbb{H}$ defined on the basis by

$$
\Phi(1) = 1, \qquad \Phi(e_{23}) = -i, \qquad \Phi(e_{31}) = -j, \qquad \Phi(e_{12}) = -k
$$

satisfies $\Phi(e_{23})\Phi(e_{31}) = (-i)(-j) = k = \Phi(-e_{12}) = \Phi(e_{23} e_{31})$ and all cyclic permutations, establishing an algebra isomorphism $C\ell^+(3, 0) \xrightarrow{\sim} \mathbb{H}$ that intertwines Clifford reversion $\tilde{x}$ on $C\ell^+(3, 0)$ with quaternion conjugation $\bar{q}$ on $\mathbb{H}$ (and $x\tilde{x} = |\Phi(x)|^2$).

## Depends on

- [Multivector grade projection in a Clifford algebra](../clifford-structure-and-classification/multivector-grade-projection.md)

## Proof depends on

- [Volume element and center of a nondegenerate Clifford algebra](../clifford-structure-and-classification/clifford-volume-element-and-center.md)

## Sources

- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 2, §2.4 (p. 29).
- P. Lounesto, [*Clifford Algebras and Spinors*](https://doi.org/10.1017/CBO9780511526022), 2nd ed., Cambridge University Press, 2001, Ch. 5 (pp. 67–79).
