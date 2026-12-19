# Worked Cl(3, 0) capstone: even subalgebra isomorphism with the quaternions

Let $C\ell(3, 0)$ be the real Clifford algebra of the quadratic form $x_1^2 + x_2^2 + x_3^2$ on $\mathbb{R}^3$, with standard generators $e_1, e_2, e_3$. Write $e_{rs} = e_r e_s$ and $I = e_1 e_2 e_3$. Then:

1. **Generators:** $e_r^2 = 1$ for each $r$, and $e_r e_s = -e_s e_r$ for $r \ne s$.
2. **Basis and even part:** $C\ell(3, 0)$ has dimension $8$, the eight elements $1, e_1, e_2, e_3, e_{12}, e_{23}, e_{31}, I$ form a real basis, and the even subalgebra $C\ell^+(3, 0)$ is $\operatorname{span}_{\mathbb{R}}\{1, e_{23}, e_{31}, e_{12}\}$.
3. **Center:** $I$ is central with $I^2 = -1$, and $z \mapsto \operatorname{Re} z + (\operatorname{Im} z)\, I$ is a real algebra isomorphism from $\mathbb{C}$ onto the center of $C\ell(3, 0)$.
4. **Bivectors:**

    $$
    e_{23}^2 = e_{31}^2 = e_{12}^2 = -1, \qquad e_{23} e_{31} = -e_{12}, \qquad e_{31} e_{12} = -e_{23}, \qquad e_{12} e_{23} = -e_{31}, \qquad e_{23} e_{31} e_{12} = 1.
    $$

5. **Quaternions:** there is a real algebra isomorphism $\Psi$ from Hamilton's quaternions $\mathbb{H}$ onto $C\ell^+(3, 0)$ with $\Psi(i) = -e_{23}$, $\Psi(j) = -e_{31}$ and $\Psi(k) = -e_{12}$, such that for every $q \in \mathbb{H}$ the Clifford reversion of $\Psi(q)$ is $\Psi(\bar q)$, and $\Psi(q)\,\widetilde{\Psi(q)} = |q|^2$.

## Sources

- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, §1.4, (1.23)–(1.28), pp. 9–10, and Ch. 2, §2.4 (p. 29). The basis, the center, the isomorphism and its compatibility with reversion are derived here.
- P. Lounesto, [*Clifford Algebras and Spinors*](https://doi.org/10.1017/CBO9780511526022), 2nd ed., Cambridge University Press, 2001, Ch. 5 (pp. 67–79).
