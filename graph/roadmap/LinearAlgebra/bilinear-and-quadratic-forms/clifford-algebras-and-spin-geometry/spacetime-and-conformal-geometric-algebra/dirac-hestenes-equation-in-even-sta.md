# Dirac–Hestenes equation in the even Spacetime Algebra

Fixing the standard Dirac representation and reference spinor gives an exact equivalence between the complex four-component Dirac equation and the real Dirac–Hestenes equation $\nabla \psi I \sigma_3 - e A \psi = m \psi \gamma_0$ in $C\ell^+(1, 3)$, replacing $i$ by right-multiplication with $I\sigma_3 = \gamma_2 \gamma_1$.

Let $U \subseteq \mathbb{R}^{1, 3}$ be open, let $m \in \mathbb{R}$ (mass) and $e \in \mathbb{R}$ (charge) in natural units $\hbar = c = 1$, and let $A = A^\mu \gamma_\mu : U \to \mathbb{R}^{1, 3}$ be a continuous electromagnetic $4$-potential. Let $\gamma_0, \gamma_1, \gamma_2, \gamma_3$ be the orthonormal frame of $C\ell(1, 3)$ ($\gamma_0^2 = +1$, $\gamma_k^2 = -1$), $\sigma_3 = \gamma_3 \gamma_0$, and $I = \gamma_0 \gamma_1 \gamma_2 \gamma_3$, so that the spin bivector satisfies $I \sigma_3 = \gamma_2 \gamma_1$ and $(I \sigma_3)^2 = -1$.

Fix the standard $4 \times 4$ complex Dirac matrix representation $M : C\ell(1, 3) \to M_4(\mathbb{C})$ (with $M(\gamma_0) = \operatorname{diag}(1, 1, -1, -1)$ and $M(\gamma_k) = \begin{pmatrix} 0 & s_k \\ -s_k & 0 \end{pmatrix}$ for the Pauli matrices $s_1, s_2, s_3$) and the reference column spinor $u_0 = (1, 0, 0, 0)^{\mathsf{T}} \in \mathbb{C}^4$, which satisfies $M(\gamma_0) u_0 = u_0$ and $M(I \sigma_3) u_0 = M(\gamma_2 \gamma_1) u_0 = i u_0$.

**Theorem (Dirac–Hestenes equivalence).**

1. **Real-linear isomorphism of spinor spaces:** The map $\Phi : C\ell^+(1, 3) \to \mathbb{C}^4$, $\Phi(\psi) = M(\psi) u_0$, is an $\mathbb{R}$-linear bijection intertwining left multiplication by $C\ell^+(1, 3)$ and identifying right multiplication $\psi \mapsto \psi I \sigma_3$ with scalar multiplication $\Psi \mapsto i \Psi$ in $\mathbb{C}^4$.
2. **Equivalence of Dirac equations:** A $C^1$ even multivector field $\psi : U \to C\ell^+(1, 3)$ solves the **Dirac–Hestenes equation**

$$
\nabla \psi\, I \sigma_3 - e A \psi = m \psi \gamma_0
$$

if and only if $\Psi = \Phi(\psi) : U \to \mathbb{C}^4$ solves the complex matrix Dirac equation

$$
\bigl(i \gamma^\mu \partial_\mu - e \gamma^\mu A_\mu - m\bigr)\Psi = 0.
$$

## Sources

- D. Hestenes, [*Real spinor fields*](https://doi.org/10.1063/1.1705279), Journal of Mathematical Physics 8 (1967), 798–808, §§2, 4–5, 7–8, equations (2.3)–(2.6), (4.13), (5.1), (7.1)–(7.2) and (8.10), for the spin bivector and the relation between even and matrix spinors. The isomorphism $\Phi$ and the pointwise equivalence above are derived here; Hestenes's equation (5.1) is the equation above with $m$ and $e$ replaced by $-m$ and $-e$.
- D. Hestenes, [*Space-Time Algebra*](https://doi.org/10.1007/978-3-319-18413-5), 2nd ed., Birkhäuser / Springer, 2015, Ch. 3 (Dirac Fields).
- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 8, §§8.2–8.3 (pp. 278–287).
- P. Lounesto, [*Clifford Algebras and Spinors*](https://doi.org/10.1017/CBO9780511526022), 2nd ed., Cambridge University Press, 2001, Ch. 10 (pp. 135–151).
