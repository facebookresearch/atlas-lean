# Algebraic Bethe ansatz and Baxter's T–Q relation

Writing the XXX monodromy matrix as $T(u) = \begin{pmatrix} A(u) & B(u) \\ C(u) & D(u) \end{pmatrix}$, the off-diagonal creation operators $B(\lambda_j)$ build exact eigenstates of the transfer matrix $t(u) = A(u) + D(u)$ whose eigenvalues obey Baxter's $T$–$Q$ equation.

For the periodic spin-$1/2$ XXX chain of length $L \ge 1$, take the rational $R$-matrix $R(u) = u I + i P$ and site Lax operators $L_n(u) = (u - \frac{i}{2})I + i P_{0n}$ on $\mathbb{C}^2 \otimes \mathbb{C}^2$. Write the monodromy matrix $T(u) = L_L(u) \cdots L_1(u)$ as a $2 \times 2$ matrix over $\operatorname{End}((\mathbb{C}^2)^{\otimes L})$:

$$
T(u) = \begin{pmatrix} A(u) & B(u) \\ C(u) & D(u) \end{pmatrix}, \qquad t(u) = \operatorname{tr}_{\mathbb{C}^2} T(u) = A(u) + D(u).
$$

On the ferromagnetic pseudovacuum $|0\rangle = |\uparrow\rangle^{\otimes L}$, $T(u)$ is upper triangular: $C(u)|0\rangle = 0$, $A(u)|0\rangle = a(u)|0\rangle$, and $D(u)|0\rangle = d(u)|0\rangle$, with vacuum eigenvalues $a(u) = (u + \frac{i}{2})^L$ and $d(u) = (u - \frac{i}{2})^L$.

**Theorem (Faddeev–Takhtajan 1979; Baxter $T$–$Q$ relation).**

1. **Fundamental commutation relations:** From the global RTT relation $R_{12}(u - v) T_1(u) T_2(v) = T_2(v) T_1(u) R_{12}(u - v)$, $[B(u), B(v)] = 0$, and for $u \ne v$,

$$
A(u) B(v) = \frac{u - v - i}{u - v} B(v) A(u) + \frac{i}{u - v} B(u) A(v),
$$

$$
D(u) B(v) = \frac{u - v + i}{u - v} B(v) D(u) - \frac{i}{u - v} B(u) D(v).
$$

2. **Eigenstates and eigenvalue formula:** For pairwise distinct $\lambda_1, \dots, \lambda_M \in \mathbb{C} \setminus \{\pm i/2\}$, the **Bethe vector** $B(\lambda_1) \cdots B(\lambda_M)|0\rangle$ is an eigenstate of the entire commuting family $t(u) = A(u) + D(u)$ whenever all unwanted terms cancel, which holds if and only if the **Bethe equations**

$$
\frac{a(\lambda_k)}{d(\lambda_k)} = \left( \frac{\lambda_k + i/2}{\lambda_k - i/2} \right)^L = \prod_{\substack{j = 1 \\ j \ne k}}^M \frac{\lambda_k - \lambda_j + i}{\lambda_k - \lambda_j - i}, \qquad k = 1, \dots, M,
$$

are satisfied. Its transfer-matrix eigenvalue $\Lambda(u)$ is then

$$
\Lambda(u) = a(u) \prod_{j=1}^M \frac{u - \lambda_j - i}{u - \lambda_j} + d(u) \prod_{j=1}^M \frac{u - \lambda_j + i}{u - \lambda_j}.
$$

3. **Baxter's $T$–$Q$ relation:** Setting $Q(u) = \prod_{j=1}^M (u - \lambda_j)$, the eigenvalue $\Lambda(u)$ is a polynomial in $u$ satisfying Baxter's functional difference equation

$$
\Lambda(u)\, Q(u) = a(u)\, Q(u - i) + d(u)\, Q(u + i),
$$

and the Bethe equations are equivalent to the vanishing of the apparent simple poles of $\Lambda(u)$ at $u = \lambda_1, \dots, \lambda_M$.

## Depends on

- [RTT relation and commuting quantum transfer matrices](rtt-relation-and-commuting-transfer-matrices.md)
- [Coordinate Bethe ansatz for the XXX Heisenberg spin chain](coordinate-bethe-ansatz-for-xxx-heisenberg-chain.md)

## Proof depends on

- [RTT relation and commuting quantum transfer matrices](rtt-relation-and-commuting-transfer-matrices.md)

## Sources

- L. A. Takhtadzhan and L. D. Faddeev, "The quantum method of the inverse problem and the Heisenberg XYZ model", *Russian Mathematical Surveys* 34 (1979), 11–68. https://doi.org/10.1070/RM1979v034n05ABEH003909, §§2–3, Theorem 2 (algebraic Bethe ansatz commutation relations, unwanted-term cancellation, and transfer eigenvalues).
- V. E. Korepin, N. M. Bogoliubov and A. G. Izergin, *Quantum Inverse Scattering Method and Correlation Functions*, Cambridge Monographs on Mathematical Physics, Cambridge University Press, 1993. https://doi.org/10.1017/CBO9780511628832, Chapter VII, §§1–2 (algebraic Bethe ansatz for the XXX Heisenberg model).
- R. J. Baxter, *Exactly Solved Models in Statistical Mechanics*, Academic Press, 1982 (ISBN 978-0-12-083180-7; Dover reprint 2007, ISBN 978-0-486-46271-4), Chapter 9, §9.7 (Baxter's $T$–$Q$ equation).
