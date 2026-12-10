# Low-dimensional isomorphism Spin^+(1, 3) ≅ SL(2, C)

For four-dimensional Minkowski space $\mathbb{R}^{1, 3}$, the even Clifford algebra $C\ell^+(1, 3) \cong M_2(\mathbb{C})$ identifies the Clifford reversion norm with the complex determinant and restricts to the Lie group isomorphism $\mathrm{Spin}^+(1, 3) \xrightarrow{\sim} \mathrm{SL}(2, \mathbb{C})$ covering the proper orthochronous Lorentz group.

Let $C\ell(1, 3)$ be the real Clifford algebra of Minkowski space $\mathbb{R}^{1, 3}$ with orthonormal basis $\{\gamma_0, \gamma_1, \gamma_2, \gamma_3\}$ satisfying $\gamma_0^2 = +1$ and $\gamma_k^2 = -1$ ($k = 1, 2, 3$). Set $\sigma_k = \gamma_k \gamma_0 \in C\ell^+(1, 3)$ and $I = \gamma_0 \gamma_1 \gamma_2 \gamma_3 = \sigma_1 \sigma_2 \sigma_3$.

1. **Matrix identification of $C\ell^+(1, 3)$:** Because $\sigma_k^2 = +1$, $\sigma_j \sigma_k = -\sigma_k \sigma_j$ ($j \ne k$), and $I^2 = -1$ is central in $C\ell^+(1, 3)$, mapping $I \mapsto i I_2$ and $\sigma_1, \sigma_2, \sigma_3$ to the three Pauli matrices produces an $\mathbb{R}$-algebra isomorphism $C\ell^+(1, 3) \xrightarrow{\sim} M_2(\mathbb{C})$ under which reversion $x \mapsto \tilde{x}$ corresponds to the classical $2 \times 2$ matrix adjugate $A \mapsto \operatorname{adj}(A) = \begin{pmatrix} d & -b \\ -c & a \end{pmatrix}$ and $x \tilde{x} = \det(A)\, I_2$.
2. **Lie group isomorphism and Lorentz double cover:** Because $p + q = 4 \le 5$, the unit-norm subgroup $\{x \in C\ell^+(1, 3) : x \tilde{x} = 1\}$ coincides with $\mathrm{Spin}^+(1, 3)$, so this matrix identification restricts to a Lie group isomorphism

$$
\mathrm{Spin}^+(1, 3) \xrightarrow{\;\sim\;} \mathrm{SL}(2, \mathbb{C}).
$$

Under the identification of Minkowski space $\mathbb{R}^{1, 3}$ with $2 \times 2$ Hermitian matrices $H(x) = x^0 I_2 + x^1 \sigma_1 + x^2 \sigma_2 + x^3 \sigma_3$ (whose determinant is $\det H(x) = (x^0)^2 - (x^1)^2 - (x^2)^2 - (x^3)^2 = Q_{1,3}(x)$), for a suitable choice of the isomorphism $C\ell^+(1, 3) \cong M_2(\mathbb{C})$, the double cover $\widetilde{\operatorname{Ad}} : \mathrm{Spin}^+(1, 3) \twoheadrightarrow \mathrm{SO}^+(1, 3)$ corresponds to the standard spinor action $A \mapsto (H \mapsto A H A^\dagger)$ with kernel $\{\pm I_2\}$.

## Depends on

- [Pin, Spin, reduced Spin, and Spin-c groups](pin-spin-and-spinc-groups-definitions.md)
- [The Lorentz group](../../lorentz-transformations/lorentz-group.md)
- [The positive Lorentz group](../../lorentz-transformations/positive-lorentz-group.md)

## Proof depends on

- [Exact double-cover sequences for Pin, Spin, and reduced Spin groups](pin-and-spin-double-cover-exact-sequences.md)
- [Atiyah–Bott–Shapiro classification of real and complex Clifford algebras](../clifford-structure-and-classification/atiyah-bott-shapiro-classification-table.md)
- [The positive Lorentz group](../../lorentz-transformations/positive-lorentz-group.md)
- [Lorentz transformations act on the celestial sphere by Möbius maps](../../../../Physics/relativity-and-mathematical-physics/lorentz-spinors-and-celestial-sphere/celestial-sphere-mobius.md)

## Sources

- P. Lounesto, [*Clifford Algebras and Spinors*](https://doi.org/10.1017/CBO9780511526022), 2nd ed., Cambridge University Press, 2001, Ch. 9 (pp. 118–134) and Ch. 17 (pp. 219–230).
- I. R. Porteous, [*Clifford Algebras and the Classical Groups*](https://doi.org/10.1017/CBO9780511470912), Cambridge University Press, 1995, Ch. 16 (pp. 140–147) and Ch. 18 (pp. 167–177).
- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 5, §§5.3–5.4 (pp. 138–149).
