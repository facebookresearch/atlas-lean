# Low-dimensional isomorphisms Spin(5) ≅ Sp(2) and Spin(6) ≅ SU(4)

In dimensions $5$ and $6$, the even Clifford algebras $C\ell^+(5, 0) \cong M_2(\mathbb{H})$ and $C\ell^+(6, 0) \cong M_4(\mathbb{C})$ yield the exceptional compact Lie group isomorphisms $\mathrm{Spin}(5) \cong \mathrm{Sp}(2)$ and $\mathrm{Spin}(6) \cong \mathrm{SU}(4)$.

1. **Dimension $5$: $\mathrm{Spin}(5) \cong \mathrm{Sp}(2)$.** By the even-subalgebra reduction, $C\ell^+(5, 0) \cong C\ell(0, 4) \cong M_2(\mathbb{H})$, with Clifford reversion corresponding to quaternionic conjugate transpose $A \mapsto A^* = \bar{A}^{\mathsf{T}}$. Because $n = 5 \le 5$, $\mathrm{Spin}(5) = \{x \in C\ell^+(5, 0) : x \tilde{x} = 1\}$ maps isomorphically onto the compact symplectic group

$$
\mathrm{Spin}(5) \xrightarrow{\;\sim\;} \mathrm{Sp}(2) = \{A \in M_2(\mathbb{H}) : A^* A = I_2\}.
$$

The vector representation $\mathbb{R}^5$ is realized as the $5$-dimensional real space of traceless quaternionic Hermitian matrices $X = \begin{pmatrix} r & q \\ \bar{q} & -r \end{pmatrix}$ ($r \in \mathbb{R}$, $q \in \mathbb{H}$) with positive-definite quadratic form $Q(X) = \frac{1}{2}\operatorname{tr}(X^2) = r^2 + |q|^2$, on which $\mathrm{Sp}(2)$ acts by $X \mapsto A X A^*$.

2. **Dimension $6$: $\mathrm{Spin}(6) \cong \mathrm{SU}(4)$.** By the even-subalgebra reduction, $C\ell^+(6, 0) \cong C\ell(0, 5) \cong M_4(\mathbb{C})$, with reversion corresponding to Hermitian adjoint $A \mapsto A^\dagger$. The full unit-norm subgroup $\{x \in C\ell^+(6, 0) : x \tilde{x} = 1\}$ corresponds to $\mathrm{U}(4)$ (dimension $16$), whereas the additional Lipschitz condition $x \mathbb{R}^6 x^{-1} = \mathbb{R}^6$ cuts out the $15$-dimensional special unitary subgroup $\det(A) = 1$, giving a Lie group isomorphism

$$
\mathrm{Spin}(6) \xrightarrow{\;\sim\;} \mathrm{SU}(4).
$$

Equivalently, $\mathrm{SU}(4)$ acts naturally on the $6$-dimensional complex exterior power $\Lambda^2(\mathbb{C}^4)$ preserving the real $6$-dimensional subspace fixed by the antilinear involution $\tau(\omega) = \overline{\star_{\mathbb{C}} \omega}$ (where $\star_{\mathbb{C}}$ is the complex-linear Hodge star on $\Lambda^2(\mathbb{C}^4)$ determined by the standard volume form $e_1 \wedge e_2 \wedge e_3 \wedge e_4$) and its Euclidean metric, inducing the double cover $\mathrm{SU}(4) \twoheadrightarrow \mathrm{SO}(6)$ with kernel $\{\pm I_4\}$.

## Depends on

- [Pin, Spin, reduced Spin, and Spin-c groups](pin-spin-and-spinc-groups-definitions.md)

## Proof depends on

- [Exact double-cover sequences for Pin, Spin, and reduced Spin groups](pin-and-spin-double-cover-exact-sequences.md)
- [Atiyah–Bott–Shapiro classification of real and complex Clifford algebras](../clifford-structure-and-classification/atiyah-bott-shapiro-classification-table.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. I (pp. 7–76).
- I. R. Porteous, [*Clifford Algebras and the Classical Groups*](https://doi.org/10.1017/CBO9780511470912), Cambridge University Press, 1995, Ch. 16 (pp. 140–147) and Ch. 17 (pp. 148–166).
- P. Lounesto, [*Clifford Algebras and Spinors*](https://doi.org/10.1017/CBO9780511526022), 2nd ed., Cambridge University Press, 2001, Ch. 17 (pp. 219–230).
