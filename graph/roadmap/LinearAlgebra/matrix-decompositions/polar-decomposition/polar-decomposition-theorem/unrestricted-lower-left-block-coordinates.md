# Block polar coordinates for the special pseudo-orthogonal group

Let $p,q\geq 1$ and $J=\operatorname{diag}(-I_p,I_q)$. A special pseudo-orthogonal transformation is a real $(p+q)\times(p+q)$ matrix $g$ with $g^{\mathsf T}Jg=J$ and $\det g=1$ whose upper-left $p\times p$ block has positive determinant; these matrices form the group written $\mathrm{SO}(p,q)$ by Ungar. For a real $q\times p$ matrix $C$ put

$$S=(I_p+C^{\mathsf T}C)^{1/2},\qquad T=(I_q+CC^{\mathsf T})^{1/2},$$

using positive-definite square roots. A real $(p+q)\times(p+q)$ matrix $g$ is a special pseudo-orthogonal transformation if and only if

$$g=\begin{pmatrix}U&0\\0&I_q\end{pmatrix}\begin{pmatrix}S&C^{\mathsf T}\\ C&T\end{pmatrix}\begin{pmatrix}I_p&0\\0&V\end{pmatrix}$$

for some $U\in\mathrm{SO}(p)$, real $q\times p$ matrix $C$ and $V\in\mathrm{SO}(q)$, and then the triple $(U,C,V)$ is unique.

## Depends on

- [Polar decomposition of invertible real matrices](polar-decomposition-gl-real.md): its positive-definite symmetric factor is the square root used in the statement, and its orthogonal factor recovers $U$ and $V$ from the diagonal blocks.

## Proof depends on

- [Real singular value decomposition](../../singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md): the two square roots on paired singular directions.

## Sources

- A. A. Ungar, “Parametric realization of the Lorentz transformation group in pseudo-Euclidean spaces”, *Journal of Geometry and Symmetry in Physics* 38 (2015), 39–108, doi:10.7546/jgsp-38-2015-39-108. The refereed version of the preprint cited next. Locators are those of arXiv:1505.02301v1.
- A. A. Ungar, “Parametric realization of the Lorentz transformation group in pseudo-Euclidean spaces”, preprint arXiv:1505.02301v1 (2015), [Definition 7 and Theorem 8, formula (81), p. 13](https://arxiv.org/pdf/1505.02301v1#page=13), with the form $\operatorname{diag}(I_m,-I_n)$ in place of $J$, which defines the same group; Lemma 1, (53)–(54), p. 8, gives the identities $CS=TC$ and $C^{\mathsf T}T=SC^{\mathsf T}$.
- Frédéric Paulin, *Introduction aux groupes de Lie pour la physique*, 2023–2024, [Theorem 1.8 and Corollary 1.9, pp. 20–22](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_centrale.pdf#page=20), for the usual real polar decomposition and the topology of $O(p,q)$. The parametrisation above is Ungar’s formula for the positive component.
