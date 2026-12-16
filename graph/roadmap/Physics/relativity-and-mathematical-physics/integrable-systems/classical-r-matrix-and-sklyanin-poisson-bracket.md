# Classical r-matrix and Sklyanin Poisson brackets

A skew-symmetric solution of the classical Yang–Baxter equation defines a Lie–Poisson or Sklyanin bracket on Lax matrices under which all spectral invariants Poisson-commute in involution.

Let $\mathfrak{g}$ be a finite-dimensional real or complex Lie algebra (for example $\mathfrak{gl}_N(\mathbb{C})$) with basis $\{T_a\}$, and let $r \in \mathfrak{g} \otimes \mathfrak{g}$ be a skew-symmetric tensor ($r_{21} = -r_{12}$, where subscripts index tensor factors in $\mathcal{U}(\mathfrak{g})^{\otimes 3}$). More generally, $r(u)$ may depend meromorphically on a spectral parameter $u \in \mathbb{C}$ with $r_{21}(-u) = -r_{12}(u)$.

The **classical Yang–Baxter equation (CYBE)** is

$$
[r_{12}(u - v),\, r_{13}(u)] + [r_{12}(u - v),\, r_{23}(v)] + [r_{13}(u),\, r_{23}(v)] = 0.
$$

For a matrix-valued phase-space function $L(u) \in M_N$, write $L_1(u) = L(u) \otimes I$ and $L_2(v) = I \otimes L(v)$ and denote by $\{L_1(u), L_2(v)\}$ the $N^2 \times N^2$ matrix of pairwise Poisson brackets of matrix entries.

**Theorem (Sklyanin 1979; Semenov-Tian-Shansky 1983).**

1. **Jacobi identity from CYBE:** If $r(u)$ is skew-symmetric and solves the CYBE (or the modified CYBE for a constant $r$-matrix on a Lie algebra), then the **linear Sklyanin bracket** and the **quadratic Sklyanin bracket**

$$
\{L_1(u), L_2(v)\} = [r_{12}(u - v),\, L_1(u) + L_2(v)], \qquad \{L_1(u), L_2(v)\} = [r_{12}(u - v),\, L_1(u) L_2(v)]
$$

both satisfy skew-symmetry, the Leibniz rule, and the Jacobi identity, defining Poisson structures on Lax matrices.
2. **Involution of spectral invariants:** Under either bracket (in fact under any bracket of the form $\{L_1, L_2\} = [r_{12}, L_1] - [r_{21}, L_2]$ or $[r_{12}, L_1 L_2]$), all trace invariants Poisson-commute for every $k, l \ge 1$ and $u, v$:

$$
\left\{ \operatorname{tr}(L(u)^k),\; \operatorname{tr}(L(v)^l) \right\} = 0.
$$

When $n$ functionally independent spectral invariants exist on a $2n$-dimensional symplectic leaf, this produces a Liouville-integrable Hamiltonian system.

## Depends on

- [Lax pairs and isospectral evolution](lax-pair-and-isospectral-flow.md)
- [Standard Poisson bracket on $\mathbb{R}^{2n}$](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/liouville-arnold-theorem/poisson-bracket.md)
- [Liouville–Arnold theorem](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/liouville-arnold-theorem/liouville-arnold.md)

## Proof depends on

- [Lax pairs and isospectral evolution](lax-pair-and-isospectral-flow.md)

## Sources

- M. A. Semenov-Tian-Shansky, "What is a classical $r$-matrix?", *Functional Analysis and Its Applications* 17 (1983), 259–272. https://doi.org/10.1007/BF01076717, Theorems 1–3 (classical $r$-matrix, modified CYBE, and involution of spectral invariants).
- O. Babelon, D. Bernard and M. Talon, *Introduction to Classical Integrable Systems*, Cambridge Monographs on Mathematical Physics, Cambridge University Press, 2003. https://doi.org/10.1017/CBO9780511535024, Chapter 4, §§4.1–4.3, Theorem 4.1 (classical Yang–Baxter equation and Sklyanin brackets).
- L. D. Faddeev and L. A. Takhtajan, *Hamiltonian Methods in the Theory of Solitons*, Classics in Mathematics, Springer, 1987. https://doi.org/10.1007/978-3-540-69969-9, Part One, Chapter III, §1 (classical $r$-matrix method for integrable models).
