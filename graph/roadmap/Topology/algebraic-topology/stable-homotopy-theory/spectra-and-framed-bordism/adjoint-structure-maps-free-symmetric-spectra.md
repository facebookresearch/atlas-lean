# Adjoint structure maps via free symmetric spectra

**Lemma (Hovey–Shipley–Smith, Remark 2.2.12).** Let $X$ be a symmetric spectrum of pointed simplicial sets, with structure maps $\sigma_n\colon S^1\wedge X_n\to X_{n+1}$ for $n\geq 0$. Here $S^1$ is the simplicial circle and $S^0$ is the pointed zero-sphere. Write $\operatorname{Sp}^{\Sigma}$ for the category of symmetric spectra and $F_n$ for the left adjoint to evaluation at level $n$. Let $\lambda\colon F_1S^1\to F_0S^0$ be the map adjoint to the identity of $S^1=(F_0S^0)_1$.

Precomposition by $\lambda\wedge F_nS^0\colon F_{n+1}S^1\to F_nS^0$ induces a map of pointed simplicial mapping objects

$$
\operatorname{Map}_{\operatorname{Sp}^{\Sigma}}(F_nS^0,X)\longrightarrow \operatorname{Map}_{\operatorname{Sp}^{\Sigma}}(F_{n+1}S^1,X).
$$

Under the free–evaluation identifications, this is the adjoint $X_n\to\operatorname{Map}_*(S^1,X_{n+1})$ of $\sigma_n$, where $\operatorname{Map}_*$ denotes the pointed simplicial mapping object of pointed simplicial sets.

Proposition 2.2.6(1) identifies the two smash products in $\lambda\wedge F_nS^0$ with the indicated free spectra. Proposition 2.2.6(3) identifies maps from $F_nS^0$ with $X_n$ and maps from $F_{n+1}S^1$ with $\operatorname{Map}_*(S^1,X_{n+1})$. Remark 2.2.12 identifies precomposition under these identifications with the adjoint of the structure map.

## Depends on

- [The category of spectra](../spectra.md)
- [Suspension spectra](../suspension-spectra.md)

## Sources

- M. Hovey, B. Shipley, and J. Smith, [“Symmetric spectra”](https://doi.org/10.1090/S0894-0347-99-00320-3), *Journal of the American Mathematical Society* **13** (2000), 149–208, §2.2, Definition 2.2.5, Proposition 2.2.6(1), (3), and Remark 2.2.12 ([arXiv manuscript](https://arxiv.org/pdf/math/9801077), pp. 16–18).
