# Free sequential spectra and evaluation

Fix a Quillen endoadjunction $G\dashv U$ on a model category $C$ and an integer $n\ge 0$. Evaluation $\mathrm{Ev}_n$ sends a sequential $G$-spectrum $X$ to $X_n$. Its left adjoint $F_n:C\to\mathrm{Sp}^{\mathbb N}(C,G)$ is the free spectrum in degree $n$. For $A$ in $C$ its sequence of levels is

$$
(F_nA)_m=\begin{cases}0 & 0\le m<n,\\ G^{m-n}A & m\ge n,\end{cases}
$$

where $0$ is initial and $G^0$ is the identity functor. The bonds are the canonical maps of this sequence of iterates, with the unique maps from the initial object below degree $n$.

## Depends on

- [Sequential spectra for a Quillen endofunctor](spectra.md)
- [Adjunction between functors](../../../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)

## Sources

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://arxiv.org/pdf/math/0004051v3), *Journal of Pure and Applied Algebra* **165** (2001), 63–127; author version arXiv:math/0004051v3, Definition 1.2, p. 5.
