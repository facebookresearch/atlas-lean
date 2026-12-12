# Product formulas for the lower joint spectral radius

Let $\Gamma$ be a finite nonempty set of $d\times d$ matrices over $\mathbb Z_{\max}$, with $d\ge 1$. Its lower joint spectral radius has the following two expressions, where $\rho(M)$ is the spectral radius of a single matrix and $\|M\|_\infty$ is its largest entry:

$$
\begin{aligned}
\rho(\Gamma)
 &= \lim_{\ell\to\infty}\min_{M_1,\ldots,M_\ell\in\Gamma}
       \frac{\|M_1\cdots M_\ell\|_\infty}{\ell} \\
 &= \inf_{\ell\ge1,\;M_1,\ldots,M_\ell\in\Gamma}
       \frac{\rho(M_1\cdots M_\ell)}{\ell}.
\end{aligned}
$$

## Depends on

- [Lower joint spectral radius of tropical matrices](lower-joint-spectral-radius.md)
- [Spectral radius of a tropical matrix](tropical-matrix-spectral-radius.md)

## Proof depends on

- [Fekete's lemma with a general normalization](../../../../../StatisticalMechanics/random-cluster-model/free-energy-of-the-random-cluster-model/fkl-tendsto-div-of-subadditive.md)

## Expansion

For (1), separate the subadditivity of the minima of the largest entries from the use of Fekete's lemma. The linked real-valued lemma does not cover a product whose largest entry is $-\infty$. For (2), isolate the single-matrix power formula $\rho(M)=\lim_{n\to\infty}\|M^n\|_\infty/n$ used in the source.

## Sources

- L. Daviaud, P. Guillon and G. Merlet, “[Comparison of Max-Plus Automata and Joint Spectral Radius of Tropical Matrices](https://doi.org/10.4230/LIPIcs.MFCS.2017.19)”, *MFCS 2017*, LIPIcs 83, article 19, §4.1, Lemma 6, p. 19:8, equations (1) and (2), for finite nonempty families; §2.1, p. 19:3.
