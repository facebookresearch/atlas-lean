# Spectral entropy

For a state $\rho$ on the `n`-mode Fock space, with operator `ρ.op`,
apply the complex continuous functional calculus to `ρ.op` with the function
$f(z) = -\operatorname{Re} z \cdot \log(\operatorname{Re} z)$, viewed in `ℂ`, using the natural
logarithm and $0 \log 0 = 0$. The entropy is
$S(\rho) = \sum_{k \in \mathbb N^n} \operatorname{Re} f(\rho)[k,k]$, the sum over all occupations of
the real parts of the number-basis diagonal entries of the resulting operator $f(\rho)$, taken as
a totalized real sum (`0` if this diagonal is not summable). No finite-energy or summability
hypothesis is imposed.

## Sources

- [S. Guha, B. I. Erkmen and J. H. Shapiro, *The Entropy Photon-Number Inequality and its Consequences* (arXiv:0710.5666v2, Section II.B, note 8)](<https://arxiv.org/abs/0710.5666v2>), for the von Neumann entropy $S(\hat\rho) = -\mathrm{tr}[\hat\rho \ln \hat\rho]$, the Shannon entropy of the eigenvalues of $\hat\rho$. The functional-calculus form and the totalized diagonal sum are this definition's convention.
- [S. Guha, B. I. Erkmen and J. H. Shapiro, *The Entropy Photon-Number Inequality and its consequences* (2008 Information Theory and Applications Workshop, pp. 128–130) (not read; unverified)](<https://doi.org/10.1109/ITA.2008.4601037>).
