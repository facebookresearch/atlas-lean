
# The spectral radius of a matrix of moment generating functions is convex

Let $X_{n n'}$ ($n, n' = 1, \dots, N$) be real random variables with moment generating functions $\psi_{n n'}(z) = \mathbb E\bigl[e^{z X_{n n'}}\bigr]$, and let

$$I = \{z \in \mathbb R : \psi_{n n'}(z) < \infty \text{ for all } n, n'\},$$

a convex set containing $0$. For constants $c_{n n'} \ge 0$ and $z \in I$, let $A(z)$ be the $N \times N$ matrix with entries $a_{n n'}(z) = c_{n n'}\, \psi_{n n'}(z)$. Then the spectral radius $z \mapsto \rho(A(z))$ is a convex function on $I$.

## Expansion

Statement prerequisites:

None: the statement is about a matrix of real functions; it uses no other page of the graph.

Proof prerequisites:

- [Spectral radius formula in a complex Banach algebra](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/spectral-radius-formula.md): a proof prerequisite, applied to the $N \times N$ complex matrices with the operator norm $\|\cdot\|_\infty$ induced by the maximum norm, the maximum row sum of absolute values.

The proof is not yet broken down into graph pages; it needs the following (proof obligations). Call a function on $I$ *log-convex* if it is positive and its logarithm is convex.

- each entry $c_{n n'}\, \psi_{n n'}$ is identically $0$ (when $c_{n n'} = 0$) or positive and log-convex on $I$, by Hölder's inequality; so the zero pattern of $A(z)$, and hence of every power $A(z)^n$, does not depend on $z \in I$ (proof obligation);
- if $A(z)$ is nilpotent for one $z$, it is nilpotent for every $z$, so $\rho(A(z)) = 0$ on $I$, which is convex; otherwise $\|A(z)^n\|_\infty > 0$ for every $n$ and $z$ (proof obligation);
- sums and products of log-convex functions are log-convex, so every entry of $A(z)^n$ is identically $0$ or log-convex; the maximum row sum $\|A(z)^n\|_\infty$ is a maximum of finitely many such sums, and a maximum of log-convex functions is log-convex because $\log \max = \max \log$; so $\tfrac1n \log \|A(z)^n\|_\infty$ is convex (proof obligation);
- by the spectral radius formula, $\log \rho(A(z)) = \lim_n \tfrac1n \log \|A(z)^n\|_\infty$; a pointwise limit of convex functions is convex, so $\rho(A(z)) = \exp \log \rho(A(z))$ is log-convex, hence convex (proof obligation).

This is Kingman's argument specialized to this matrix; it does not use Kingman's theorem as a separate result.

## Sources
- B. K. Beare and A. A. Toda, "Determination of Pareto exponents in economic models driven by Markov multiplicative processes", *Econometrica* 90(4):1811–1833, 2022, <https://doi.org/10.3982/ECTA17984> (version read: the typeset journal article): Section 4, p. 1816, the definition of $I$ and of $A(z)$ in (9); Appendix A, p. 1823, the proof of Proposition 1, which concludes from Kingman's result that $\rho(A(z))$ is convex on $I$ because each entry of $A(z)$ is a nonnegative multiple of a moment generating function finite on $I$.
- J. F. C. Kingman, "A convexity property of positive matrices", *The Quarterly Journal of Mathematics* 12(1):283–284, 1961, <https://doi.org/10.1093/qmath/12.1.283> (not read; cited through the source above).
