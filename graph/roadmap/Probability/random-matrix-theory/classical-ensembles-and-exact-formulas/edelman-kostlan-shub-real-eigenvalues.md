# Edelman-Kostlan-Shub expected number of real eigenvalues

A square matrix with independent standard real Gaussian entries has, on average, about sqrt(2n/pi) real eigenvalues, given exactly by a finite double-factorial sum, and the rescaled real eigenvalues are asymptotically uniform on [-1,1].

**Theorem (Edelman, Kostlan and Shub).** Let $G_n$ be an $n\times n$ matrix with independent standard real Gaussian entries and let $E_n$ be the expected number of real eigenvalues of $G_n$. Then

$$
E_n=\sqrt2\sum_{k=0}^{n/2-1}\frac{(4k-1)!!}{(4k)!!}\quad(n\ \text{even}),\qquad E_n=1+\sqrt2\sum_{k=1}^{(n-1)/2}\frac{(4k-3)!!}{(4k-2)!!}\quad(n\ \text{odd}),
$$

with $(-1)!!=0!!=1$, and

$$
E_n=\sqrt{\frac{2n}{\pi}}+\frac12+O\big(n^{-1/2}\big)\qquad(n\to\infty).
$$

Moreover, if $\rho_n$ denotes the density of the expected counting measure of real eigenvalues of $G_n/\sqrt n$, then $\rho_n(x)/E_n\to\frac12\mathbf 1_{[-1,1]}(x)$ for every $x\ne\pm1$, so the normalized expected counting measures of the real eigenvalues of $G_n/\sqrt n$ converge to the uniform law on $[-1,1]$.

## Expansion

Let $\rho_n^{\mathrm{u}}$ be the density of the expected counting measure of real eigenvalues of the unscaled matrix $G_n$, so that $\rho_n(x)=\sqrt n\,\rho_n^{\mathrm{u}}(\sqrt n\,x)$. Edelman, Kostlan and Shub compute $\rho_n^{\mathrm{u}}$ through the real Schur parametrization $G=Q\begin{pmatrix}\lambda&w^\top\\0&G_1\end{pmatrix}Q^\top$, where $Q$ is a real orthogonal (Householder) matrix whose first column is a unit eigenvector for the real eigenvalue $\lambda$: the Jacobian of this real change of variables is $|\det(G_1-\lambda I)|$, so integrating out $Q$, $w$ and the $(n-1)\times(n-1)$ Gaussian block reduces $\rho_n^{\mathrm{u}}(\lambda)$ to $E|\det(G_1-\lambda I)|$ times a Gaussian factor, and the authors evaluate this shifted-determinant expectation in closed form via incomplete gamma functions. Integrating over $\lambda$ gives the double-factorial sums, Stirling's formula gives the asymptotics, and the uniform limit of $\rho_n/E_n$ follows from the pointwise asymptotics of the incomplete gamma ratio. (The complex Schur triangularization is only an analogy: it does not provide real orthogonal coordinates.) Pages needed: the real Schur parametrization with its Jacobian, and the closed form of $E|\det(G_1-\lambda I)|$ for a real Gaussian matrix.

## Depends on

None.

## Proof depends on

- [Standard Gaussian measure via its density](../../distributions/continuous/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)

## Sources

- A. Edelman, E. Kostlan and M. Shub, How many eigenvalues of a random matrix are real?, Journal of the American Mathematical Society 7(1) (1994), 247-267, Sections 4-5 (expected number and density of real eigenvalues), <https://doi.org/10.1090/S0894-0347-1994-1231689-0>
