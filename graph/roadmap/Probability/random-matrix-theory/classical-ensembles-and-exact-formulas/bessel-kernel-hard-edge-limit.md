# Bessel-kernel hard-edge limit of Laguerre ensembles

Near the hard edge zero, rescaled eigenvalues of Laguerre unitary ensembles converge to the determinantal point process with the Bessel kernel, whose gap probabilities are Fredholm determinants.

**Theorem (Forrester; Tracy and Widom).** Let $a\ge0$ be an integer, let $X$ be an $(n+a)\times n$ matrix of independent standard complex Gaussian entries ($E|X_{ij}|^2=1$), and let $0\le\lambda_1\le\dots\le\lambda_n$ be the eigenvalues of $W=X^*X$. Then the point process $\sum_j\delta_{4n\lambda_j}$ converges, in the sense of correlation functions and of gap probabilities, to the determinantal point process on $(0,\infty)$ with the Bessel kernel

$$
K_a(x,y)=\frac{J_a(\sqrt x)\,\sqrt y\,J_a'(\sqrt y)-\sqrt x\,J_a'(\sqrt x)\,J_a(\sqrt y)}{2(x-y)},\qquad K_a(x,x)=\tfrac14\big(J_a(\sqrt x)^2-J_{a+1}(\sqrt x)J_{a-1}(\sqrt x)\big),
$$

where $J_a$ is the Bessel function of the first kind. In particular $P(4n\lambda_1>s)\to\det(I-K_a)_{L^2(0,s)}$ for every $s>0$, and Tracy and Widom expressed this Fredholm determinant through a solution of a Painlevé III equation.

## Expansion

$W$ is a Laguerre unitary ensemble with weight $x^ae^{-x}$ whose eigenvalues form a determinantal process with kernel built from the Laguerre polynomials $L_k^{(a)}$. The Mehler-Heine asymptotics $\lim_nn^{-a}L_n^{(a)}\big(x/(4n)\big)=(x/4)^{-a/2}J_a(\sqrt x)$, uniform for $x$ in compact subsets of $[0,\infty)$ (at $x=0$ the right side is read as its limit $1/\Gamma(a+1)$), together with the Christoffel-Darboux formula, give pointwise and trace-class convergence of the rescaled kernels to $K_a$, hence convergence of correlation functions and Fredholm determinants. Pages needed: the Laguerre unitary ensemble as a determinantal process, the Mehler-Heine asymptotics and trace-norm convergence of kernels.

## Depends on

- [Continuum determinantal point process](../../point-processes/determinantal-spectral-processes/continuum-determinantal-point-process.md)
- [Fredholm determinant formula for gap probabilities of determinantal point processes](../../point-processes/determinantal-spectral-processes/fredholm-determinant-gap-probability.md)

## Proof depends on

- [Continuum determinantal point process](../../point-processes/determinantal-spectral-processes/continuum-determinantal-point-process.md)
- [Fredholm determinant formula for gap probabilities of determinantal point processes](../../point-processes/determinantal-spectral-processes/fredholm-determinant-gap-probability.md)

## Sources

- P. J. Forrester, The spectrum edge of random matrix ensembles, Nuclear Physics B 402(3) (1993), 709-728, hard-edge scaling, <https://doi.org/10.1016/0550-3213(93)90126-A>
- C. A. Tracy and H. Widom, Level spacing distributions and the Bessel kernel, Communications in Mathematical Physics 161 (1994), 289-309, main theorem, <https://doi.org/10.1007/BF02099779>
