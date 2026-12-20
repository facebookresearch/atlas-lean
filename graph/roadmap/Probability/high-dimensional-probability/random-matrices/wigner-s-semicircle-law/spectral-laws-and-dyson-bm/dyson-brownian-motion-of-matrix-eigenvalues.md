# Eigenvalues of matrix Brownian motion follow Dyson Brownian motion

For $\beta \in \{1, 2\}$, the ordered eigenvalues of real symmetric or complex Hermitian matrix Brownian motion solve the Dyson Brownian motion SDE with parameter $\beta$.

Fix $N \ge 2$. For $\beta = 1$ (respectively $\beta = 2$), let $H(t) = H(0) + B^{\,\mathrm{sym}}(t)$ be real symmetric (respectively complex Hermitian) matrix Brownian motion with independent entry Brownian motions scaled so $\mathbb{E}[(B_{ij}(t))^2] = (1 + \delta_{ij}) t / N$ for $\beta = 1$ (or $\mathbb{E}[|B_{ij}(t)|^2] = t / N$ for $\beta = 2$). Then the ordered eigenvalue process $(\lambda_1(H(t)), \dots, \lambda_N(H(t)))_{t \ge 0}$ satisfies the Dyson Brownian motion SDE with parameter $\beta$.

## Depends on

- [Multidimensional Itô formula and covariation](../../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Dyson Brownian motion stochastic differential equation](dyson-brownian-motion-sde.md)

## Proof depends on

- [Multidimensional Itô formula and covariation](../../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Dyson Brownian motion stochastic differential equation](dyson-brownian-motion-sde.md)
- [Strong well-posedness and non-collision of Dyson Brownian motion](dyson-non-collision-and-matrix-brownian-motion.md)

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 4, Section 4.3, Theorem 4.3.2.
- L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes in Mathematics 28, American Mathematical Society (2017), [AMS](https://doi.org/10.1090/cln/028), Chapter 12, Section 12.1.
