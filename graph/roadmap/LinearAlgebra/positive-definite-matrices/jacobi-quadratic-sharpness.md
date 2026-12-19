# Sharpness of the quadratic Jacobi comparison

For $d\ge2$, put $t=\sqrt d$ and let $U$
be the all-ones $d\times d$ matrix. The block diagonal matrix $K$ with blocks $tI+U$ and
$I-U/(d+t)$ is real symmetric positive definite. For the Jacobi diagonal $J_{ii}=1/\sqrt{K_{ii}}$,
the spectral condition number of $JKJ$ is $d+t-1$. The positive diagonal $D$ with entries
$1/\sqrt{d+t}$ on the first block and $1$ on the second attains condition number $t+1$; no
positive diagonal congruence of $K$ has a smaller condition number. Here the condition number
is the product of the Euclidean operator norms of a matrix and its inverse.

## Sources

- A. Jambulapati, J. Li, C. Musco, A. Sidford and K. Tian, *Fast and Near-Optimal Diagonal Preconditioning*, read in arXiv:2008.01722v2, §3, Proposition 3 and its proof, printed p. 8 (https://arxiv.org/pdf/2008.01722v2#page=10), for this family, the Jacobi value $d+\sqrt d-1$, and the $\Theta(\sqrt d)$ optimal condition number. The specified diagonal and its matching exact upper and lower bounds $1+\sqrt d$ are derived here.
- A. Jambulapati, J. Li, C. Musco, K. Shiragur, A. Sidford and K. Tian, *Structured Semidefinite Programming for Recovering Structured Preconditioners*, Advances in Neural Information Processing Systems 36 (2023), 16991–17007 (https://doi.org/10.52202/075280-0743), the merger of arXiv:2008.01722 with arXiv:1812.06295; its arXiv version, arXiv:2310.18265v1, Appendix C, Proposition 8 and its proof, printed p. 56 (https://arxiv.org/pdf/2310.18265v1#page=58), gives the same family, Jacobi value and asymptotic comparison.
