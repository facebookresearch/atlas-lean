# Convergence of preconditioned conjugate gradients

Let $A$ and $M$ be real symmetric
positive definite matrices of order $n\ge 1$. Given $b,x_0\in\mathbb R^n$, start with
$r_0=b-Ax_0$ and $p_0=M^{-1}r_0$. At a state $(x,r,p)$ set $z=M^{-1}r$,
$\alpha=(r^{\mathsf T}z)/(p^{\mathsf T}Ap)$, $r'=r-\alpha Ap$, $z'=M^{-1}r'$ and
$\beta=(r'^{\mathsf T}z')/(r^{\mathsf T}z)$. The next state is
$(x+\alpha p,r',z'+\beta p)$, with division by zero taken as zero.

Write $M=LL^{\mathsf T}$ with $L$ lower triangular and positive on its diagonal, and set
$B=L^{-1}AL^{-\mathsf T}$. For every $j$, $L^{\mathsf T}x_j$ equals the $j$-th ordinary
conjugate gradient iterate for $Bu=L^{-1}b$ starting from $L^{\mathsf T}x_0$.
All eigenvalues of $M^{-1}A$ are real and positive. Let $\kappa$ be the largest divided by the
smallest, $x^\star=A^{-1}b$, and $\|v\|_A=\sqrt{v^{\mathsf T}Av}$. Then
$\|x_j-x^\star\|_A\le 2((\sqrt\kappa-1)/(\sqrt\kappa+1))^j\|x_0-x^\star\|_A$ for every $j$.

## Sources

- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §9.2.1, (9.4) and Algorithms 9.1–9.2, pp. 276–278 (https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf#page=296), for the recurrence and change of variables up to termination.
- R. Barrett et al., *Templates for the Solution of Linear Systems*, 2nd ed., SIAM, 1994, §2.3.1, Fig. 2.5 and (2.12), pp. 13–14 (https://www.netlib.org/templates/templates.pdf#page=23), for the energy-error bound.
