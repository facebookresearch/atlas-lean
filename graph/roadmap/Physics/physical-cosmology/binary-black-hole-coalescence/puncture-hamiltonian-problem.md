# Brandt–Brügmann puncture Hamiltonian problem

Fix an integer $N\ge 1$, pairwise distinct points $p_1,\ldots,p_N\in\mathbb R^3$, positive bare mass parameters $m_1,\ldots,m_N$, and vectors $P_i,S_i\in\mathbb R^3$ for $1\le i\le N$. On $U=\mathbb R^3\setminus\{p_1,\ldots,p_N\}$ put $A=\sum_{i=1}^N A_{p_i,P_i,S_i}$, the sum of the corresponding Bowen–York tensors. With the Euclidean norm and tensor contraction, set

$$
q(x)=\sum_{i=1}^N\frac{m_i}{2|x-p_i|},\qquad \alpha=q^{-1},\qquad \beta=\frac18\alpha^7 A^{ab}A_{ab}.
$$

Set $\alpha(p_i)=\beta(p_i)=0$ at every puncture. The puncture Hamiltonian problem is to find a real $u\in C^2(\mathbb R^3)$ with $1+\alpha u>0$ satisfying

$$
\Delta_\delta u+\beta(1+\alpha u)^{-7}=0\quad\text{on }\mathbb R^3,\qquad u(x)-1=O(|x|^{-1})\quad\text{as }|x|\to\infty.
$$

The conformal factor on the physical slice $U$ is $\psi=q+u$. The equation for $u$ is imposed at the punctures as well as off them; there are no separate inner boundary data.

## Depends on

- [Maximal conformally flat vacuum constraint system](maximal-vacuum-conformal-constraints.md)
- [Bowen–York conformal extrinsic curvature](bowen-york-conformal-curvature.md)

## Proof depends on

None.

## Sources

- S. Brandt and B. Brügmann, "A Simple Construction of Initial Data for Multiple Black Holes", Physical Review Letters 78 (1997), 3606–3609, doi:10.1103/PhysRevLett.78.3606, arXiv:gr-qc/9703066v2, p. 2, Eqs. (7)–(10) and the boundary conditions and puncture regularity immediately following them.
