# Exact displacement correction for a bar with stiff interior point springs

Fix $0=x_0<x_1<\cdots<x_m<x_{m+1}=1$ with $m\ge1$ and positive weights $w_1,\ldots,w_m$. A unit-stiffness bar is fixed at both ends, with a spring of stiffness $\alpha w_j$ at each interior node. For real $f\in L^2(0,1)$ and $\alpha\ge0$, let $R_\alpha f=u$ be the displacement in $H^1_0(0,1)$ satisfying

$$
 \int_0^1 u'v'\,dx+\alpha\sum_{j=1}^m w_j u(x_j)v(x_j)=\int_0^1 fv\,dx\qquad(v\in H^1_0(0,1)).
$$

Let $R_D$ instead impose zero displacement at *every* node, i.e. take the direct sum of the interval Dirichlet inverses on the mesh cells. Define $H:\mathbb R^m\to L^2(0,1)$ by $Hd=\sum_j d_j h_j$, where $h_j$ is the continuous piecewise affine nodal hat. Set $K_{ij}=\int h_i'h_j'$, $W=\operatorname{diag}(w_j)$ and use $H^*$ for the Euclidean-to-$L^2$ map's adjoint. Then the following is an exact correction of rank $m$, not a finite-element approximation:

$$
 R_\alpha-R_D=H(K+\alpha W)^{-1}H^*,\qquad
 \lim_{\alpha\to\infty}\alpha(R_\alpha-R_D)=HW^{-1}H^*\quad\text{in operator norm on }L^2.
$$

For one spring of stiffness $\alpha$ at $c\in(0,1)$, the exact norm is $c(1-c)/[3(1+\alpha c(1-c))]$. Thus its first-order coefficient is $1/3$ for every fixed interior position.

## Depends on

- [Elements of H¹₀(0, 1) as primitives of square-integrable derivatives](../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/weak-h10.md): point values refer to the absolutely continuous zero-endpoint representative of the displacement. Testing with functions that vanish at all nodes gives the disconnected Dirichlet problem.
- [Hat function of a mesh node](../../../Analysis/numerical-analysis/finite-element-method-in-one-dimension/hat.md): $h_j(x_i)=\delta_{ij}$, including zero values at both ends, and $h_j$ is linear on each mesh cell.
- [Assembled stiffness matrix of the P1 method](../../../Analysis/numerical-analysis/finite-element-method-in-one-dimension/stiffness.md): use only the interior degrees of freedom of the assembled stiffness matrix. Also $(H^*f)_j=\int_0^1 h_j f\,dx$.
- [Bounded linear operator between normed spaces, and its operator norm](../../../Analysis/operator-theory/bounded-operators/bounded-linear-operator.md): the limiting estimate concerns the supremum of the displacement error over unit loads in $L^2$; the mesh and weights are held fixed.

## Proof depends on

- [Green's kernel of the Dirichlet Laplacian on $[0, 1]$](../../../Analysis/ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/greens-kernel.md): scaling the interval kernel gives the fixed-node solution independently on each cell. On $(a,b)$ the kernel is $(\min(x,t)-a)(b-\max(x,t))/(b-a)$, zero between distinct cells. Thus $R_Df$ belongs to the nodally zero subspace and solves its weak equation there, by differentiating the two integrals on either side of $x$ and integrating by parts.
- [Energy pairing with a P1 function via nodal differences](../../../Analysis/numerical-analysis/finite-element-method-in-one-dimension/energy-p1.md): every $v\in H^1_0$ has a unique decomposition $v=v_0+Hd$ with $d_j=v(x_j)$ and $v_0$ zero at every node. The two parts are orthogonal for the derivative energy: on each cell $(Hd)^\prime$ is constant and the integral of $v_0^\prime$ is its endpoint difference, zero. This computation uses only absolute continuity, not classical differentiability of $v_0$.
- [Stiffness matrix is the Gram matrix of the hat functions](../../../Analysis/numerical-analysis/finite-element-method-in-one-dimension/energy-hat-hat.md): write the solution as $R_D f+Hd$. Testing against the hats gives $(K+\alpha W)d=H^*f$. The matrix $K$ is positive definite because zero derivative energy would make $Hd$ constant, hence identically zero by its end values. Testing separately against both summands verifies existence and uniqueness on the full space. Since $H$ is injective and $H^*H$ is positive definite, $H^*$ is onto, giving rank exactly $m$. In finite dimensions $\alpha(K+\alpha W)^{-1}=(W+K/\alpha)^{-1}\to W^{-1}$ in norm, and composition with $H,H^*$ gives the operator limit. For a single hat $\int h^2=c/3+(1-c)/3=1/3$, while $\int |h^\prime|^2=1/c+1/(1-c)$. The rank-one norm is their ratio after adding $\alpha$ to the stiffness denominator.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=187), AMS Graduate Studies in Mathematics 157 (2014), §6.5, point-evaluation form example and Theorem 6.24, printed p. 175; compare the form-resolvent formula in Theorem 6.25, (6.44), p. 176. Teschl treats one interior point as a form perturbation of the Dirichlet energy. The spring interpretation, nodal factorization for several points and the sharp one-spring inverse-norm correction are deductions here.
