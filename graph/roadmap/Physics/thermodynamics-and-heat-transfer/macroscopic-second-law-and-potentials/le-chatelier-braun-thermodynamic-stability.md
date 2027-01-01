# Le Chatelier–Braun convex-analytic thermodynamic stability theorem

For a thermodynamic potential with positive definite Hessian, the response of an extensive variable to its conjugate intensity is no smaller when the other variables are free to relax than when they are held fixed; the gap is an exact Schur-complement term that vanishes only without coupling.

Let $U\subseteq\mathbb{R}^n$ be open, $n\ge2$, and $\Phi\in C^2(U)$ with positive definite Hessian $H(x)=\nabla^2\Phi(x)$ at every $x\in U$. Write $x=(x_1,x_2)$ with $x_1\in\mathbb{R}^k$, $x_2\in\mathbb{R}^{n-k}$, $1\le k<n$, the conjugate intensities $y=\nabla\Phi(x)=(y_1,y_2)$, and

$$H=\begin{pmatrix}A&B\\B^{\mathsf T}&C\end{pmatrix},\qquad A\in\mathbb{R}^{k\times k},\;C\in\mathbb{R}^{(n-k)\times(n-k)} .$$

By the inverse function theorem $y=\nabla\Phi(x)$ is a local $C^1$ diffeomorphism near each point, so the following derivatives exist: the *constrained response* $(\partial x_1/\partial y_1)_{x_2}$, computed from $x_1\mapsto\partial_{x_1}\Phi(x_1,x_2)$ at fixed $x_2$, and the *relaxed response* $(\partial x_1/\partial y_1)_{y_2}$, the upper-left $k\times k$ block of $(\partial x/\partial y)=H^{-1}$.

*Theorem.* At every $x\in U$,

$$\Bigl(\frac{\partial x_1}{\partial y_1}\Bigr)_{x_2}=A^{-1},\qquad\Bigl(\frac{\partial x_1}{\partial y_1}\Bigr)_{y_2}=\bigl(A-BC^{-1}B^{\mathsf T}\bigr)^{-1},$$

and in the Loewner order

$$0\prec A^{-1}\preceq\bigl(A-BC^{-1}B^{\mathsf T}\bigr)^{-1},\qquad 0\prec A-BC^{-1}B^{\mathsf T}\preceq A,$$

with equality in either inequality iff $B=0$. For $k=1$, writing $A=\alpha>0$ and $s=B C^{-1}B^{\mathsf T}\ge0$, one has $0\le s<\alpha$ and the exact gap

$$\Bigl(\frac{\partial x_1}{\partial y_1}\Bigr)_{y_2}-\Bigl(\frac{\partial x_1}{\partial y_1}\Bigr)_{x_2}=\frac{s}{\alpha(\alpha-s)}\ge0 .$$

More generally, for $k=1$ and index sets $J\subseteq J'\subseteq\{2,\dots,n\}$, let $(\partial x_1/\partial y_1)_J$ denote the response of $x_1$ to $y_1$ when $x_j$ is held fixed for $j\in J$ and $y_j$ is held fixed for $j\in\{2,\dots,n\}\setminus J$. Then $(\partial x_1/\partial y_1)_{J}\ge(\partial x_1/\partial y_1)_{J'}>0$; the cases $J=\varnothing$ and $J=\{2,\dots,n\}$ are the relaxed and constrained responses above. Strict convexity must hold in the chosen variables: a potential homogeneous of degree one in all extensive variables has a singular Hessian, so one first fixes one extensive variable (for example the amount of substance) or uses molar quantities.

## Context

Undergraduate and graduate thermodynamics. With $\Phi$ the internal energy $U(S,V)$ at fixed amount, the theorem gives inequalities such as $C_P\ge C_V$ and $\kappa_T\ge\kappa_S$, which [Convexity, concavity and thermodynamic stability inequalities](thermodynamic-potential-convexity-and-stability.md) states for a simple compressible system. Samuelson's extension proves the nested-constraint monotonicity used in economics and thermodynamics alike.

## Depends on

- [Schur complement of the lower-right block](../../../LinearAlgebra/positive-definite-matrices/positive-definiteness-of-schur-complements/schur-complement.md)

## Proof depends on

- [Schur complement of a positive-definite block matrix is positive definite](../../../LinearAlgebra/positive-definite-matrices/positive-definiteness-of-schur-complements/schur-complement-pos-def.md)

## Expansion

Block inversion gives $(H^{-1})_{11}=(A-BC^{-1}B^{\mathsf T})^{-1}$, the inverse of the Schur complement; positive definiteness of $H$ gives $A\succ0$, $C\succ0$ and $A-BC^{-1}B^{\mathsf T}\succ0$. Since $BC^{-1}B^{\mathsf T}\succeq0$, the Schur complement is $\preceq A$, and matrix inversion is order reversing on positive definite matrices. Equality forces $BC^{-1}B^{\mathsf T}=0$, hence $C^{-1/2}B^{\mathsf T}=0$ and $B=0$. The $k=1$ gap is $1/(\alpha-s)-1/\alpha$. The nested version applies the same Schur-complement step to the principal submatrix indexed by $\{1\}\cup(\{2,\dots,n\}\setminus J)$. A good expansion adds planned pages for the block-inversion formula $(H^{-1})_{11}=(A-BC^{-1}B^{\mathsf T})^{-1}$, for order reversal of inversion on positive definite matrices in the Loewner order, and for the identification of partial derivatives at fixed mixed variables through the inverse function theorem, and then states the constrained and relaxed responses, the Loewner inequalities and the nested monotonicity as separate statements.

## Sources

- P. A. Samuelson, *An extension of the LeChatelier principle*, Econometrica 28 (1960), no. 2, 368–379, doi:10.2307/1907727.
