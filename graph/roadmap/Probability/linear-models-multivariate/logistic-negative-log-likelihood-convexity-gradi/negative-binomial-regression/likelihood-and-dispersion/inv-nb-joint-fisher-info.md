# Estimating the shape does not change the coefficient information

For a shape $\theta$, a
real design matrix $X$ with finitely many rows $i$ and columns, offset $o$ and coefficients $\beta$,
let $\eta_i = (X\beta)_i + o_i$, $\mu_i = e^{\eta_i}$, $F_i = \theta\mu_i/(\theta + \mu_i)$ and
$v_{F,i}$ the Fisher shape information at $\eta_i$ (see `nbShapeFisherInfo`). If
$A = X^\top\operatorname{diag}(F_i)X$ is invertible and the total shape information
$D = \sum_iv_{F,i}$ is nonzero, then the inverse of the joint Fisher information is
$\begin{pmatrix}A^{-1} & 0\\ 0 & D^{-1}\end{pmatrix}$.
