# Expected information of one negative binomial regression observation

For $\theta > 0$, a
covariate row $x$ and every $\eta$, the observed information matrix of one observation averaged over
$Y$ negative binomial with shape $\theta$ and mean $\mu = e^\eta$ is the block-diagonal Fisher
information $\begin{pmatrix}F\,xx^\top & 0\\ 0 & v_F\end{pmatrix}$, with
$F = \theta\mu/(\theta + \mu)$ and $v_F$ the Fisher shape information (see `nbShapeFisherInfo`).
