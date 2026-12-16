# Observed information of negative binomial regression

For a joint parameter
$(\beta, \theta)$ and an observation $(x, y)$, the observed information is the operator
$\begin{pmatrix} w\,xx^\top & -c\,x \\ -c\,x^\top & v\end{pmatrix}$ on the joint parameter space,
with $w$, $c$ and $v$ the observation weight, the cross term and the observed shape information at
$(\theta, y, \eta)$, $\eta = x^\top\beta$. For $\theta > 0$ it is minus the derivative of the score;
see `hasFDerivAt_score_nbRegDensity`.
