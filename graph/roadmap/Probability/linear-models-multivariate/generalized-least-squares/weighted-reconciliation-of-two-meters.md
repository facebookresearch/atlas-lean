# Weighted reconciliation of two meters

Two meters measure the same flow $\theta \in \mathbb R$. Their readings are
$Y_i = \theta + e_i$ for $i=1,2$, where the errors $e_i$ are square-integrable
real random variables on a common probability space $(\Omega,\mathcal F,P)$.
Write $v_i = \operatorname{Var}(e_i)>0$ and $m_i = \mathbb E[e_i]$.

Use the design $X=(1,1)^{\mathsf T}$ and the working covariance matrix
$V=\operatorname{diag}(v_1,v_2)$. For any real readings $y_1,y_2$, the
[generalized least-squares matrix](gls-matrix.md) gives a one-component
estimate, which we identify with its real entry:

$$
\hat x(y_1,y_2) = (X^{\mathsf T}V^{-1}X)^{-1}X^{\mathsf T}V^{-1}
\begin{pmatrix}y_1\\y_2\end{pmatrix}
= \frac{v_2 y_1 + v_1 y_2}{v_1+v_2}.
$$

This value uniquely minimizes $(y_1-x)^2/v_1+(y_2-x)^2/v_2$ over $x\in\mathbb R$.
The random estimate $T=\hat x(Y_1,Y_2)$ has bias

$$
\mathbb E[T]-\theta = \frac{v_2 m_1 + v_1 m_2}{v_1+v_2}.
$$

Thus $T$ is unbiased when both errors are centred. If $m_1=\beta$ and
$m_2=0$, its bias is $v_2\beta/(v_1+v_2)$.

If $\operatorname{Cov}(e_1,e_2)=0$, then

$$
\operatorname{Var}(T)=\frac{v_1v_2}{v_1+v_2}\leq\min(v_1,v_2),\qquad
\operatorname{Var}(T)\leq\operatorname{Var}\bigl(aY_1+(1-a)Y_2\bigr)
\quad\text{for every }a\in\mathbb R.
$$

In contrast, if $v_1=1$, $v_2=4$ and $e_2(\omega)=2e_1(\omega)$ for every
$\omega\in\Omega$, then $\operatorname{Var}(T)=36/25$ rather than $4/5$.

## Sources

- Source: `TwoMeterReconciliation.lean`, theorem `two_meter_reconciliation`.
  For the variance comparison it credits [Aitken's theorem](aitken.md):
  A. C. Aitken, [*On least squares and linear combination of observations*](https://doi.org/10.1017/S0370164600014346),
  *Proceedings of the Royal Society of Edinburgh* 55 (1936), pp. 42–48 (not read; unverified).
