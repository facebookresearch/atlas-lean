# The body twist of a rigid motion

Let $U\subseteq\mathbb R$ be open. Let $R:\mathbb R\to\mathbb R^{3\times3}$ and
$p:\mathbb R\to\mathbb R^3$ be $C^1$ on $U$, with $R(s)\in\mathrm{SO}(3)$ for every $s\in U$.
Write the [homogeneous matrix](../homogeneous-transformation-matrices-represent-rigid-motions.md) as
$T(s)=\begin{bmatrix}R(s)&p(s)\\0&1\end{bmatrix}$. For $t\in U$, use dots for time
derivatives at $t$ and set $\Omega=R(t)^\top\dot R(t)$. For a $3\times3$ matrix $A$ let
$A^\vee=(A_{32},A_{13},A_{21})$ in one-based indices.

The body twist at $t$ is the angular-first pair
$\mathcal V_b=(\Omega^\vee,R(t)^\top\dot p(t))$. Its [twist matrix](se3.md) satisfies

$$
[\mathcal V_b]=T(t)^{-1}\dot T(t)
=\begin{bmatrix}\Omega&R(t)^\top\dot p(t)\\0&0\end{bmatrix}.
$$
