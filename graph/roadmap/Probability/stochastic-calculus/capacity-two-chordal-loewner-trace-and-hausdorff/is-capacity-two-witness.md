# Capacity-two conformal mapping witness

The trace $\gamma$ is continuous, starts at zero,
and stays in the closed upper half-plane. For every $t\ge 0$, $g_t$ and $f_t$ are inverse
holomorphic maps between the surviving domain $D_t$ and $\mathbb H$, with $g_t$ the forward map.
At time zero $g_0$ is the identity on $\mathbb H$. For every $z\in D_t$, the derivative of
$u\mapsto g_{\max(u,0)}(z)$ within $[0,\infty)$ at $t$ is $2/(g_t(z)-U_t)$.
Within $D_t$, $z(g_t(z)-z)\to 2t$ as $z$ escapes compact sets; the tip satisfies
$f_t(U_t+iy)\to\gamma(t)$ as $y\downarrow 0$. No separate regularity of $U$ is assumed.
See OpenAI, `SLELowerPositivity.lean`, lines 23–39.
