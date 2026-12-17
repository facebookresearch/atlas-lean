# Wiener integrals of deterministic integrands are Gaussian

Fix a measure $P$, a filtration $(\mathcal F_t)$ and $T\ge0$. For each real process $B$ below, assume $B_0=0$ almost surely, $B_t$ is $\mathcal F_t$-measurable for $0\le t\le T$, and $B_t-B_s$ has law $\mathcal N(0,t-s)$ and is independent of $\mathcal F_s$ for $0\le s\le t\le T$. For a deterministic measurable $h:\mathbb R\to\mathbb R$ square-integrable on $(0,T]$, write $I_B(h)$ for its [Itô integral](ito-integral-2.md) at $T$.

1. For every finite family $f_1,\ldots,f_k$ of such integrands, each is [Itô-approximable](is-ito-approximable.md). The vector $(I_B(f_i))_i$ is centered Gaussian with covariance entries $\int_0^T f_i(t)f_j(t)\,dt$, and $I_B(f_i)$ has law $\mathcal N(0,\int_0^T f_i(t)^2\,dt)$.
2. For a sequence of processes $W^j$ satisfying the same hypotheses for this filtration, assume their stopped processes $t\mapsto W^j_{\min(t,T)}$ are mutually independent. For any sequence of such integrands $g_j$, each is Itô-approximable and the integrals $I_{W^j}(g_j)$ are mutually independent, with respective laws $\mathcal N(0,\int_0^T g_j(t)^2\,dt)$. For a common integrand they are identically distributed as well. This means common across drivers, not just constant in time: for $T>0$, constant integrands $1$ and $2$ give variances $T$ and $4T$.
3. If $a$ is such an integrand and $b:\mathbb R\to\mathbb R$ is measurable and equals $a$ Lebesgue-almost everywhere on $(0,T]$, then $b$ is Itô-approximable and $I_B(a)=I_B(b)$ $P$-almost surely.

Only the stopped path through $T$ is needed. For instance, changing every driver after $T$ does not change any of these conclusions. The time inner product is taken on $(0,T]$, so values of the integrand at individual endpoints do not affect it.

## Sources

- J. van Neerven, *Stochastic Evolution Equations*, lecture notes, TU Delft OpenCourseWare, Lecture 6, "Stochastic integration I: the Wiener integral" (PDF dated April 27, 2010), <https://ocw.tudelft.nl/wp-content/uploads/Lecture06.pdf>: Definition 6.2 and Propositions 6.3–6.4 (Brownian motion, centered Gaussian increments), p. 74; Definition 6.5 and the paragraph after it (isonormal processes are linear and jointly Gaussian), p. 75; Theorem 6.7, p. 75; Example 6.12 (independent Brownian motions as a cylindrical Brownian motion), p. 77; Theorem 6.14 (Gaussian step-function integrals and the Itô isometry), p. 78; Definition 6.15, its remarks and (6.2) (real-valued integrands are integrable exactly when square integrable, with the isometry), pp. 79–80.
