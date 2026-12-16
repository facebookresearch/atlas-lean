# Joint strategy and loss recursion for Optimistic Hedge

Index players by $0\le i\lt m$ and
player $i$'s actions by $0\le a\lt n_i$. Let $u_i(s)$ be player $i$'s real loss at pure profile $s$
and let $\eta$ be real. State $t$ stores $(x^{t+1},\ell^t)$, with initial weights
$x_i^1(a)=1/n_i$ and initial losses $\ell_i^0(a)=0$. For each round $t\ge1$, set
$\ell_i^t(a)=\sum_{s:s_i=a}u_i(s)\prod_{j\ne i}x_j^t(s_j)$ using `pureCost`.
Apply `expWeight` to $x_i^t$ with scores $-\eta(2\ell_i^t(a)-\ell_i^{t-1}(a))$ to obtain
$x_i^{t+1}$. When all action sets are nonempty, the weights are mixed strategies and the losses
are expected losses against the opponents' independent play.

## Sources

- the update of Daskalakis, Fishelson and Golowich, *Near-Optimal No-Regret Learning in General Games*, NeurIPS 2021, arXiv:2108.06924v2, Section 2, Eq. (1). This recursion allows any real losses and step size, rather than restricting losses to $[0,1]$ and taking $\eta>0$.
