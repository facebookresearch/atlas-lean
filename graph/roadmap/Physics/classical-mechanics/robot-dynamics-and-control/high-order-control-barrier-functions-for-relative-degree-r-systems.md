# High-order control barrier functions for relative-degree-r systems

Let $f : \mathbb{R}^n \to \mathbb{R}^n$ and $g : \mathbb{R}^n \to \mathbb{R}^{n \times m}$ be globally Lipschitz, with $f$ of class $C^{r-1}$, defining $\dot x = f(x) + g(x) u$ with $u \in \mathbb{R}^m$. Let $h : \mathbb{R}^n \to \mathbb{R}$ be $C^r$ and $r \ge 1$ such that $L_g L_f^k h(x) = 0$ for all $0 \le k \le r - 2$ and all $x \in \mathbb{R}^n$. Fix differentiable class-$\mathcal{K}$ functions $\alpha_1, \dots, \alpha_r$, each Lipschitz continuous and strictly increasing maps from $\mathbb{R}$ to $\mathbb{R}$ with $\alpha_i(0) = 0$, with $\alpha_k \in C^{r - k}$ for $1 \le k \le r - 1$, and recursively define $\psi_0, \dots, \psi_{r-1}$ and sets $C_k = \{x \in \mathbb{R}^n : \psi_{k-1}(x) \ge 0\}$ ($1 \le k \le r$) by

$$
\psi_0(x) = h(x), \qquad \psi_k(x) = L_f \psi_{k-1}(x) + \alpha_k(\psi_{k-1}(x)) \quad (1 \le k \le r - 1),
$$

and the affine-in-$u$ $r$-th order barrier function

$$
\psi_r(x, u) = L_f \psi_{r-1}(x) + L_g \psi_{r-1}(x) u + \alpha_r(\psi_{r-1}(x)).
$$

Call $h$ a **High-Order Control Barrier Function (HOCBF)** of relative degree $r$ if for every $x \in \bigcap_{k=1}^r C_k$ there exists $u \in \mathbb{R}^m$ with $\psi_r(x, u) \ge 0$.

**Theorem (Xiao–Belta, 2022).** Let $h$ be an HOCBF of relative degree $r$, let $K_{\mathrm{hocbf}}(x) = \{u \in \mathbb{R}^m : \psi_r(x, u) \ge 0\}$, and let $C_{\mathrm{HO}} = \bigcap_{k=1}^r C_k$. Let $u$ be a Lipschitz continuous controller and $x$ any solution of $\dot x = f(x) + g(x) u(t)$ defined for all $t \ge t_0$. If $x(t_0) \in C_{\mathrm{HO}}$ and $u(t) \in K_{\mathrm{hocbf}}(x(t))$ for all $t \ge t_0$, then $x(t) \in C_{\mathrm{HO}}$, and in particular $h(x(t)) = \psi_0(x(t)) \ge 0$, for all $t \ge t_0$.

## Expansion

Statement prerequisites:

- [Control barrier functions keep the safe set forward invariant](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

Proof prerequisites:

- [Control barrier functions keep the safe set forward invariant](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Sources

- W. Xiao and C. Belta, *High-Order Control Barrier Functions*, IEEE Transactions on Automatic Control 67(7) (2022), 3655–3662, [doi:10.1109/tac.2021.3105491](https://doi.org/10.1109/tac.2021.3105491), High-Order Control Barrier Functions and forward invariance.
