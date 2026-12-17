# Robertson–Walker spacetimes are conformally flat

**Theorem.** Every Friedmann–Lemaître–Robertson–Walker metric $-dt^2 + a(t)^2 \gamma_k$, where $\gamma_k$ is a Riemannian three-metric of constant sectional curvature $k$, has identically vanishing Weyl tensor. Hence each point has a neighbourhood conformally isometric to an open subset of Minkowski space.

Setting. $M = I \times \Sigma$ with $I \subset \mathbb{R}$ an open interval, $a : I \to (0, \infty)$ smooth, and $(\Sigma, \gamma_k)$ a three-dimensional Riemannian manifold of constant sectional curvature $k \in \{-1, 0, 1\}$; $g = -dt^2 + a(t)^2 \gamma_k$.

1. The Weyl tensor of $g$ vanishes on $M$.
2. Consequently (Weyl–Schouten, dimension four) $g$ is locally conformally flat.
3. Explicitly, with conformal time $\tau = \int dt/a(t)$, $g = a(\tau)^2 (-d\tau^2 + \gamma_k)$, and the static metric $-d\tau^2 + \gamma_k$ is locally conformal to the Minkowski metric.

## Depends on

None.

## Proof depends on

None.

## Expansion

This node is to be broken down. Its statement needs pages for: Lorentzian metrics and their Riemann, Ricci and Weyl tensors; the conformal invariance of the Weyl tensor with one index raised; the Weyl–Schouten theorem that a metric of dimension at least four is locally conformally flat exactly when its Weyl tensor vanishes; and Riemannian three-metrics of constant sectional curvature.

The Weyl tensor with one index raised is invariant under $g \mapsto e^{2\phi} g$, so part 1 reduces to the static product $-d\tau^2 + \gamma_k$. For $k = 0$ it is flat. For $k = \pm 1$ the product of a line with a space of constant curvature has Weyl tensor zero by direct computation (its curvature is built from the metric and the unit timelike field alone, in the form the Weyl decomposition removes), and Ibison gives explicit conformal maps to Minkowski space. If the model has an initial singularity, the Weyl tensor is zero throughout the regular region as the singularity is approached. This assigns no tensor to a singular slice. The [isotropic singularity](isotropic-cosmological-singularity.md) describes a related conformal boundary condition. The Weyl curvature hypothesis itself, that the actual Big Bang had this property, is a physical proposal and is not asserted here.

- Prove that, with $d\Omega^2$ the round metric of the unit sphere and $s$ a positive function, a coordinate change $(t,r)\mapsto(T(t,r),R(t,r))$ takes $a(t)^2(-dt^2+dr^2+s(r)^2d\Omega^2)$ to $A(T,R)^2(-dT^2+dR^2+R^2d\Omega^2)$ with $a,A>0$ if and only if $T_t^2-R_t^2=R_r^2-T_r^2=R^2/s^2=a^2/A^2$ and $T_tT_r-R_tR_r=0$ (Ibison, 2007, arXiv:0704.2788v2, §III, Eqs. (11)–(12)).
- Prove that locally on a rectangle in the null coordinates $u=t+r$, $v=t-r$, these conditions give $T_t=\varepsilon R_r$ and $T_r=\varepsilon R_t$ for a fixed $\varepsilon\in\{1,-1\}$ (Ibison, 2007, arXiv:0704.2788v2, §III, Eq. (13)).
- Prove that on such a null-coordinate rectangle, with $\varepsilon$ fixed, if $T_t=\varepsilon R_r$ and $T_r=\varepsilon R_t$ then $T=f(t+r)+g(t-r)$ and $\varepsilon R=f(t+r)-g(t-r)$ for some functions $f,g$ (Ibison, 2007, arXiv:0704.2788v2, §III, Eqs. (14)–(15)).
- Prove that for $K\in\{-1,0,1\}$, with $S_K(r)=\sin(\sqrt K\,r)/\sqrt K$ and $T_K(x)=\tan(\sqrt K\,x)/\sqrt K$ (read as $r$ and $x$ when $K=0$), on regions where $S_K(r)>0$ and both $T_K((t+r)/2)$ and $T_K((t-r)/2)$ are finite, the choice $f(u)=T_K(u/2)$, $g(v)=T_K(v/2)$ satisfies these conditions with $s=S_K$, with $A(T,R)^2=a(t)^2/\bigl((1+K\,T_K((t+r)/2)^2)(1+K\,T_K((t-r)/2)^2)\bigr)$ (Ibison, 2007, arXiv:0704.2788v2, §IV, Eqs. (24), (26)–(27)).

## Sources

- M. Ibison, "On the conformal forms of the Robertson-Walker metric", Journal of Mathematical Physics 48 (2007), 122501; arXiv:0704.2788v2, Section I, first sentence (the Weyl tensor of every Robertson–Walker metric vanishes) and Section IV, transformation (24), valid for every $K$, with the conformal factor (27)–(28). https://doi.org/10.1063/1.2815811
- S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University Press, 1973, Chapter 5. https://doi.org/10.1017/CBO9780511524646
- arXiv:0704.2788v2 (2007), read; published as M. Ibison, J. Math. Phys. 48 (2007), 122501.
