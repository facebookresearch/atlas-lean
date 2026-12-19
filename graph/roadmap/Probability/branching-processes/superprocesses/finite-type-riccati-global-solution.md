# Global solution of the finite-type branching Riccati equation

Let $A=(a_{ij})$ be a rate matrix on a nonempty finite set $E$, acting on column vectors, and put $P_t=e^{tA}$. Fix $\gamma>0$ and $f\in[0,\infty)^E$. The initial value problem

$$
\dot u_t=Au_t-\tfrac{\gamma}{2}u_t^2,\qquad u_0=f
$$

has a unique global $C^1$ solution on $[0,\infty)$, where the square is coordinatewise. For every $i\in E$ and $t\ge0$,

$$
0\le u_t(i)\le (P_t f)(i)\le \|f\|_\infty .
$$

## Sources

- K. Fleischmann and J. M. Swart, [*Trimmed trees and embedded particle systems*](https://arxiv.org/pdf/math/0410113), *Annals of Probability* 32 (2004), §2.3.1, especially (2.43) and Lemmas 25–26. Here their $G=A$, $\alpha=\gamma/2$ and $\beta=0$; on a finite space every vector belongs to the generator domain.
