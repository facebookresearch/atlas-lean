# Finitely optimal sets, irreducible pairs and good functions

Let $c : \mathbb R^2 \to \mathbb R$ be a cost function and, for $G \subseteq \mathbb R^2$, write $G_x = \{y : (x, y) \in G\}$, $X_G = \operatorname{proj}_x(G)$ and $Y_G = \operatorname{proj}_y(G)$. Measures in convex order are as on the page on [convex order for finite measures](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-of-finite-measures.md), with [potential functions](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/potential-functions-of-measures.md) $u_\mu$.

- A Borel set $\Gamma$ is *finitely optimal* for $c$ if $\int c\,d\alpha \le \int c\,d\alpha'$ for every measure $\alpha$ with finite support in $\Gamma$ and every [competitor](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md) $\alpha'$ of $\alpha$.
- A pair $\mu \preceq_C \nu$ is *irreducible* if there is an open interval $I$, bounded or not, such that $\mu$ is concentrated on $I$, $\nu$ on its closure $\bar I$, and $u_\mu < u_\nu$ on $I$; then $I = \{u_\mu < u_\nu\}$.
- For an open interval $I$, a set $G \subseteq I \times \bar I$ is *regular on $I$* if for every $x \in I$, $G_x = \emptyset$, $G_x = \{x\}$, or $\inf G_x < x < \sup G_x$; and *irreducible on $I$* if for every $y \in I$ there are $x \in I$ and $y^-, y^+ \in G_x$ with $y^- < y < y^+$.
- A function $\psi$ defined on $Y_G$ is *$G$-good* if for every $x \in X_G$ there is an affine function $a_x$ with $a_x(y) \le -\psi(y) + c(x, y)$ for all $y \in Y_G$ and equality for $y \in G_x$; equivalently, there are $\varphi, \Delta$ on $X_G$ with $\varphi(x) + \psi(y) + \Delta(x)(y - x) \le c(x, y)$ on $X_G \times Y_G$ and equality on $G$.

## Depends on

- [The martingale optimal transport problem and competitors](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md)
- [Potential functions of measures with finite first moment](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/potential-functions-of-measures.md)

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix A, Definitions A.1, A.3, A.8 and A.11.
