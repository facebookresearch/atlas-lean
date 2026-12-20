# Good functions exist on finite subsets of a regular finitely optimal set

Let $c$ be a continuous cost and $\Gamma$ a finitely optimal set for $c$ that is regular and irreducible on an open interval $I$. For every finite $G \subseteq \Gamma$ there is a $G$-good function, in the sense of the page on [finitely optimal sets and good functions](finitely-optimal-sets-irreducible-pairs-and-good-functions.md).

## Depends on

- [Finitely optimal sets, irreducible pairs and good functions](finitely-optimal-sets-irreducible-pairs-and-good-functions.md)

## Proof depends on

- [Strong linear programming duality](../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)

## Proof

For each $x \in X_G$ with $\Gamma_x \ne \{x\}$, regularity gives points of $\Gamma_x$ on both sides of $x$; adding one on each side gives a finite regular set $\tilde G$ with $G \subseteq \tilde G \subseteq \Gamma$, in which each fiber is $\{x\}$ or has points on both sides of $x$. In the second case $x$ is a convex combination of all points of $\tilde G_x$ with positive weights: average, over the points $z \in \tilde G_x$, the two-point representations of $x$ by $z$ and an endpoint of $\tilde G_x$ on the other side of $x$. Taking weight $1/|X_{\tilde G}|$ for each $x$ gives a probability $\alpha$ with support exactly $\tilde G$ whose conditional laws have barycenters $x$, a martingale plan between its marginals $\mu_0$ and $\nu_0$. Every martingale plan from $\mu_0$ to $\nu_0$ is a competitor of $\alpha$, so by finite optimality $\alpha$ is optimal.

The martingale transport problem between the finitely supported $\mu_0$ and $\nu_0$ is a linear program in the masses $\pi(x, y) \ge 0$, $(x, y) \in X_{\tilde G} \times Y_{\tilde G}$, with the marginal and barycenter constraints as equalities, and it is feasible and bounded. After the usual rewriting of equality constraints and free variables, strong linear programming duality gives $\varphi, \Delta$ on $X_{\tilde G}$ and $\psi$ on $Y_{\tilde G}$ with $\varphi(x) + \psi(y) + \Delta(x)(y - x) \le c(x, y)$ for all $(x, y)$ and $\sum \varphi\,\mu_0 + \sum \psi\,\nu_0 = \int c\,d\alpha$. Then

$$\sum_{(x,y)} \alpha(x, y)\,[c(x, y) - \varphi(x) - \psi(y) - \Delta(x)(y - x)] = 0,$$

using the barycenter constraint for the $\Delta$ terms, with nonnegative summands, so equality holds wherever $\alpha > 0$, that is, on $\tilde G \supseteq G$. Restricted to $Y_G$, $\psi$ is $G$-good.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix A.2, Lemma A.12 and its proof.
