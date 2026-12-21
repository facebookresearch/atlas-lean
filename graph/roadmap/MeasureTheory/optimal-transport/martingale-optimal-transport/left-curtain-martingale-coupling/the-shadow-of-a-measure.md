# The shadow of a measure

In the notation of the page on [convex order for finite measures](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-of-finite-measures.md), let $\mu \preceq_E \nu$. There is a unique measure $S^\nu(\mu)$, the *shadow of $\mu$ in $\nu$*, such that:

1. $S^\nu(\mu) \le \nu$;
2. $\mu \preceq_C S^\nu(\mu)$;
3. $S^\nu(\mu) \preceq_C \eta$ for every measure $\eta$ satisfying 1 and 2.

Moreover, $S^\nu(\mu) \preceq_E \eta$ for every $\eta \le \nu$ with $\mu \preceq_E \eta$; and if $\mu \preceq_C \nu$, then $S^\nu(\mu) = \nu$.

## Depends on

- [Convex order and martingale transport plans for finite measures](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-of-finite-measures.md)

## Proof depends on

- [Potential functions of measures with finite first moment](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/potential-functions-of-measures.md)
- [Convex order, measure order and convergence through potential functions](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-through-potential-functions.md)
- [The extended convex order through a dominated measure](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/extended-convex-order-through-a-dominated-measure.md)
- [Carathéodory's convexity theorem](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/caratheodory-convexity-theorem.md)

## Proof

Let $k$ and $m$ be the mass and barycenter of $\mu$ (for $k = 0$ the shadow is $0$), $f = u_\mu$, $g = u_\nu$, $F$ the set of $\eta$ with $\mu \preceq_C \eta \le \nu$, and $U = \{u_\eta : \eta \in F\}$. By the [potential-function proposition](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/potential-functions-of-measures.md) and the [potential-function criteria](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-through-potential-functions.md), $U$ is the set of convex $h$ with $h - g$ concave, $h \ge f$, and $h(x) - k|x - m| \to 0$ as $x \to \pm\infty$; it is nonempty by the [dominated-measure proposition](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/extended-convex-order-through-a-dominated-measure.md). Let $\bar h = \inf U$.

1. *Stability.* For $h_1, h_2 \in U$, let $h_{\min}$ be the largest convex function below $\varphi = \min(h_1, h_2)$; it exists and $h_{\min} \ge f$, since $f$ is convex and below $\varphi$, and it has the same asymptotics. The lower boundary of the convex hull of the graph of $\varphi$ is convex, lies below $\varphi$, and lies above every convex minorant of $\varphi$, so it is $h_{\min}$. By [Carathéodory's theorem](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/caratheodory-convexity-theorem.md) in $\mathbb R^2$, each point of that hull lies in a triangle, segment or point with vertices on the graph, and the vertical line through $x$ meets it in a segment whose lower endpoint lies on an edge or a vertex; so $h_{\min}(x)$ is the infimum of $\frac{b \varphi(x - a) + a \varphi(x + b)}{a + b}$ over $a, b \ge 0$ not both $0$. To show $h_{\min} - g$ concave we show it has a local upper tangent at every $x$; a continuous function with that property is concave, because if $h_{\min} - g$ minus a chord had a negative minimum inside the chord's interval, the upper tangent there would be horizontal, the minimum would be attained on a relatively open and closed subset of the open interval, hence everywhere on it, contradicting continuity at the endpoints. If $h_{\min}(x) = h_i(x)$ for some $i$, then $h_i - g \ge h_{\min} - g$ with equality at $x$, and an upper tangent of the concave $h_i - g$ at $x$ serves. Otherwise take a minimizing sequence $(a_j, b_j)$; by continuity of $\varphi$, if $a_j \to 0$ or $b_j \to 0$ along a subsequence the values tend to $\varphi(x) > h_{\min}(x)$, so $a_j, b_j \ge \epsilon > 0$, and the chords converge to a segment or ray through $(x, h_{\min}(x))$ extending at least $\epsilon$ to each side, on which the convex $h_{\min}$ lies below and which it touches at the interior point $x$; so $h_{\min}$ is affine near $x$, and $h_{\min} - g$, affine minus convex, is concave near $x$. Hence $h_{\min} \in U$.
2. *The infimum.* $\bar h - g = \inf_{h \in U} (h - g)$ is concave, $\bar h \ge f$, and $\bar h$ has the asymptotics of $U$. If $(x_1, y_1), (x_2, y_2)$ lie strictly above the graph of $\bar h$, choose $h_i \in U$ with $h_i(x_i) < y_i$; then $\bar h \le h_{\min}$ lies below the segment joining $(x_1, h_1(x_1))$ and $(x_2, h_2(x_2))$, hence below the segment joining the two points, so $\bar h$ is convex. So $\bar h \in U$, that is, $\bar h = u_S$ for some $S \in F$, with $u_S \le u_\eta$ for every $\eta \in F$. By the criteria, $S$ satisfies properties 1–3. If $S'$ also does, then $S \preceq_C S' \preceq_C S$, so $u_S = u_{S'}$ and $S = S'$.
3. *The remaining claims.* If $\eta \le \nu$ and $\mu \preceq_E \eta$, the dominated-measure proposition gives $\theta \le \eta$ with $\mu \preceq_C \theta$; then $\theta \in F$, so $S \preceq_C \theta$, and for nonnegative convex $\varphi$, $\int \varphi\,dS \le \int \varphi\,d\theta \le \int \varphi\,d\eta$. If $\mu \preceq_C \nu$, every $\eta \in F$ has the mass of $\nu$ and lies below $\nu$, so $F = \{\nu\}$ and $S = \nu$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 4.2, Lemma 4.6 and its proof.
