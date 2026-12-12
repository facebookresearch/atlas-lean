# Fleischer–Jain–Mahdian: tolls for heterogeneous users enforce exactly the minimal edge congestions

In a multicommodity network whose commodities weigh latency against tolls with different sensitivities, nonnegative edge tolls can induce an equilibrium with a prescribed vector of edge congestions exactly when that vector is minimal for a linear program; in particular some optimal congestion is enforceable.

**Theorem (Fleischer, Jain and Mahdian, 2004).** Let $G = (V, E)$ be a directed graph with a nondecreasing continuous latency function $\ell_e : [0, 1] \to \mathbb R_{\ge 0}$ on each edge, and let there be $K$ commodities $(s_i, t_i, d_i)$ with demands $d_i \ge 0$, $\sum_i d_i = 1$, path sets $\mathcal P_i$, and latency sensitivities $\alpha_i > 0$; assume that routing is possible, that is, $\mathcal P_i \ne \emptyset$ for every commodity with $d_i \gt 0$, so that feasible flows exist (with one positive-demand commodity whose source and sink are disconnected there would be no feasible flow, and none of the optimal congestions or flows below would exist). A flow $f = (f^i_p)$ is feasible if $f \ge 0$ and $\sum_{p \in \mathcal P_i} f^i_p = d_i$; it induces the edge congestion $f_e = \sum_i \sum_{p \ni e} f^i_p$, and $\ell_p(f) = \sum_{e \in p} \ell_e(f_e)$. Given tolls $\tau \in \mathbb R^E_{\ge 0}$, an agent of commodity $i$ on path $p$ pays $\alpha_i \ell_p(f) + \sum_{e \in p} \tau_e$, and $f$ is a Nash flow for $\tau$ if every path used by commodity $i$ minimizes this cost over $\mathcal P_i$. A congestion $g \in [0, 1]^E$, a vector in the domain of the latency functions, is *feasible* if some feasible flow has $f_e \le g_e$ on every edge, *realizable* if it is the congestion of some feasible flow, and *enforceable* if there are tolls $\tau \ge 0$ and a Nash flow for $\tau$ whose congestion is exactly $g$. For a congestion $g$, let $P_g$ be the linear program

$$
\min \sum_i \alpha_i \sum_{p \in \mathcal P_i} \ell_p(g) f^i_p \quad \text{s.t.} \quad \sum_i \sum_{p \ni e} f^i_p \le g_e \ (e \in E), \quad \sum_{p \in \mathcal P_i} f^i_p = d_i, \quad f \ge 0,
$$

and call a feasible $g$ *minimal* if $P_g$ has an optimal solution with every edge constraint tight.

1. A feasible congestion is enforceable if and only if it is minimal.
2. Hence some congestion $g^*$ minimizing the total latency $\sum_e \ell_e(g_e) g_e$ over feasible congestions is enforceable; more generally, for every function $w : [0, 1]^E \to \mathbb R$ that is nondecreasing in each argument and attains its minimum over the feasible congestions, some minimizing congestion is enforceable. A minimum exists, for instance, when $w$ is lower semicontinuous, since the feasible congestions form a compact set; it need not exist in general: on two parallel links with unit demand, $w(g) = g_1 + \mathbf 1[g_2 \ge 1]$ has infimum $0$ along $(t, 1 - t)$, $t \downarrow 0$, which no feasible congestion attains.
3. Some flow minimizing the weighted latency $\sum_i \alpha_i \sum_p \ell_p(f) f^i_p$ is enforceable as a flow: there are tolls for which it is itself a Nash flow.
4. Given a feasible congestion $g$ and the values $\ell_e(g_e)$ as rational numbers, together with rational $\alpha_i$ and $d_i$, and the promise that $g$ is minimal, enforcing tolls are computed in time polynomial in the size of $G$, in $K$ and in the bit lengths of these numbers, as an optimal dual solution $t$ of the polynomial-size edge formulation of $P_g$ (multicommodity flow conservation with the edge capacities $g$). Since all edge costs $\alpha_i \ell_e(g_e)$ are nonnegative, every optimal edge flow decomposes into paths and circulations whose removal keeps it optimal, so the edge and path formulations have the same optimal value and $t$, with the node potentials, is also optimal for the dual of $P_g$; complementary slackness with an optimal path flow that makes every edge constraint tight, which exists by minimality, shows that this flow is a Nash flow for $t$. No polynomial-time test of minimality for arbitrary $g$ is claimed: maximizing the total edge usage over the optimal path flows decides minimality (every cap is tight exactly when the maximum is $\sum_e g_e$), but path formulations can have exponentially many variables, and the same maximization over edge flows is not equivalent, since zero-cost circulations can fill capacities that no optimal path flow uses (one unit-demand commodity on edges $s \to t$, $s \to u$, $u \to s$ with zero latencies and capacity $1$ each). If $g$ is not minimal, no enforcing tolls exist, by item 1. For the optimal congestion in item 2 this presupposes that such a congestion, with its latency values, is supplied in this form.

## Expansion

The tolls are the dual variables of the edge constraints. The dual of $P_g$ maximizes $\sum_i d_i z_i - \sum_e g_e t_e$ subject to $z_i - \sum_{e \in p} t_e \le \alpha_i \ell_p(g)$ for every $p \in \mathcal P_i$ and $t \ge 0$. If $g$ is minimal, take an optimal $f$ with all edge constraints tight, so that $f$ induces $g$, and a complementary dual optimum $(t, z)$: every path used by commodity $i$ has cost $\alpha_i \ell_p(g) + t(p) = z_i$ and every other path costs at least $z_i$, so $f$ is a Nash flow for $t$. Conversely, a Nash flow for $\tau$ with congestion $g$, together with $\tau$ and the equilibrium costs $z_i$, forms a complementary primal–dual pair, so $f$ is optimal for $P_g$ with all edge constraints tight. For 2, starting from an optimal congestion, lower each edge in turn to the least value that keeps the congestion feasible; the resulting congestion is minimal and, because latencies are nondecreasing, still optimal. Item 3 takes, among weighted-optimal flows, one with the least total congestion, and shows it is minimal.

Only the aggregate congestion is prescribed; which commodity uses which path is decided by the equilibrium. For example, let two commodities of demand $\frac12$ each, with sensitivities $1$ and $2$, travel between the same two vertices on parallel links of latencies $x$ and $1$. Both links carry $\frac12$ in every optimal flow, and the commodity of sensitivity $1$ uses the variable link under tolls $\tau_1, \tau_2$ only if $\tau_1 - \tau_2 \le \frac12$, while the commodity of sensitivity $2$ uses the constant link only if $\tau_1 - \tau_2 \ge 1$. So the optimal flow sending the less sensitive commodity to the variable link is not enforceable, although its congestion is. Allowing negative tolls makes every realizable congestion enforceable, by turning the edge constraints into equalities with free dual variables; a feasible congestion that is not realizable, such as one with a positive value on an edge that no path uses, is not the congestion of any flow and so is enforceable by no tolls at all.

Key unstated prerequisites needed before this node is ready for formalization:

- Multicommodity flows with heterogeneous latency sensitivities and Nash flows under edge tolls.
- Linear programming duality and complementary slackness for the path formulation, and its equivalence with a polynomial-size edge formulation.
- The reduction of a feasible congestion to a minimally feasible one by lowering edges one at a time.

## Depends on

- [Wardrop equilibrium](is-wardrop.md)

## Proof depends on

- [Wardrop equilibrium](is-wardrop.md)

## Sources

- Lisa Fleischer, Kamal Jain and Mohammad Mahdian, "Tolls for heterogeneous selfish users in multicommodity networks and generalized congestion games", *45th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2004)*, 2004, 277–285, [https://doi.org/10.1109/FOCS.2004.69](https://doi.org/10.1109/FOCS.2004.69) (the characterization of enforceable congestions by minimality, its corollaries for optimal congestions and weighted-optimal flows, and the polynomial-time computation of tolls, in the section on the discrete model).
