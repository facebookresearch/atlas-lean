# Critical radius of insulation on a cylinder

For a hotter-than-ambient cylinder, adding insulation can initially increase heat loss.

**Theorem.** Fix the inner radius $a$, the length $L$, the conductivity $k$ of the sleeve and the outer heat transfer coefficient $h$, all positive, and the inner-surface and fluid temperatures $T_i>T_\infty$. In the steady radial sleeve-and-film model, with outward heat rate $Q(b)=(T_i-T_\infty)/R(b)$ and total resistance $R(b)=\log(b/a)/(2\pi kL)+1/(2\pi bLh)$ as in the [heat rate from a cylindrical sleeve to an ambient fluid](sleeve-heat-rate.md), vary only the outer radius $b\in[a,\infty)$, keeping both temperatures and the outer convection coefficient fixed. Write $b_c=k/h$. If $a<b_c$, outward heat rate $Q$ strictly increases on $[a,b_c]$ and strictly decreases on $[b_c,\infty)$. If $a\ge b_c$, it strictly decreases on $[a,\infty)$. Thus the unique maximizing feasible outer radius is $\max(a,b_c)$.

## Sources

- J. H. Lienhard V and J. H. Lienhard IV, [*A Heat Transfer Textbook*, sixth edition, version 6.00](https://ahtt.mit.edu/wp-content/uploads/2024/04/AHTTv600.pdf), §2.3, Example 2.6, equation (2.27) and Figure 2.14, pp. 69–71. The split into the cases $a < b_c$ and $a \ge b_c$, for outer radii $b \ge a$, is derived here.
