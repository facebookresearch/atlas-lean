# Critical radius of insulation on a cylinder

For a hotter-than-ambient cylinder, adding insulation can initially increase heat loss. The critical radius identifies maximum loss, not the point where an insulated cylinder first improves on the bare one.

**Theorem.** Fix $a,L,k,h>0$ and $T_i>T_\infty$. In the steady radial sleeve-and-film model, with outward heat rate $Q(b)=(T_i-T_\infty)/R(b)$ and total resistance $R(b)=\log(b/a)/(2\pi kL)+1/(2\pi bLh)$ as in the [heat rate from a cylindrical sleeve to an ambient fluid](sleeve-heat-rate.md), vary only the outer radius $b\in[a,\infty)$, keeping both temperatures and the outer convection coefficient fixed. Write $b_c=k/h$. If $a<b_c$, outward heat rate $Q$ strictly increases on $[a,b_c]$ and strictly decreases on $[b_c,\infty)$. If $a\ge b_c$, it strictly decreases on $[a,\infty)$. Thus the unique maximizing feasible outer radius is $\max(a,b_c)$.

**Proof.** Differentiate the positive total resistance $R(b)=\log(b/a)/(2\pi kL)+1/(2\pi bLh)$:

$$
R'(b)=\frac{hb-k}{2\pi Lkhb^2}.
$$

Since $Q=(T_i-T_\infty)/R$, its derivative has the opposite sign. Strict monotonicity follows on either side of $b_c$; a zero derivative at the endpoint $a=b_c$ does not introduce a second maximizer. When $a<b_c$, heat loss just beyond the peak can still exceed the bare-cylinder value. Compare $Q(b)$ with $Q(a)$ to test an actual insulation choice. The derivative test holds $h$ fixed; it does not apply unchanged to a radius-dependent convection correlation.

## Sources

- J. H. Lienhard V and J. H. Lienhard IV, [*A Heat Transfer Textbook*, sixth edition, version 6.00](https://ahtt.mit.edu/wp-content/uploads/2024/04/AHTTv600.pdf), §2.3, Example 2.6, equation (2.27) and Figure 2.14, pp. 69–71. The feasible-radius cases follow by retaining the inner-radius bound when applying the example's derivative test.
