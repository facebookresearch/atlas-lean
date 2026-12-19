# Flip-width bound in terms of the shatter function

There exists an integer $C\ge 1$ such that for every pair of integers $r\ge 1$ and $d\ge 2$ and every nonempty [finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md) $G$ of [twin-width](twin-width.md) at most $d$, its [radius-$r$ flip-width](../flip-width.md) and [shatter function](graph-shatter-function.md) satisfy

$$
\mathrm{fw}_r(G)\le\pi_G\bigl(d^{Cr}\bigr).
$$

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Twin-width via red graphs](twin-width.md)
- [Flip-width](../flip-width.md)
- [Shatter function of a graph](graph-shatter-function.md)

## Proof depends on

- [Size of the flipper partition](twin-width-flipper-partition-size.md)
- [Preservation of the runner's red-ball invariant](twin-width-runner-red-ball-invariant.md)

## Expansion

- Prove that $\mathrm{fw}_r(G)\le 2(d+3)d^{2r}+\pi_G\bigl(2(d+3)d^{2r-1}\bigr)$ (Toruńczyk, 2024, arXiv:2302.00352v3, Appendix G.1).
- Prove that $\mathrm{fw}_r(G)\le t$, where $t=|\{N_G(v):v\in V(G)\}|$ (not covered in Toruńczyk, 2024, arXiv:2302.00352v3, Appendix G.1).
- Prove that $\pi_G(n+1)\ge\pi_G(n)+1$ for every integer $n\ge0$ with $\pi_G(n)<t$ (not covered in Toruńczyk, 2024, arXiv:2302.00352v3, Appendix G.1).
- Prove that $d^{7r}\ge 2(d+3)d^{2r}+2(d+3)d^{2r-1}$ for all integers $d\ge2$ and $r\ge1$ (not covered in Toruńczyk, 2024, arXiv:2302.00352v3, Appendix G.1).

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, Theorem 7.1, first inequality; Appendix G.1, first inequality of the displayed bound on $\mathrm{fw}_r(G)$ and the displayed estimate for $|\mathcal P_i'|$.
- Toruńczyk, arXiv:2302.00352v3 (2024), read; published as the work cited above.
