# Zoom-in and zoom-out subgraphs of the Grassmann graph

Let $\mathrm{Gr}(n, \ell)$ be the Grassmann graph on $\ell$-dimensional subspaces of $\mathbb{F}_2^n$, with $L \sim L'$ when $\dim(L \cap L') = \ell - 1$. For a subspace $Q$ of dimension $q < \ell$, the **zoom-in** on $Q$ is the induced subgraph on $\{L : Q \subseteq L\}$; for a subspace $W$ of codimension $w$, the **zoom-out** on $W$ is the induced subgraph on $\{L : L \subseteq W\}$. A set $S$ of vertices of density $\mu(S)$ is $(r, \varepsilon)$-**pseudorandom** if for every $Q \subseteq W$ with $\dim Q + \operatorname{codim} W \le r$,

$$
\Pr_{L : Q \subseteq L \subseteq W}[L \in S] \le \varepsilon.
$$

Here $n,\ell,r \in \mathbb{N}$, $\varepsilon \in \mathbb{R}$, and $\operatorname{codim} W = n-\dim W$. The conditional probability is represented by the real ratio $|S \cap \mathrm{Gr}(n,\ell)[Q,W]|/|\mathrm{Gr}(n,\ell)[Q,W]|$, with value zero when the vertex interval is empty.

## Remarks

The source's claims beyond the statement above. Khot, Minzer and Safra (*Annals of Mathematics* 198 (2023), abstract) point out that the Grassmann graph ${\sf Gr}_{\sf global}$ has induced subgraphs ${\sf Gr}_{\sf local}$ which are, up to isomorphism, Grassmann graphs of smaller order.

## Sources

- I. Dinur, S. Khot, G. Kindler, D. Minzer, M. Safra, "On non-optimally expanding sets in Grassmann graphs", STOC (2018); Israel Journal of Mathematics 243 (2021), ECCC TR17-094.
- S. Khot, D. Minzer, M. Safra, "Pseudorandom sets in Grassmann graph have near-perfect expansion", FOCS (2018); Annals of Mathematics 198 (2023), ECCC TR18-006.
