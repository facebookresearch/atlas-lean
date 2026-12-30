# Signed occurrences in Hilbert Specht sweeps

Fix a bijection between a Young diagram $\lambda$ of size $n$ and $[n]$. Let $R_\lambda,C_\lambda$ be the subgroups of $S_n$ preserving each row and each column respectively. In the finite Hilbert space $\ell^2(S_n;\mathbb C)$ with its counting inner product, on which $S_n$ acts by left translation, $(g\cdot f)(h)=f(g^{-1}h)$, take the vector $\sum_{c\in C_\lambda}\sum_{a\in R_\lambda}\operatorname{sgn}(c)\delta_{ca}$. Its left translates span a subrepresentation $V_\lambda$, with the induced inner product and action.

Let $u+v+l=n$, and let $\alpha,\beta,\gamma$ be diagrams of sizes $u,v,l$ with such bijections; $\beta^\top$ is the transposed diagram, each label moved to the transposed cell. Let $S_u\times S_v\times S_l$ act on $V_\lambda$ through the consecutive-block inclusion, each factor permuting its own block of $[n]$: the first $u$ points, the next $v$ and the last $l$. Then $(\alpha,\beta,\gamma)$ has a *signed occurrence* in $\lambda$ if there is an injective complex linear map from $(V_\alpha\otimes V_{\beta^\top})\otimes V_\gamma$, on which $S_u\times S_v\times S_l$ acts factorwise, to $V_\lambda$ that intertwines the two actions; the middle transpose is part of the model.

## Remarks

In the source (OpenAI, Section 1, (1)), $V_\lambda$ is the complex Specht module of $\lambda\vdash n$, of dimension $D_\lambda$, and an occurrence $V_\alpha\otimes V_{\beta^t}\otimes V_\gamma\subseteq\operatorname{Res}^{S_n}_{S_u\times S_v\times S_l}V_\lambda$ carries no multiplicity-one assumption; empty factors are allowed and have dimension one.

The page's $V_\lambda$ is the source's up to isomorphism, whatever the bijection. In $\ell^2(S_n;\mathbb C)$ read as the group algebra $\mathbb C[S_n]$, with $g$ for $\delta_g$, the vector is $b_\lambda a_\lambda$, where $a_\lambda=\sum_{a\in R_\lambda}a$ and $b_\lambda=\sum_{c\in C_\lambda}\operatorname{sgn}(c)\,c$, so $V_\lambda$ is the left ideal $\mathbb C[S_n]\,b_\lambda a_\lambda$. Sending the tabloid of $\sigma$ applied to the labeling to $\sigma a_\lambda$ is an isomorphism of the tabloid module onto $\mathbb C[S_n]\,a_\lambda$ that takes the polytabloid of the labeling to $b_\lambda a_\lambda$, so it carries the Specht module, spanned by the polytabloids, onto $V_\lambda$; another bijection conjugates $R_\lambda$ and $C_\lambda$ and gives an isomorphic module. An injective intertwiner is carried along isomorphisms of the three factors and of $V_\lambda$, and the consecutive-block inclusion is the source's restriction up to conjugation in $S_n$, so $(\alpha,\beta,\gamma)$ has a signed occurrence in $\lambda$ exactly when (1) holds for their shapes. This is derived here, not stated in the source.

The sweep below, written $Q$, is the source's $B_n=\Pi_d\cdots\Pi_1$, the product in chronological order of the fair switch layers $\Pi_i$ (Section 2.1), and its weighted moment is the quantity $D_\lambda\operatorname{Tr}_{V_\lambda}(B_n^*B_n)^r$ of Theorem 1.1, with unnormalized traces (Section 2.2) and the logarithm of a zero trace read as $-\infty$:

For $n=2^d$, relabel the underlying points by the $d$-cube via a bijection. At coordinate $i$, average the action uniformly over permutations preserving the fibers of all other coordinates. Compose these averages in chronological order, earliest operator acting first, to obtain $Q$. The weighted moment at natural $r$ is $\dim(V_\lambda)\operatorname{Re}\operatorname{tr}((Q^*Q)^r)$, with extended real log $-\infty$ at zero. The weighted moment uses the inner product of $\ell^2(S_n;\mathbb C)$ restricted to $V_\lambda$.

The source is an unrefereed preprint.

## Sources

- OpenAI, *Signed tensor densities and diagram budgets for the Thorp shuffle*, unrefereed preprint dated 26 September 2026, [paper.pdf](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Signed-tensor-densities-and-diagram-budgets-for-coordinate-sweeps-September-26-2026/paper.pdf): Section 1 (the Specht modules, the occurrence (1) and Theorem 1.1), Section 2.1 (binary positions and the sweep operators) and Section 2.2 (unnormalized traces).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
