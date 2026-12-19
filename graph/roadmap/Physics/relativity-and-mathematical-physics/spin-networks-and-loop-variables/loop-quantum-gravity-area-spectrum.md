# Area spectrum on spin-network states

**Theorem (Rovelli–Smolin; Ashtekar–Lewandowski).** In the kinematical Hilbert space of loop quantum gravity, a spin-network state whose edges cross a surface $S$ transversally at punctures with spins $j_1, \dots, j_N$, with no vertex on $S$, is an eigenvector of the area operator of $S$ with eigenvalue $8\pi\gamma \ell_P^2 \sum_k \sqrt{j_k(j_k + 1)}$.

Setting. $\gamma > 0$ is the Barbero–Immirzi parameter of the real connection of [Ashtekar self-dual connection variables](ashtekar-self-dual-connection.md), with the bracket $\{A, \tilde E\} = 8\pi G\gamma\, \delta$ fixed there, $\ell_P^2 = G\hbar/c^3$, and the kinematical Hilbert space is $L^2$ of generalized connections for the Ashtekar–Lewandowski measure, spanned by spin-network states. For an oriented embedded surface $S$ the area operator $\hat A_S$ is the regularized quantization of $\int_S \sqrt{\tilde E^a_i n_a\, \tilde E^b_i n_b}$.

1. If the edges of a spin network $\Gamma$ meet $S$ only transversally, at points $p_1, \dots, p_N$ interior to edges with spins $j_1, \dots, j_N$, then $\hat A_S\, \Gamma = 8\pi\gamma \ell_P^2 \sum_{k=1}^{N} \sqrt{j_k (j_k + 1)}\; \Gamma$.
2. In general, let $j^{u}_p$ and $j^{d}_p$ be the total spins carried by the edges at a point $p \in S$ that leave $p$ on the two sides of $S$, and $j^{u+d}_p$ the total spin of all these edges together (after subdivision at $p$, segments lying in $S$ give no direct flux contribution; a segment that leaves $S$ to one side is counted on that side even if its tangent at $p$ lies in $T_pS$). On spin-network states in which these total spins are definite, the eigenvalues are $4\pi\gamma \ell_P^2 \sum_p \sqrt{2 j^{u}_p (j^{u}_p + 1) + 2 j^{d}_p (j^{d}_p + 1) - j^{u+d}_p (j^{u+d}_p + 1)}$; part 1 is the case $j^{u}_p = j^{d}_p = j_p$, $j^{u+d}_p = 0$.

## Depends on

- [Ashtekar self-dual connection variables](ashtekar-self-dual-connection.md)

## Proof depends on

- [Ashtekar self-dual connection variables](ashtekar-self-dual-connection.md)

## Expansion

This node is to be broken down. A good expansion adds pages for: the holonomy–flux algebra; cylindrical functions and the Ashtekar–Lewandowski measure on the space of generalized connections; the spin-network basis from the Peter–Weyl theorem; the flux operators as derivations, acting at a transversal puncture as the $SU(2)$ generators; the regularization of $\hat A_S$ and its independence of the regulator; and self-adjointness of $\hat A_S$. The eigenvalue formula is a theorem about this kinematical operator. Whether it describes measurable areas depends on the unresolved dynamics of loop quantum gravity (the scalar constraint) and on the value of $\gamma$, which is usually fixed by matching black-hole entropy; this page claims no physical prediction. These eigenvalues are those of Ashtekar and Lewandowski, who use $\{A, E\} = G\delta$ with $\gamma = 1$ and $\ell_P^2 = G\hbar$, after replacing $G$ by $8\pi G\gamma$; Rovelli and Thiemann identified this dependence on $\gamma$. Rovelli and Smolin state the transversal spectrum as $\sum_l \ell_P^2 \sqrt{j_l(j_l + 1)}$ in units $G = 1$, without $\gamma$.

## Sources

- C. Rovelli and L. Smolin, "Discreteness of area and volume in quantum gravity", Nuclear Physics B 442 (1995), 593–619; arXiv:gr-qc/9411005v1. https://doi.org/10.1016/0550-3213(95)00150-Q
- A. Ashtekar and J. Lewandowski, "Quantum theory of geometry: I. Area operators", Classical and Quantum Gravity 14 (1997), A55–A81; arXiv:gr-qc/9602046v2. https://doi.org/10.1088/0264-9381/14/1A/006
- C. Rovelli and T. Thiemann, "Immirzi parameter in quantum general relativity", Physical Review D 57 (1998), 1009–1014. https://doi.org/10.1103/PhysRevD.57.1009
- A. Ashtekar and J. Lewandowski, "Background independent quantum gravity: a status report", Classical and Quantum Gravity 21 (2004), R53–R152; arXiv:gr-qc/0404018v2, Eq. (4.40) (the side of an elementary edge segment), Eqs. (5.13)–(5.14) (allowed recouplings and general eigenvalues); remark (i) and Eq. (5.18) give the $8\pi\gamma\ell_P^2$ formula for simple transverse punctures. https://doi.org/10.1088/0264-9381/21/15/R01
