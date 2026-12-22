# Göös–Kamath–Sotiraki–Zampetakis: CHEVALLEY-WITH-SYMMETRY_p is PPA_p-complete and constant-depth formulas suffice

For every prime $p$: (i) CHEVALLEY-WITH-SYMMETRY$_p$ is $\mathsf{PPA}_p$-complete; it is the first natural $\mathsf{PPA}_p$-complete problem for $p\ge3$. (ii) LONELY$_p$, BIPARTITE$_p$ and LEAF$_p$ remain $\mathsf{PPA}_p$-complete when their input circuits are restricted to constant-depth arithmetic formulas over $\mathbb F_p$ with $+$ and $\times$ gates. (iii) For a range of parameters $n,m$, the problems BIS$_p$ (find $x\in\{0,1\}^n\setminus\{0\}$ with $Ax\equiv0\pmod p$) and SIS$_p$ (find $x\in\{-1,0,1\}^n\setminus\{0\}$ with $Ax\equiv0\pmod p$) Karp-reduce to CHEVALLEY$_p$; for constant $q$ in that range SIS$_q$ lies in $\mathsf{PPA}_q\cap\mathsf{PPP}$, and SIS$_q$ is polynomial-time solvable when $q=2^k3^\ell$.

## Proof sketch

Membership for (i) (Göös et al., arXiv:1912.04467v2, §4.4.1, Definition 4.10 and Lemma 4.11, pp. 17–19): the Chevalley–Warning lemma (Lemma 4.2, p. 14) gives $|\mathcal V_{\mathbf g}|\equiv 0\pmod p$ when $\mathcal M_{\mathbf g}=\emptyset$, and the order-$p$ symmetry partitions $\mathcal V_{\mathbf g}\cap\overline{\mathcal V_{\mathbf h}}$ into orbits of size $p$ (Theorem 7, pp. 15–16). Since a vertex may have exponentially many neighbours and an edge may occur with any multiplicity from $0$ to $p-1$, Lemma 4.11 reduces CHEVALLEY-WITH-SYMMETRY$_p$ not directly to the simple-graph BIPARTITE$_p$, but to the intermediate problem SUCCINCTBIPARTITE$_p$ (Definition 4.10, p. 17), which specifies edge multiplicities via an edge-counting circuit $C$ and partitions incident edges at vertices of degree $\equiv 0\pmod p$ into size-$p$ groups via local grouping functions $\phi_U,\phi_V$. Membership in $\mathsf{PPA}_p$ then follows from Appendix A.1 (Theorem 12, pp. 35–36), which proves $\mathrm{SUCCINCTBIPARTITE}_p \preceq \mathrm{TWOMATCHINGS}_p \preceq \mathrm{LONELY}_p$, together with LONELY$_p$ defining $\mathsf{PPA}_p$ (Theorem 5, p. 11; Appendix A, pp. 32–35).

Hardness for (i) (§4.4.2, pp. 19–26): from a LONELY$_p$ instance, the reduction constructs explicit zecote polynomial systems $\mathbf g,\mathbf h$ and an order-$p$ permutation $\sigma$ satisfying the labeled Chevalley condition (Theorem 8, p. 21; Claim 4.19, p. 24) and free action on $\mathcal V_{\mathbf g}\cap\overline{\mathcal V_{\mathbf h}}$ (Claim 4.20, p. 25), so every solution yields a lonely vertex.

Part (ii) (§5, Theorem 9 and Corollary 5.2, p. 26; Appendix B, pp. 37–39): the CHEVALLEY-WITH-SYMMETRY$_p$ instances produced by the hardness reduction of Theorem 2 have degree at most $2$, at most $3$ monomials and at most $3$ variables per polynomial, so the edge-counting circuit and grouping functions of Lemma 4.11 can be implemented as constant-depth $\mathrm{AC}^0_{\mathbb F_p}$ arithmetic formulas (Theorem 9, Appendix B, pp. 37–39), showing that SUCCINCTBIPARTITE$_p[\mathrm{AC}^0_{\mathbb F_p}]$ is $\mathsf{PPA}_p$-complete. Implementing the Appendix A and Appendix A.1 reductions between SUCCINCTBIPARTITE$_p$ and LONELY$_p$, LEAF$_p$, BIPARTITE$_p$ in $\mathrm{AC}^0$ then yields Corollary 5.2 (p. 26). For part (iii), §6 (pp. 27–28) gives the following: Theorem 10, part 1, Karp-reduces BIS$_p$ and SIS$_p$ to CHEVALLEY$_p$ for every prime $p$; Theorem 10, part 2, places BIS$_q$ and SIS$_q$ in $\mathsf{FP}^{\mathsf{PPA}_q}$ (polynomial time with a $\mathsf{PPA}_q$ oracle) for every $q$; Corollary 6.3 (p. 28) places BIS$_{p^k}$ and SIS$_{p^k}$ in $\mathsf{PPA}_p$ for every prime $p$ and every $k$; Theorem 10, part 4, solves SIS$_{2^k3^\ell}$ in polynomial time; and the remark before Theorem 10 (p. 27) puts SIS$_q$ in $\mathsf{PPP}$ by the pigeonhole principle once $n>m\log_2 q$. The membership of SIS$_q$ in $\mathsf{PPA}_q$ for every constant $q$, as part (iii) states it, is the form of the paper's overview (p. 2, the item on §1.4).

## Depends on

- [CHEVALLEY_p, GENERAL-CHEVALLEY_p and CHEVALLEY-WITH-SYMMETRY_p: explicit search problems from the Chevalley–Warning theorem](chevalley-search-problems.md)
- [The class PPA_q](../../../completeness-other-classes/modular-total-search/ppamod.md)
- [BIPARTITE_q](../../../completeness-other-classes/modular-total-search/bipartite-mod.md)
- [LONELY_q](../../../completeness-other-classes/modular-total-search/lonely-mod.md)
- [LEAF_q](../../../completeness-other-classes/modular-total-search/leaf-mod.md)

## Proof depends on

- [Chevalley–Warning lemma: the zero count mod p equals ± the number of max-degree monic monomials](chevalley-warning-counting-lemma.md)
- [PPA_q equals the &-combination of PPA_p over the primes p dividing q, and PPA_p is closed under Turing reductions](ppa-q-equals-and-of-ppa-p.md)
- [LONELY_q defines the class PPA_q](../../../completeness-other-classes/modular-total-search/syntactic-class-lonely-mod.md), for the unrestricted $\mathsf{PPA}_p$-completeness of LONELY$_p$ in (i) and membership of LONELY$_p[\mathrm{AC}^0_{\mathbb F_p}]$ in (ii).
- [LEAF_q defines the class PPA_q](../../../completeness-other-classes/modular-total-search/syntactic-class-leaf-mod.md), for the membership LEAF$_p[\mathrm{AC}^0_{\mathbb F_p}]\in\mathsf{PPA}_p$ in (ii) only.
- Completeness of the intermediate multigraph problem SUCCINCTBIPARTITE$_p$ (edge multiplicities in $\{0,\dots,p-1\}$ and local edge-grouping functions $\phi_U,\phi_V$) via TWOMATCHINGS$_p$ (Göös et al., arXiv:1912.04467v2, Definition 4.10, p. 17; Appendix A.1, Definition A.2 and Theorem 12, pp. 35–36).
- Constant-depth ($\mathrm{AC}^0_{\mathbb F_p}$) implementation of the reduction to SUCCINCTBIPARTITE$_p$ and $\mathrm{AC}^0$ depth-preserving versions of the Appendix A and Appendix A.1 reductions to LONELY$_p$, LEAF$_p$ and BIPARTITE$_p$ (Göös et al., arXiv:1912.04467v2, §5, Theorem 9 and Corollary 5.2, p. 26; Appendix B, pp. 37–39).

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: the overview of results (p. 2), §4.3–§4.4 (Theorem 2, Definition 4.10, Lemma 4.11, Theorem 8, Claims 4.19–4.20, pp. 16–26), §5 (Theorem 9 and Corollary 5.2, p. 26), §6 (Theorem 10 and Corollary 6.3, pp. 27–28), Appendix A and A.1 (Definition A.2 and Theorem 12, pp. 32–36) and Appendix B (pp. 37–39).
