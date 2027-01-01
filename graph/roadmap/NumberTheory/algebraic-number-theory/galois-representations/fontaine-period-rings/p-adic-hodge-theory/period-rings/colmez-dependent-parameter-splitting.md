# Coordinate splitting for dependent parameters in Colmez's lemma

**Lemma (Fontaine–Ouyang, §7.4.3, proof of Theorem 7.41, step (2), pp. 189–190).** Let $K$ be a complete discretely valued field of characteristic $0$ with perfect residue field of characteristic $p$, and let $C$ be the completion of an algebraic closure of $K$. Put $U=\{u\in B_{\mathrm{cris}}^+:\varphi(u)=pu\}$, where $\varphi$ is crystalline Frobenius, and put $B_2=B_{\mathrm{dR}}^+/\operatorname{Fil}^2 B_{\mathrm{dR}}$. Denote the residue maps on $U$ and $B_2$ by $\theta$, and view $U$ in $B_2$ via the natural injection. The kernel of $\theta$ on $U$ is $\mathbb Q_p(1)=\mathbb Q_p t$, with $t$ the cyclotomic period.

Let $h\ge 2$ and let $\lambda_1,\ldots,\lambda_h\in C$ span a $\mathbb Q_p$-space of dimension $r$ with $1\le r<h$. Reorder them so that $\lambda_1,\ldots,\lambda_r$ are a basis, and write $\lambda_j=\sum_{i=1}^r a_{ij}\lambda_i$ for $j>r$, where $a_{ij}\in\mathbb Q_p$. For $s=r,h$ define

$$Y_s=\{(u_1,\ldots,u_s)\in U^s:\text{there exists }c\in C\text{ with }\theta(u_i)=c\lambda_i\text{ for every }1\le i\le s\}.$$

The map

$$Y_h\longrightarrow Y_r\oplus\mathbb Q_p(1)^{h-r},\qquad (u_i)_{i=1}^h\longmapsto ((u_i)_{i=1}^r,(v_j)_{j=r+1}^h),\qquad v_j=u_j-\sum_{i=1}^r a_{ij}u_i,$$

is a $\mathbb Q_p$-linear isomorphism. For $b_1,\ldots,b_h\in B_2$ not all zero with $\sum_{i=1}^h\lambda_i\theta(b_i)=0$, the map $\rho(u)=\sum_{i=1}^h b_i u_i$ in these coordinates is

$$\rho(u)=\sum_{i=1}^r c_i u_i+\sum_{j=r+1}^h b_jv_j,\qquad c_i=b_i+\sum_{j=r+1}^h a_{ij}b_j.$$

The shortened coefficient list satisfies $\sum_{i=1}^r\lambda_i\theta(c_i)=0$.

## Depends on

- [Frobenius eigenspaces of B_cris^+ and the ring B_e](frobenius-eigenspaces-of-b-cris-plus.md), for $U$ and the kernel of its residue map
- [de Rham representations](../de-rham-representations.md), for $B_{\mathrm{dR}}^+$, its filtration, and $\theta$
- [Cyclotomic character and Tate twists](../../../cyclotomic-character/exists-cyclotomic-character-tate-twists.md), for $\mathbb Q_p(1)$

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.4.1, exact rows and setup (7.40)–(7.41), p. 176; §7.4.3, proof of Theorem 7.41, step (2), (7.70)–(7.73), including the computation of $\sum_i\lambda_i\theta(c_i)$, pp. 189–190.
