# Frobenius eigenspace model for Colmez's constraint space

**Lemma (Fontaine–Ouyang, §7.4.3, proof of Theorem 7.41, step (1), p. 189).** Let $K$ be a complete discretely valued field of characteristic $0$ with perfect residue field of characteristic $p$, and let $C$ be the completion of an algebraic closure of $K$. Write $\varphi$ for crystalline Frobenius, $\theta$ for the residue map $B_{\mathrm{dR}}^+\to C$ and its restriction to $B_{\mathrm{cris}}^+$, and $t$ for the cyclotomic period. For $h\ge 2$ put $P_{h,1}^+=\{x\in B_{\mathrm{cris}}^+:\varphi^h(x)=px\}$ and $U=P_{1,1}^+$.

Let $\lambda_1,\ldots,\lambda_h\in C$ be linearly independent over $\mathbb Q_p$. Define

$$Y=\{(u_1,\ldots,u_h)\in U^h:\text{there exists }c\in C\text{ with }\theta(u_i)=c\lambda_i\text{ for every }i\}.$$

Choose $a_1,\ldots,a_h\in P_{h,1}^+$ as in Corollary 7.49: $\sum_i\lambda_i\theta(\varphi^j(a_i))=0$ for $0\le j<h$, and $A=(\varphi^{j-1}(a_i))_{1\le j,i\le h}$ has nonzero determinant. Write $A'=tA^{-1}$ for the scaled inverse from the matrix construction following that corollary. Then

$$\alpha:Y\longrightarrow P_{h,1}^+,\qquad (u_1,\ldots,u_h)\longmapsto \sum_{i=1}^h a_i u_i/t$$

is a $\mathbb Q_p$-linear isomorphism. Its inverse sends $x$ to the tuple with column vector $A'(x,\varphi(x),\ldots,\varphi^{h-1}(x))^{\mathsf T}$.

## Depends on

- [Lubin–Tate elements in B_cris^+](lubin-tate-elements.md), for the eigenspaces $P_{h,1}^+$
- [de Rham representations](../de-rham-representations.md), for $\theta$ and $t$
- [Steps of the proof of Colmez's Fundamental Lemma](colmez-fundamental-lemma-steps.md), for the choice of the $a_i$ and the scaled inverse $A'$

## Proof depends on

- [Frobenius maps the elements with all Frobenius iterates in Fil^0 into B_cris^+](a-cris-and-b-cris/frobenius-of-b-cris-zero.md), for the check that $\alpha(u)$ lies in $B_{\mathrm{cris}}^+$

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.4.1, setup (7.40), p. 176; Corollary 7.49 and the matrix construction around (7.68), p. 188; §7.4.3, proof of Theorem 7.41, step (1), (7.69) and the inverse displayed immediately after it, p. 189.
