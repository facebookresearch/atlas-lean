# The torsion-free crystalline and Witt quotients

**Lemma (Fontaine–Ouyang, Proposition 7.24).** Let $p$ be the prime of the period-ring construction, $C$ the completed algebraic closure of the base field, and $\mathcal O_C$ its valuation ring. Put $R=\varprojlim_{x\mapsto x^p}\mathcal O_C/p\mathcal O_C$, and write $W(R)$ for the ring of Witt vectors of $R$. Let $A_{\mathrm{cris}}$ be the integral crystalline period ring, with coefficient ring $W(R)\subseteq A_{\mathrm{cris}}$ and Frobenius $\varphi$. For an integer $r\ge 1$, use the filtration $\operatorname{Fil}^r A_{\mathrm{cris}}=A_{\mathrm{cris}}\cap t^r B_{\mathrm{dR}}^+$, where $B_{\mathrm{dR}}^+$ is the positive de Rham period ring and $t$ is Fontaine's logarithmic period. Define

$$
I^{[r]}=\{x\in A_{\mathrm{cris}}:\varphi^n(x)\in\operatorname{Fil}^r A_{\mathrm{cris}}\text{ for all integers }n\ge 0\},
$$

and put

$$
A_{\mathrm{cris}}^r=A_{\mathrm{cris}}/I^{[r]},\qquad W^r(R)=W(R)/(W(R)\cap I^{[r]}).
$$

Both quotients have no $p$-torsion. The natural map $W^r(R)\to A_{\mathrm{cris}}^r$ is injective, and its cokernel is annihilated by $p^m m!$, where $m$ is the largest nonnegative integer with $(p-1)m<r$.

## Depends on

- [The ideals I^[r] of A_cris](ideals-i-r-of-a-cris.md)

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.2.3, equation (7.26) (p. 167) and Proposition 7.24 with its proof (p. 168).
