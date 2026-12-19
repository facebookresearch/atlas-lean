# The cyclotomic logarithm is a unit multiple of its parameter

**Lemma (Fontaine–Ouyang, §7.2.2, after (7.23)).** Let $p$ be a prime, $k$ a perfect field of characteristic $p$, $W=W(k)$ its ring of $p$-typical Witt vectors, and $K_0=W[1/p]$. Let $R$ be the tilt of the ring of integers of the completed algebraic closure of $K_0$, and let $A_{\mathrm{cris}}$ be Fontaine's integral crystalline period ring containing $W(R)$. A compatible system of primitive $p^n$-th roots of unity gives an element $\varepsilon\in R$. Write $[\cdot]:R\to W(R)$ for the Teichmüller lift, and put $t=\log([\varepsilon])$ and $\pi=[\varepsilon]-1$ in $A_{\mathrm{cris}}$.

For each integer $n\geq 0$, write $n=r_n+(p-1)q_n$ with $r_n,q_n\in\mathbb Z_{\geq 0}$ and $0\leq r_n<p-1$, and set $t^{\{n\}}=t^n/(p^{q_n}q_n!)$. In the subring

$$
\Lambda_\varepsilon=\left\{\sum_{n\geq 0}a_nt^{\{n\}}:a_n\in W,\ a_n\to 0\ p\text{-adically}\right\}\subset A_{\mathrm{cris}},
$$

one has $t=\pi u$ for a unit $u\in\Lambda_\varepsilon$.

## Depends on

- [The element t lies in A_cris, and the ring B_cris](t-in-a-cris.md)

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.2.2, (7.21)–(7.23) and the logarithm identity following (7.23) (p. 165).
