# The cyclotomic invariant rings at odd primes

**Lemma (Fontaine–Ouyang, Lemma 7.20, odd-prime case).** Let $p$ be an odd prime, $k$ a perfect field of characteristic $p$, and $W=W(k)$ its ring of $p$-typical Witt vectors. Take $K_0=W[1/p]$, the absolutely unramified base field with residue field $k$ and uniformizer $p$. Let $R$ be the tilt of the ring of integers of the completed algebraic closure of $K_0$, and let $A_{\mathrm{cris}}$ be Fontaine's integral crystalline period ring containing $W(R)$. Choose a compatible system of primitive $p^n$-th roots of unity giving $\varepsilon\in R$. With $[\cdot]$ the Teichmüller lift to $W(R)$, set $t=\log([\varepsilon])$ and $\pi=[\varepsilon]-1$.

For $n\in\mathbb Z_{\geq 0}$, write $n=r_n+(p-1)q_n$, where $r_n,q_n\in\mathbb Z_{\geq 0}$ and $0\leq r_n<p-1$, and set $t^{\{n\}}=t^n/(p^{q_n}q_n!)$. Define $\mathcal O_\varepsilon=W[[\pi]]$ and

$$
\Lambda_\varepsilon=\left\{\sum_{n\geq 0}a_nt^{\{n\}}:a_n\in W,\ a_n\to 0\ p\text{-adically}\right\}\subset A_{\mathrm{cris}}.
$$

Let $\mu_{p^\infty}$ be the group of roots of unity of $p$-power order, and let $\Delta$ be the torsion subgroup of $\operatorname{Gal}(K_0(\mu_{p^\infty})/K_0)$. The cyclotomic character $\chi$, which records the exponent by which Galois acts on these roots, identifies $\Delta$ with the subgroup of order $p-1$ in $\mathbb Z_p^\times$. On the two rings, $\delta\in\Delta$ fixes $W$ and acts by $\delta([\varepsilon])=[\varepsilon^{\chi(\delta)}]$ and $\delta(t)=\chi(\delta)t$. Write $\mathcal O=\mathcal O_\varepsilon^\Delta$ and $\Lambda=\Lambda_\varepsilon^\Delta$ for the fixed subrings, and put

$$
\pi_0=(p-1)\sum_{\substack{n\geq 1\\(p-1)\mid n}}\frac{t^n}{n!}\in\mathcal O.
$$

Then $\mathcal O=W[[\pi_0]]$. For each of the two choices $x=t^{p-1}/p$ and $x=\pi_0/p$, the ring $\Lambda$ consists of the sums $\sum_{m\geq 0}b_m\gamma_m(x)$ with $b_m\in W$ tending to zero $p$-adically, where $\gamma_m(x)=x^m/m!$. Multiplication gives an isomorphism $\mathcal O_\varepsilon\otimes_{\mathcal O}\Lambda\cong\Lambda_\varepsilon$.

## Depends on

- [The cyclotomic logarithm is a unit multiple of its parameter](cyclotomic-logarithm-unit-multiple.md)

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.2.2, (7.21)–(7.25) and Lemma 7.20 (pp. 165–166).
