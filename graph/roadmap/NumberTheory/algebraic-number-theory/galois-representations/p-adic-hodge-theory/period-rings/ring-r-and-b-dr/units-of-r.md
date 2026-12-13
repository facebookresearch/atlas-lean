# The unit groups of Frac R

Let $K$, $\bar K$, $C$ and $R$ be as in [Fontaine's ring R and its valuation](the-ring-r.md), with valuation $v = v_R$. Put $U_R = R^\times = \{x \in R : v(x) = 0\}$, $U_R^+ = 1 + \mathfrak{m}_R = \{x \in R : v(x - 1) > 0\}$ and $U_R^1 = \{x \in R : v(x - 1) \ge 1\}$. The map $a \mapsto ([a^{p^{-n}}])_{n \ge 0}$, with $[\cdot]$ the Teichmüller representative in $W(\bar k) \subset \mathcal{O}_C$, is the unique ring section $s \colon \bar k \to R$ of the reduction $R \to \bar k$. The map $f \mapsto (f(p^{-n}))_{n \ge 0}$ is an isomorphism of $\mathbb{Z}[G_{K_0}]$-modules $\operatorname{Hom}(\mathbb{Z}[1/p], C^\times) \cong (\operatorname{Frac} R)^\times$. Through it:

1. $U_R = \operatorname{Hom}(\mathbb{Z}[1/p], \mathcal{O}_C^\times) = s(\bar k^\times) \times U_R^+$;
2. $U_R^1 \to \varprojlim_n U_R^1/(U_R^1)^{p^n}$ is an isomorphism of topological groups, which makes $U_R^1$ a torsion-free $\mathbb{Z}_p$-module, and $U_R^+ = \operatorname{Hom}(\mathbb{Z}[1/p], 1 + \mathfrak{m}_C) = \mathbb{Q}_p \otimes_{\mathbb{Z}_p} U_R^1$ through $p^{-n} \otimes u \mapsto u^{p^{-n}}$.

## Depends on

- [Fontaine's ring R and its valuation](the-ring-r.md)

## Proof depends on

- [Fontaine's ring R and its valuation](the-ring-r.md), for $\operatorname{Frac} R = R(C)$ and the residue field $\bar k$.
- The section $s$: its uniqueness, as $\bar k$ is perfect and $R$ is complete, and its formula (Fontaine–Ouyang, Proposition 5.6), with $W(\bar k) \subset \mathcal{O}_C$.
- The decomposition $\mathcal{O}_C^\times = \bar k^\times \times (1 + \mathfrak{m}_C)$ through the Teichmüller map (§5.1.3 (b)), and the uniqueness of $p$-th roots in $\bar k$.
- $(U_R^1)^{p^n} = \{x \in U_R^1 : v(x - 1) \ge p^n\}$ and $v(x^{p^n} - 1) = p^n v(x - 1)$ in characteristic $p$, together with the uniqueness of $p^n$-th roots in the perfect ring $R$.

## Expansion

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by Fontaine, *Le corps des périodes p-adiques*, Astérisque 223, Exposé II (locator to be checked), of which no readable copy is written on main.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: Proposition 5.6 (p. 116); §5.1.3, the subgroups of $C^\times$ and of $(\operatorname{Fr} R)^\times$ and Proposition 5.8 with its proof (pp. 118–119).
