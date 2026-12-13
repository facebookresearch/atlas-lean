# The fraction field of R is algebraically closed

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang (complete, discretely valued, of characteristic $0$, with perfect residue field of characteristic $p$), $\bar K$ an algebraic closure and $R = R(\mathcal{O}_{\bar K}/p)$ Fontaine's ring. Then the field $\operatorname{Frac} R$ is algebraically closed.

## Depends on

- [Fontaine's ring R and its valuation](the-ring-r.md)

## Proof depends on

- [Fontaine's ring R and its valuation](the-ring-r.md), for perfectness of $\operatorname{Frac} R$ (so it is enough to show it is separably closed), its completeness, the element $\pi = (p^{(n)})$ with $v_R(\pi) = 1$, and $\ker(\theta_n \colon R \to \mathcal{O}_{\bar K}/p) = \{v_R \ge p^n\}$.
- $\bar K$ is algebraically closed: lifting the coefficients of a monic $P \in R[X]$ through $\theta_n$ to $\mathcal{O}_{\bar K}$ and taking a root gives $x \in R$ with $v_R(P(x)) \ge p^n$ (the claim in the proof of Proposition 5.7).
- A Newton iteration in the complete ring $R$, using a Bézout relation $UP + VP' = \pi^m$ for separable monic $P$ and the expansion $P(X + Y) = P(X) + Y P'(X) + \sum_{j \ge 2} Y^j P^{[j]}(X)$ (5.8), producing $x_n$ with $v_R(x_{n+1} - x_n) \ge n - m$ and $P(x_n) \in \pi^n R$, whose limit is a root of $P$ (proof of Proposition 5.7).

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, June 24, 2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: §4.3, Theorem 4.3.5 with its proof (pp. 54–55; a root of a monic polynomial over $R$ is built from roots of lifts of its images under $\theta_m$, by Coleman's congruence argument and a pigeonhole selection).
- For comparison, J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §5.1.2, Proposition 5.7 with its proof and (5.8) (pp. 117–118).
