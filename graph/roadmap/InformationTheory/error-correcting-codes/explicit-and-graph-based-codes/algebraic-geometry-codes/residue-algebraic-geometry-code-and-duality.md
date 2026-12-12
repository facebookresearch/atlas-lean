# Residue algebraic geometry code and dual code theorem

The differential residue code $C_{\Omega}(D, G)$ of a divisor pair $(D, G)$ is the exact Euclidean dual $C_{\mathcal{L}}(D, G)^\perp$ of the evaluation code, and is itself an evaluation code $C_{\mathcal{L}}(D, D - G + (\eta))$ for a suitable Weil differential $\eta$.

Let $F/\mathbb{F}_q$ be an algebraic function field of genus $g \ge 0$ with full constant field $\mathbb{F}_q$, let $D = P_1 + \dots + P_n$ ($n \ge 1$) be a sum of distinct rational places, and let $G$ be a divisor with $\operatorname{supp}(G) \cap \operatorname{supp}(D) = \emptyset$. Define the space of Weil differentials $\Omega_F(G - D) = \{\omega \in \Omega_F \setminus \{0\} : (\omega) \ge G - D\} \cup \{0\}$, and the **residue algebraic geometry code**

$$
C_{\Omega}(D, G) = \left\{\bigl(\operatorname{res}_{P_1}(\omega), \dots, \operatorname{res}_{P_n}(\omega)\bigr) \in \mathbb{F}_q^n : \omega \in \Omega_F(G - D)\right\}.
$$

Then:

1. **Duality:** With respect to the standard Euclidean inner product on $\mathbb{F}_q^n$,

$$
C_{\mathcal{L}}(D, G)^\perp = C_{\Omega}(D, G).
$$

2. **Parameters:** If $2g - 2 < \deg G < n$, then $C_{\Omega}(D, G)$ has dimension $k^\perp = n + g - 1 - \deg G$ and minimum distance $d^\perp \ge \deg G - (2g - 2)$.
3. **Evaluation representation:** There exists a Weil differential $\eta$ with simple poles at every $P_i$ and $\operatorname{res}_{P_i}(\eta) = 1$, for which $C_{\Omega}(D, G) = C_{\mathcal{L}}(D, D - G + (\eta))$.

## Depends on

- [Evaluation algebraic geometry code (Goppa code)](evaluation-algebraic-geometry-code.md)
- [Goppa dimension and minimum distance bound for algebraic geometry codes](goppa-dimension-and-distance-bound.md)

## Proof depends on

- [Goppa dimension and minimum distance bound for algebraic geometry codes](goppa-dimension-and-distance-bound.md)

## Expansion

Break down into: (1) residue theorem $\sum_{P} \operatorname{res}_P(f\omega) = 0$ proving $C_{\Omega}(D, G) \subseteq C_{\mathcal{L}}(D, G)^\perp$; (2) dimension comparison using Riemann–Roch and Serre duality $\dim \Omega_F(G - D) = i(G - D)$; (3) strong approximation to construct a differential $\eta$ with $\operatorname{res}_{P_i}(\eta) = 1$ for all $i$.

## Sources

- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Springer, 2009, [doi:10.1007/978-3-540-76878-4](https://doi.org/10.1007/978-3-540-76878-4), Theorem 2.2.7, Theorem 2.2.8, and Proposition 2.2.10.
