# Urysohn's mean-width inequality

Among all convex bodies in $\mathbb{R}^n$ of given mean width, Euclidean balls uniquely maximize volume: $(\operatorname{vol}_n(K) / \omega_n)^{1/n} \le w(K) / 2$.

Let $n \ge 1$ and let $K \in \mathcal{K}^n$ be a nonempty compact convex body in $\mathbb{R}^n$ with support function $h_K(u) = \sup_{x \in K} \langle x, u \rangle$ for $u \in S^{n-1}$. The **mean width** of $K$ is

$$w(K) = \frac{2}{\sigma(S^{n-1})} \int_{S^{n-1}} h_K(u)\,d\sigma(u),$$

where $\sigma$ is the rotation-invariant surface measure on $S^{n-1}$ (so $w(B_2^n) = 2$ and $w(K) = 2 W_{n-1}(K) / \omega_n$). Then **Urysohn's inequality** states that

$$\left(\frac{\operatorname{vol}_n(K)}{\omega_n}\right)^{1/n} \le \frac{w(K)}{2}.$$

When $\operatorname{vol}_n(K) > 0$, equality holds if and only if $K$ is a Euclidean ball. Since $w(K) \le \operatorname{diam}(K)$, Urysohn's inequality implies the isodiametric inequality.

## Depends on

- [Support function](../../../exposed-and-extreme-faces/straszewicz-s-theorem/supp-func.md)
- [Minkowski mixed volumes and Steiner's formula](minkowski-mixed-volumes-and-steiner-formula.md)

## Proof depends on

- [Brunn–Minkowski inequality](../brunn-minkowski.md)
- [Minkowski mixed volumes and Steiner's formula](minkowski-mixed-volumes-and-steiner-formula.md)

## Sources

- R. Schneider, [*Convex Bodies: The Brunn–Minkowski Theory*](https://doi.org/10.1017/CBO9781139003858), 2nd ed., Cambridge University Press, 2014, Ch. 7, §7.2, Eq. (7.21), p. 382.
- S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, [*Asymptotic Geometric Analysis, Part I*](https://doi.org/10.1090/surv/202), AMS, 2015, Ch. 1, Theorem 1.5.5, p. 37.
