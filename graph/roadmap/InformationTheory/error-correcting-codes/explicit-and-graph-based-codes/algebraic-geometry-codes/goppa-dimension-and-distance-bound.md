# Goppa dimension and minimum distance bound for algebraic geometry codes

For an evaluation algebraic geometry code $C_{\mathcal{L}}(D, G)$ of length $n$ on a curve of genus $g$ with $\deg G < n$, the code has dimension $k = \dim \mathcal{L}(G) \ge \deg G + 1 - g$ and minimum distance $d \ge n - \deg G$, giving $k + d \ge n + 1 - g$.

Let $F/\mathbb{F}_q$ be an algebraic function field of genus $g \ge 0$ with full constant field $\mathbb{F}_q$, let $D = P_1 + \dots + P_n$ be a sum of $n \ge 1$ distinct rational places, and let $G$ be a divisor with $\operatorname{supp}(G) \cap \operatorname{supp}(D) = \emptyset$ and $0 \le \deg G < n$.

Then the evaluation map $\mathrm{ev}_D : \mathcal{L}(G) \to C_{\mathcal{L}}(D, G) \subseteq \mathbb{F}_q^n$ is injective, and the parameters $[n, k, d]_q$ of $C_{\mathcal{L}}(D, G)$ satisfy:

1. **Dimension:** $k = \ell(G) \ge \deg G + 1 - g$, with equality $k = \deg G + 1 - g$ whenever $\deg G > 2g - 2$.
2. **Designed minimum distance:** Whenever $k \ge 1$, every nonzero codeword has Hamming weight at least $n - \deg G$, so $d \ge n - \deg G$.
3. **Goppa Singleton-defect bound:** Combining (1) and (2) whenever $k \ge 1$ yields

$$
n + 1 - g \le k + d \le n + 1,
$$

where the upper inequality is the Singleton bound. Thus an algebraic geometry code on a curve of genus $g$ lies within $g$ of the Singleton bound.

## Depends on

- [Evaluation algebraic geometry code (Goppa code)](evaluation-algebraic-geometry-code.md)
- [Singleton bound](../../bounds-on-code-size/singleton-bound.md)

## Proof depends on

- [Evaluation algebraic geometry code (Goppa code)](evaluation-algebraic-geometry-code.md)
- [Singleton bound](../../bounds-on-code-size/singleton-bound.md)

## Expansion

Break down into: (1) kernel identification $\ker(\mathrm{ev}_D) = \mathcal{L}(G - D) = \{0\}$ when $\deg G < n$; (2) counting zeros of $f \in \mathcal{L}(G) \setminus \{0\}$ using $\deg(f)_0 = \deg(f)_\infty \le \deg G$ to deduce $w_H(\mathrm{ev}_D(f)) \ge n - \deg G$; (3) Riemann–Roch theorem $\ell(G) - \ell(K - G) = \deg G + 1 - g$ and vanishing of $\ell(K - G)$ for $\deg G > 2g - 2$.

## Sources

- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Springer, 2009, [doi:10.1007/978-3-540-76878-4](https://doi.org/10.1007/978-3-540-76878-4), Theorem 2.2.2 and Corollary 2.2.3.
