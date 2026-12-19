# Computable approximation of distance to a definable set by restricted formulas

**Lemma (Goldbring and Hart).** Let $\mathcal{L}$ be a computable continuous first-order language with a fixed effective enumeration $(\varphi_k)_{k \in \mathbb{N}}$ of restricted $\mathcal{L}$-formulas.

1. *Approximation of computable formulas.* There is an algorithm that takes as input a computable $\mathcal{L}$-formula $\varphi(\bar x)$ and a rational $\delta > 0$, and returns an index $k \in \mathbb{N}$ such that $\varphi_k(\bar x)$ has the same arity and domains as $\varphi(\bar x)$ and $\|\varphi - \varphi_k\| < \delta$ uniformly over all $\mathcal{L}$-structures (with $\varphi_k$ quantifier-free whenever $\varphi$ is quantifier-free; Goldbring and Hart, Lemma 2.1).
2. *Approximation of distance to a definable set.* Let $\mathcal{K}$ be a class of $\mathcal{L}$-structures (for example, the models of $T_{\mathrm{Tr}}$, or a single structure $\mathcal{M}$ and its ultrapowers). There is an algorithm that takes as input a computable nonnegative $\mathcal{L}$-formula $\varphi(\bar x)$ with nonempty zero set $Z(\varphi^{\mathcal{M}}) \ne \emptyset$ for all $\mathcal{M} \in \mathcal{K}$, together with a computable modulus $\delta : \mathbb{Q}^{>0} \to \mathbb{Q}^{>0}$ witnessing that $\varphi$ is almost-near on every $\mathcal{M} \in \mathcal{K}$ (for every $\mathcal{M} \in \mathcal{K}$, every rational $\varepsilon > 0$, and every $\bar a$ in the domain of $\bar x$ in $\mathcal{M}$, $\varphi^{\mathcal{M}}(\bar a) < \delta(\varepsilon)$ implies there exists $\bar b \in Z(\varphi^{\mathcal{M}})$ with $d(\bar a, \bar b) \le \varepsilon$; Goldbring and Hart, Section 2, p. 4) and a rational $\eta > 0$, and returns an index $k \in \mathbb{N}$ such that

$$|d(\bar a, Z(\varphi^{\mathcal{M}})) - \varphi_k^{\mathcal{M}}(\bar a)| < \eta$$

for every $\mathcal{M} \in \mathcal{K}$ and every $\bar a$ in the domain of $\bar x$ in $\mathcal{M}$. Moreover, if $\varphi$ is quantifier-free, then $\varphi_k$ is existential (Goldbring and Hart, Proposition 2.2, p. 4, citing Ben Yaacov, Berenstein, Henson, and Usvyatsov 2008, Remark 2.12 and Proposition 9.19 (not read; unverified): the nondecreasing continuous function $\alpha : [0, \infty) \to [0, \infty)$ with $\alpha(0) = 0$ and $d(\bar a, Z(\varphi^{\mathcal{M}})) = (\inf_{\bar y} (\alpha(\varphi(\bar y)) + d(\bar a, \bar y)))^{\mathcal{M}}$ depends only on $\delta$ and is computable when $\delta$ is computable, so the choice of $k$ is independent of $\mathcal{M} \in \mathcal{K}$).

## Depends on

- [Continuous logic of tracial von Neumann algebras](tracial-von-neumann-algebras-and-continuous-logic.md)
- [Computable universal theory, upper computable enumerability, and computable presentations](computable-universal-theory-and-presentations.md)

## Proof depends on

None.

## Sources

- I. Goldbring and B. Hart, "The universal theory of the hyperfinite $\mathrm{II}_1$ factor is not computable", *Bulletin of Symbolic Logic* 30(2):181-198, 2024, doi:10.1017/bsl.2024.7 (not read; unverified); read as arXiv:2006.05629v3, <https://arxiv.org/abs/2006.05629v3>: Section 2, Lemma 2.1 and Proposition 2.2, pp. 3-4.
- J. Arulseelan and A. Manzoor, "The universal theory of locally universal tracial von Neumann algebras is not computable", *International Mathematics Research Notices* 2026(7), article rnag060, 2026, doi:10.1093/imrn/rnag060 (not read; unverified); read as arXiv:2508.21709v2, <https://arxiv.org/abs/2508.21709v2>: Section 3.2, p. 6 (uniformity across tracial von Neumann algebras).
