# The alpha-family in the Adams–Novikov spectral sequence

For every odd prime $p$, the Adams–Novikov $1$-line $\operatorname{Ext}_{BP_*BP}^{1, t}(BP_*, BP_*)$ equals $\mathbb{Z}/p^{1 + v_p(k)}$ for $t = 2k(p - 1)$ ($k \ge 1$) and vanishes elsewhere. Each generator $\alpha_{k/(1+v_p(k))}$ survives permanently to the $p$-primary image of $J$, with $\alpha_1$ generating $\mathbb{Z}/3 \subset \pi_3^s$ at $p = 3$.

Fix an odd prime $p$. Let $v_p(k)$ denote the $p$-adic valuation of a positive integer $k \ge 1$. Using the short exact chromatic sequence $0 \to BP_* \to p^{-1} BP_* \to BP_* / p^\infty \to 0$ (whose connecting homomorphism sends $v_1^k / p^{1 + v_p(k)}$ to the $1$-line), the $1$-line of the Adams–Novikov $E_2$-page is completely determined as:

$$
\operatorname{Ext}_{BP_*BP}^{1, t}(BP_*, BP_*) \cong \begin{cases} \mathbb{Z} / p^{1 + v_p(k)}\mathbb{Z} & \text{if } t = 2k(p - 1) \text{ for some } k \ge 1, \\ 0 & \text{otherwise.} \end{cases}
$$

Write $\alpha_{k / (1 + v_p(k))}$ for the canonical generator in bidegree $(s, t) = (1, 2k(p - 1))$, and abbreviate $\alpha_k = \alpha_{k/1}$ when $p \nmid k$.

1. No Adams–Novikov differential can target the $1$-line (any source would lie in filtration $s < 1$, where $\operatorname{Ext}_{BP_*BP}^{0, t}(BP_*, BP_*) = 0$ for $t > 0$), and every class $\alpha_{k/(1+v_p(k))}$ is realized geometrically as a permanent cycle via the composite $\Sigma^{2k(p-1)} \mathbb{S} \to \Sigma^{2k(p-1)} \mathbb{S}/p^j \xrightarrow{v_1^k} \mathbb{S}/p^j \to \Sigma \mathbb{S}$, where $j = 1 + v_p(k)$ and $v_1^k$ is the $(k / p^{j-1})$-th power of the Adams periodic self-map $v_1^{p^{j-1}}$ on $\mathbb{S}/p^j$.
2. In stems $t - 1 = 2k(p - 1) - 1$, these classes realize the exact $p$-primary component of the image of $J$ (matching the $p$-part of $\operatorname{denom}(B_{2m}/(4m))$ when $2m = k(p-1)$).
3. In particular, at $k = 1$, $\alpha_1 \in \operatorname{Ext}_{BP_*BP}^{1, 2(p-1)}(BP_*, BP_*) \cong \mathbb{Z}/p$ detects a generator of the first $p$-torsion stem $(\pi_{2p-3}^s)_{(p)} \cong \mathbb{Z}/p$; for $p = 3$ this yields the $3$-primary summand $\mathbb{Z}/3 \subset \pi_3^s \cong \mathbb{Z}/24$.

## Expansion

- Prove that for every odd prime $p$, each element in $\operatorname{Ext}^1(BP_*)$ is a permanent cycle in the Adams–Novikov spectral sequence represented by an element of the image of $J$ of the same order (Ravenel, Theorem 5.3.7(a)).
- Prove that every class $\alpha_{k/(1+v_p(k))}$ is realized geometrically as a permanent cycle via the composite $\Sigma^{2k(p-1)} \mathbb{S} \to \Sigma^{2k(p-1)} \mathbb{S}/p^j \xrightarrow{v_1^k} \mathbb{S}/p^j \to \Sigma \mathbb{S}$, where $j = 1 + v_p(k)$ and $v_1^k$ is the $(k/p^{j-1})$-th power of the Adams periodic self-map $v_1^{p^{j-1}}$ on $\mathbb{S}/p^j$ (Miller, Ravenel, and Wilson, Section 3).
- Prove that at $k = 1$, $\alpha_1 \in \operatorname{Ext}_{BP_*BP}^{1, 2(p-1)}(BP_*, BP_*) \cong \mathbb{Z}/p$ detects a generator of the first $p$-torsion stem $(\pi_{2p-3}^s)_{(p)} \cong \mathbb{Z}/p$, and for $p = 3$ this yields the $3$-primary summand $\mathbb{Z}/3 \subset \pi_3^s \cong \mathbb{Z}/24$ (Miller, Ravenel, and Wilson, Section 3).

## Depends on

- [The Adams–Novikov spectral sequence](../adams-novikov-spectral-sequence.md)
- [Brown–Peterson cooperations](../../complex-oriented-cohomology/bp-cooperations.md)
- [Image of the J-homomorphism and Bernoulli denominators](../../stable-homotopy-theory/hopf-and-kervaire-invariants/image-of-j-bernoulli-theorem.md)
- [Third stable homotopy group of spheres and quaternionic Hopf map](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/third-stable-stem-quaternionic-hopf.md)

## Proof depends on

- [The Adams–Novikov spectral sequence](../adams-novikov-spectral-sequence.md)
- [Brown–Peterson cooperations](../../complex-oriented-cohomology/bp-cooperations.md)
- [Morava change-of-rings theorem](morava-change-of-rings-theorem.md)
- [Image of the J-homomorphism and Bernoulli denominators](../../stable-homotopy-theory/hopf-and-kervaire-invariants/image-of-j-bernoulli-theorem.md)
- [Third stable homotopy group of spheres and quaternionic Hopf map](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/third-stable-stem-quaternionic-hopf.md)
- [Ext of the rational chromatic module and the $0$-line](rational-chromatic-ext-and-zero-line.md)
- [The chromatic $0$-line and the $1$-line at odd primes](ext-zero-m1-and-one-line-odd-prime.md)

## Sources

- H. R. Miller, D. C. Ravenel, and W. S. Wilson, [“Periodic phenomena in the Adams–Novikov spectral sequence”](https://doi.org/10.2307/1971064), *Annals of Mathematics* **106** (1977), 469–516, Section 3.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 5, Theorem 5.2.6.
