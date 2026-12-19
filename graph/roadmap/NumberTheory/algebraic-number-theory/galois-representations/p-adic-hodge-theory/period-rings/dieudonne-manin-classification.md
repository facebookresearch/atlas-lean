# Dieudonné–Manin classification of φ-modules over K_0

Let $k$ be a perfect field of characteristic $p$, $W = W(k)$, $K_0 = W[1/p]$ with Frobenius $\sigma$, and let a $\varphi$-module over $K_0$ (a $\varphi$-isocrystal over $k$) be a finite-dimensional $K_0$-vector space $D$ with a bijective $\sigma$-semilinear map $\varphi$. For $\mu = d/h \in \mathbb{Q}$ ($d, h \in \mathbb{Z}$, $h \ge 1$), $D$ is **pure of slope $\mu$** if there is a $W$-lattice $M \subset D$ with $p^{-d}\varphi^h(M) = M$. Then:

1. every $\varphi$-module $D$ over $K_0$ is a direct sum $D = \bigoplus_{\mu \in \mathbb{Q}} D_\mu$ of $\varphi$-submodules $D_\mu$ pure of slope $\mu$, with $D_\mu = 0$ for all but finitely many $\mu$; hence $\mu \dim_{K_0} D_\mu \in \mathbb{Z}$ and

    $$t_N(D) = \sum_{\mu \in \mathbb{Q}} \mu \dim_{K_0} D_\mu;$$

2. if $k$ is algebraically closed, a $\varphi$-module $D$ pure of slope $\mu = d/h$ satisfies $D \cong K_0 \otimes_{\mathbb{Q}_{p^h}} D^{\varphi^h = p^d}$, and every short exact sequence of $\varphi$-modules over $K_0$ splits.

See also: [Of Phi](../of-phi.md).

## Depends on

- [Weakly admissible filtered (φ, N)-modules](../weakly-admissible-filtered-phi-n-modules.md), for $\varphi$-modules over $K_0$ (the case $N = 0$) and the Newton number $t_N$

## Proof depends on

- [Harder–Narasimhan filtration of a φ-module over K_0](harder-narasimhan-filtration-of-a-phi-module.md), for the Harder–Narasimhan filtration of $D$ (Proposition 8.32), and [Exactness of the slope filtration](exactness-of-the-slope-filtration.md), for the exactness of $D \mapsto D^\mu$ (Proposition 8.33); applied both to $\varphi$ and to $\varphi^{-1}$ (a $\varphi^{-1}$-module pure of slope $\mu$ is a $\varphi$-module pure of slope $-\mu$), they show by induction on the length of the $\varphi^{-1}$-filtration that the first step of the $\varphi$-filtration is a direct summand, which gives item 1
- [Weakly admissible filtered (φ, N)-modules](../weakly-admissible-filtered-phi-n-modules.md), for the additivity of $t_N$ in exact sequences and $t_N(D) = \mu \dim D$ for $D$ pure of slope $\mu$, which give the formula for $t_N$
- [Fontaine's equivalence for étale φ-modules](fontaine-etale-phi-module-equivalence.md), for the theory of étale $\varphi$-modules (Proposition 3.33: an étale $\varphi$-module over the ring of integers is spanned, after the unramified completion, by its $\varphi$-invariants), which Fontaine–Ouyang say to imitate for item 2, together with Lemma 3.21 and Theorem 3.22; they apply it to $p^{-d}\varphi^h$, which is semilinear for $\sigma^h$, and give no further argument for item 2
- [Fixed-vector injectivity for normalized Frobenius](fixed-vector-injectivity-for-normalized-frobenius.md), for the linear independence over $K_0$ of vectors fixed by $p^{-d}\varphi^h$ and independent over the fixed field of $\sigma^h$, the injectivity step in Corollary 8.26(1)

## Expansion

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by Fontaine's Exposé III in Astérisque 223 (1994), Katz's 1979 paper on slope filtrations of F-crystals in Astérisque 63, or Y. Manin, "Theory of commutative formal groups over fields of finite characteristic", Russian Math. Surveys 18 (1963), 1–83 (locators to be checked). For item 1, the first source to check is Y. Ding and Y. Ouyang, "A simple proof of Dieudonné-Manin classification Theorem", Acta Math. Sin. (Engl. Ser.) 28 (2012), no. 8, 1553–1558, whose proof of Theorem 8.25 Fontaine–Ouyang follow (§8.2.2, p. 201).

The fixed-vector lemma supplies the injectivity argument for the comparison map in Corollary 8.26(1). The expansion still needs the direct-summand argument using the filtrations for $\varphi$ and $\varphi^{-1}$, the argument that the fixed vectors span over $K_0$, and the splitting of short exact sequences over algebraically closed $k$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §8.2.1, Definition 8.14 and Remark 8.15 (a), p. 197; §8.2.2, Definitions 8.20, Propositions 8.21–8.22, p. 199; Definition 8.23, Remark 8.24, Theorem 8.25, p. 200; Corollary 8.26, p. 201; the proof of Theorem 8.25, pp. 205–206. Fontaine–Ouyang attribute the theorem to Dieudonné and to Y. Manin, "Theory of commutative formal groups over fields of finite characteristic", Russian Math. Surveys 18 (1963), 1–83, and attribute the proof they give to Y. Ding and Y. Ouyang, "A simple proof of Dieudonné-Manin classification Theorem", Acta Math. Sin. (Engl. Ser.) 28 (2012), 1553–1558 (§8.2.2, p. 201).
