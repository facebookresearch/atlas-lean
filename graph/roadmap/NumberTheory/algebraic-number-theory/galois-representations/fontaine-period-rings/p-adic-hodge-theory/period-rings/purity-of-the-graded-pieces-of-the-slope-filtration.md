# Purity of the graded pieces of the slope filtration

Let $k$ be a perfect field of characteristic $p$, $W = W(k)$, $K_0 = W[1/p]$, let $D$ be a $\varphi$-module over $K_0$ with its subspaces $D^\mu$, $\mu \in \mathbb{Q}$, as on [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), and put $D^{>\mu} = \bigcup_{\mu' > \mu} D^{\mu'}$. A $\varphi$-module $E$ over $K_0$ is **pure of slope $\mu$** if, for $\mu = d/h$ with $d, h \in \mathbb{Z}$ and $h \ge 1$, there is a $W$-lattice $N \subset E$ with $p^{-d}\varphi^h(N) = N$. Then for every $\mu \in \mathbb{Q}$ the $\varphi$-module

$$\operatorname{gr}^\mu D = D^\mu / D^{>\mu}$$

is pure of slope $\mu$.

## Depends on

- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), for $D^\mu$ and its $\varphi$-stability

## Proof depends on

- [Left continuity of the slope filtration](left-continuity-of-the-slope-filtration.md), for the exactness of $D \mapsto D^\mu$ on sequences $0 \to D^{\mu_0} \to D \to D/D^{\mu_0} \to 0$ (Lemma 8.28 (2)), through which $D$ is replaced by $D^\mu/D^{>\mu}$, so that $D^\mu = D$ and $D^{>\mu} = 0$
- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), for a $W$-lattice $M$ of $D = D^\mu$ stable under $\varphi_{h,d} = p^{-d}\varphi^h$ and for Lemma 8.28 (1)
- the stabilization of the decreasing chain of $k$-subspaces $\varphi_{h,d}^n(M)/(\varphi_{h,d}^n(M) \cap pM)$ of the finite-dimensional $M/pM$, which, as $D^{>\mu} = 0$, makes $\varphi_{h,d}^n$ bijective on a nonzero stable term after replacing $(h, d)$ by a multiple; and the $p$-adic completeness of $M$, for the limit $x = \lim x_n$ of a successive approximation that would give a nonzero $x \in D^{(d+1)/h}$ if $\varphi_{h,d}$ were not bijective on $M$
- [Stable image of normalized Frobenius modulo p](stable-image-of-normalized-frobenius-modulo-p.md), for choosing a power whose image modulo $p$ is stable and on which that power acts bijectively
- [Higher slope from a vanishing Frobenius iterate modulo p](higher-slope-from-a-vanishing-frobenius-iterate-modulo-p.md), for excluding a zero stable image on a nonzero quotient
- [Higher-slope vector by successive approximation](higher-slope-vector-by-successive-approximation.md), for ruling out failure of surjectivity on the lattice

## Expansion

The lattice argument in Fontaine–Ouyang, §8.2.2, Proposition 8.31 (pp. 203–204), separates into stabilization modulo $p$, exclusion of a zero stable image, and successive approximation when the normalized Frobenius is not surjective on the lattice. The remaining step is the quotient reduction via Lemma 8.28 (pp. 201–202): for $E=D^\mu/D^{>\mu}$, show that $E^\mu=E$ and $E^\nu=0$ for every rational $\nu>\mu$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: Definition 8.23 (pure of slope $\mu$), p. 200; §8.2.2, Proposition 8.31 ("Set $\operatorname{gr}^\mu D = D^\mu/D^{>\mu}$, then $\operatorname{gr}^\mu D$ is pure of slope $\mu$") with its proof, pp. 203–204.
