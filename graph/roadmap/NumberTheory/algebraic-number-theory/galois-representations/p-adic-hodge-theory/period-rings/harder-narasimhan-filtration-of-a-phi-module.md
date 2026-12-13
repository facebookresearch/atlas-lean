# Harder–Narasimhan filtration of a φ-module over K_0

Let $k$ be a perfect field of characteristic $p$, $W = W(k)$, $K_0 = W[1/p]$, let $D \ne 0$ be a $\varphi$-module over $K_0$ with its subspaces $D^\mu$, $\mu \in \mathbb{Q}$, as on [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), and $\operatorname{gr}^\mu D = D^\mu/D^{>\mu}$ as on [Purity of the graded pieces of the slope filtration](purity-of-the-graded-pieces-of-the-slope-filtration.md), with purity of slope $\mu$ as defined there. Then $\operatorname{gr}^\mu D \ne 0$ for only finitely many $\mu$, say $\mu_1 > \mu_2 > \cdots > \mu_r$; $D^\mu = D^{\mu_i}$ for $\mu_i \ge \mu > \mu_{i+1}$; and the filtration

$$0 \subsetneq D^{\mu_1} = \operatorname{gr}^{\mu_1} D \subsetneq D^{\mu_2} \subsetneq \cdots \subsetneq D^{\mu_r} = D$$

is the Harder–Narasimhan filtration of $D$: the unique filtration $0 = D_0 \subsetneq D_1 \subsetneq \cdots \subsetneq D_s = D$ by $\varphi$-submodules whose successive quotients $D_i/D_{i-1}$ are pure of strictly decreasing slopes.

## Depends on

- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), for $D^\mu$
- [Purity of the graded pieces of the slope filtration](purity-of-the-graded-pieces-of-the-slope-filtration.md), for $\operatorname{gr}^\mu D$ and purity

## Proof depends on

- [Purity of the graded pieces of the slope filtration](purity-of-the-graded-pieces-of-the-slope-filtration.md), for the existence: the successive quotients $D^{\mu_i}/D^{\mu_{i-1}} = \operatorname{gr}^{\mu_i} D$ are pure of slope $\mu_i$
- [Left continuity of the slope filtration](left-continuity-of-the-slope-filtration.md), for the strict inclusions $D^{\mu_i} \supsetneq D^{\mu_{i-1}}$ and $D^\mu = D^{\mu_i}$ between consecutive jumps (left continuity, Lemma 8.29 (1), which the source cites as "Lemma 2.3 (1)"), for $D^{\mu_r} = D$ (Corollary 8.30), and for Lemma 8.28 (2) in the uniqueness: for a Harder–Narasimhan filtration $(D_i)$, $D^\mu = 0$ for $\mu > \mu(D_1)$ and $D^{\mu(D_1)} = D_1$, so $D_1 = D^{\mu_1}$, and induction on the length of the filtration
- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), for Lemma 8.28 (1) and the finite dimension of $D$, which bounds the number of jumps

## Expansion

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by Katz's 1979 paper on slope filtrations of F-crystals in Astérisque 63 (locator to be checked), of which no readable copy is written on main.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §8.2.2, the paragraph after the proof of Proposition 8.31 ($\operatorname{gr}^\mu D = 0$ for all but finitely many $\mu$, the jumps $\mu_1 > \cdots > \mu_r$) and Proposition 8.32, p. 204; its proof, p. 205.
