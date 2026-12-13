# Exactness of the slope filtration

Let $k$ be a perfect field of characteristic $p$, $W = W(k)$, $K_0 = W[1/p]$, and for a $\varphi$-module $D$ over $K_0$ let $D^\mu$, $\mu \in \mathbb{Q}$, be its subspaces as on [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md). For every short exact sequence $0 \to D_1 \to D \to D_2 \to 0$ of $\varphi$-modules over $K_0$ and every $\mu \in \mathbb{Q}$, the sequence

$$0 \to D_1^\mu \to D^\mu \to D_2^\mu \to 0$$

is exact.

## Remarks

See also on main: [Newton Number eq add of exact](../newton-number-eq-add-of-exact.md).

## Depends on

- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), for $D^\mu$

## Proof depends on

- [Harder–Narasimhan filtration of a φ-module over K_0](harder-narasimhan-filtration-of-a-phi-module.md), for the second-to-last term $D'$ of the Harder–Narasimhan filtration of $D$, a term $D^{\mu_{r-1}}$ of the slope filtration
- [Left continuity of the slope filtration](left-continuity-of-the-slope-filtration.md), for the exactness of $0 \to D'^\mu \to D^\mu \to D''^\mu \to 0$ with $D'' = D/D'$ (Lemma 8.28 (2))
- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), for the left exactness (Lemma 8.28 (1))
- induction on $\dim_{K_0} D$, the snake lemma and diagram chasing in the $3 \times 3$ diagram formed from $D_1' = D_1 \cap D'$, $D_2' = D'/D_1'$, $D_1'' = D_1/D_1'$ and $D_2'' = D''/D_1'' \cong D_2/D_2'$, whose rows and columns other than the middle row are exact after taking $(\cdot)^\mu$ by induction

## Expansion

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by Katz's 1979 paper on slope filtrations of F-crystals in Astérisque 63 (locator to be checked), of which no readable copy is written on main.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §8.2.2, Proposition 8.33 with its proof, p. 205.
